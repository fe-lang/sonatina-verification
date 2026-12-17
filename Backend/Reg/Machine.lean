import Sonatina.Backend.Machine

/-! # A register machine with nested control blocks

An exit names a continuation by depth. Each join or loop consumes the
innermost label. A call suspends the caller's register file and continuation,
runs a shared library entry in a fresh file, and resumes at the saved link.
Aborts discard every pending link and carry no final store. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg

inductive RegVal where
  | nat (x : Nat)
  | bool (x : Bool)
  | unit
  | pair (x y : RegVal)
  | inl (x : RegVal)
  | inr (x : RegVal)
  deriving DecidableEq

abbrev Reg := Nat
abbrev Regs := Reg → RegVal
abbrev World := Nat → Nat

def write (w : World) (k v j : Nat) := if j = k then v else w j
def setReg (s : Regs) (r : Reg) (x : RegVal) (i : Reg) := if i = r then x else s i
def argument (x : RegVal) := setReg (fun _ => .unit) 0 x

inductive Access where
  | load (k : Nat)
  | store (k : Nat)

inductive Outcome where
  | returned (x : RegVal) (w : World)
  | aborted (n : Nat)

inductive Result where
  | ret (label : Nat) (x : RegVal) (w : World)
  | abort (n : Nat)

/-- A pure operand tree reads registers without changing them. -/
inductive Expr where
  | read (i : Reg)
  | unit
  | pair (a b : Expr)
  | op (f : RegVal → RegVal) (a : Expr)

def Expr.eval (s : Regs) : Expr → RegVal
  | .read i => s i
  | .unit => .unit
  | .pair a b => .pair (a.eval s) (b.eval s)
  | .op f a => f (a.eval s)

def Expr.size : Expr → Nat
  | .read _ | .unit => 1
  | .pair a b => a.size + b.size + 1
  | .op _ a => a.size + 1

inductive Instr where
  | load
  | store
  | abort (n : Nat)
  | call (f : Nat)

inductive Block where
  | assign (dst : Reg) (x : Expr) (k : Block)
  | request (i : Instr) (x : Expr) (dst : Reg) (k : Block)
  | branch (r : Reg) (l k : Block)
  | unpack (r : Reg) (k : Block)
  | exit (label : Nat) (r : Reg)
  | join (body : Block) (dst : Reg) (k : Block)
  | skip (body : Block)
  | loop (r : Reg) (body : Block)
  | trap

def Block.size : Block → Nat
  | .assign _ x k | .request _ x _ k => 1 + x.size + k.size
  | .branch _ l k | .join l _ k => 1 + l.size + k.size
  | .unpack _ k | .loop _ k => 1 + k.size
  | .skip b => b.size
  | .exit .. | .trap => 1

abbrev Library := Nat → Option Block

structure Code where
  init : Regs → Regs
  main : Block
  lib : Library

/-- The pending caller at an instruction that can transfer control. -/
structure Link where
  saved : Regs
  dest : Reg
  resume : Block

def Link.restore (l : Link) (x : RegVal) := setReg l.saved l.dest x

/-- A result escaping one enclosing control block. -/
inductive Escape : Result → Result → Prop where
  | outer {n x w} : Escape (.ret (n+1) x w) (.ret n x w)
  | stop {e} : Escape (.abort e) (.abort e)

mutual
  /-- The nested derivation of a request keeps its link live across the
  entire call. A loop re-enters with its initial captures and a fresh state. -/
  inductive Run (lib : Library) (P : Access → Prop) :
      Block → Regs → World → Nat → Result → Prop where
    | exit {i r s w} : Run lib P (.exit i r) s w 1 (.ret i (s r) w)
    | assign {d x k s w g y} (h : Run lib P k (setReg s d (x.eval s)) w g y) :
        Run lib P (.assign d x k) s w (1+g) y
    | request {i x s w g u t d k j y}
        (h : Invoke lib P i (x.eval s) w g (.ret 0 u t))
        (rest : Run lib P k ((Link.mk s d k).restore u) t j y) :
        Run lib P (.request i x d k) s w (g+j) y
    | stop {i x s w g e d k} (h : Invoke lib P i (x.eval s) w g (.abort e)) :
        Run lib P (.request i x d k) s w g (.abort e)
    | left {r l k s w g y a} (tag : s r = RegVal.inl a) (h : Run lib P l (setReg s r a) w g y) :
        Run lib P (.branch r l k) s w (1+g) y
    | right {r l k s w g y a} (tag : s r = RegVal.inr a) (h : Run lib P k (setReg s r a) w g y) :
        Run lib P (.branch r l k) s w (1+g) y
    | unpack {r k s w g y a b} (tag : s r = RegVal.pair a b)
        (h : Run lib P k (setReg (setReg s r a) (r+1) b) w g y) :
        Run lib P (.unpack r k) s w (1+g) y
    | join {b k d s w g x t j y} (h : Run lib P b s w g (.ret 0 x t))
        (rest : Run lib P k (setReg s d x) t j y) :
        Run lib P (.join b d k) s w (1+g+j) y
    | bypass {b k d s w g z y} (h : Run lib P b s w g z) (drop : Escape z y) :
        Run lib P (.join b d k) s w (1+g) y
    | skip {b s w g z y} (h : Run lib P b s w g z) (drop : Escape z y) :
        Run lib P (.skip b) s w g y
    | again {b r s w g x t j y} (h : Run lib P b s w g (.ret 0 x t))
        (rest : Run lib P (.loop r b) (setReg s r x) t j y) :
        Run lib P (.loop r b) s w (1+g+j) y
    | done {b r s w g z y} (h : Run lib P b s w g z) (drop : Escape z y) :
        Run lib P (.loop r b) s w (1+g) y

  inductive Invoke (lib : Library) (P : Access → Prop) :
      Instr → RegVal → World → Nat → Result → Prop where
    | load {k w} (h : P (.load k)) :
        Invoke lib P .load (.nat k) w 1 (.ret 0 (.nat (w k)) w)
    | store {k v w} (h : P (.store k)) :
        Invoke lib P .store (.pair (.nat k) (.nat v)) w 1 (.ret 0 .unit (write w k v))
    | abort {n x w} : Invoke lib P (.abort n) x w 1 (.abort n)
    | call {f b x w g y} (body : lib f = some b) (h : Run lib P b (argument x) w g y) :
        Invoke lib P (.call f) x w (1+g) y
end

variable {lib : Library} {P Q : Access → Prop} {b : Block} {s : Regs} {w : World}
  {g : Nat} {y : Result} {i : Instr} {a : RegVal}

theorem runMono (inc : ∀ q, P q → Q q) (h : Run lib P b s w g y) :
    Run lib Q b s w g y := by
  induction h using Run.rec (motive_2 := fun i a w g y _ => Invoke lib Q i a w g y) with
  | exit => exact .exit
  | assign _ h => exact .assign h
  | request _ _ h rest => exact .request h rest
  | stop _ h => exact .stop h
  | left t _ h => exact .left t h
  | right t _ h => exact .right t h
  | unpack t _ h => exact .unpack t h
  | join _ _ h rest => exact .join h rest
  | bypass _ d h => exact .bypass h d
  | skip _ d h => exact .skip h d
  | again _ _ h rest => exact .again h rest
  | done _ d h => exact .done h d
  | load h => exact .load (inc _ h)
  | store h => exact .store (inc _ h)
  | abort => exact .abort
  | call eq _ h => exact .call eq h

def Preserved (P : Access → Prop) (w t : World) : Prop :=
  ∀ k, ¬ P (.store k) → t k = w k

private def Safe (P : Access → Prop) (w : World) : Result → Prop
  | .ret _ _ t => Preserved P w t
  | .abort _ => True

private theorem Escape.safe {z} (d : Escape z y) (ok : Safe P w z) : Safe P w y := by
  cases d <;> exact ok

private theorem compose {t} (a : Preserved P w t) (b : Safe P t y) : Safe P w y := by
  cases y with
  | abort => trivial
  | ret => exact fun k h => (b k h).trans (a k h)

private theorem runSafe (h : Run lib P b s w g y) : Safe P w y := by
  induction h using Run.rec (motive_2 := fun _ _ w _ y _ => Safe P w y) with
  | exit => exact fun _ _ => rfl
  | assign _ h | left _ _ h | right _ _ h | unpack _ _ h | stop _ h | call _ _ h => exact h
  | request _ _ h rest | join _ _ h rest | again _ _ h rest => exact compose h rest
  | bypass _ d h | skip _ d h | done _ d h => exact d.safe h
  | load => exact fun _ _ => rfl
  | @store key v w h =>
    intro k no
    unfold write
    exact if_neg (fun eq : k = key => no (eq.symm ▸ h))
  | abort => trivial

def Outcome.result : Outcome → Result
  | .returned x t => .ret 0 x t
  | .aborted n => .abort n

def EndsIn (cd : Regs) (code : Code) (P : Access → Prop) (w : World)
    (g : Nat) (out : Outcome) : Prop :=
  Run code.lib P code.main (code.init cd) w g out.result

theorem EndsIn.frame {cd code x t} (h : EndsIn cd code P w g (.returned x t)) :
    Preserved P w t := runSafe h

abbrev regMachine : Backend.TargetMachine where
  Code := Code
  Env := Regs
  World := World
  Access := Access
  Ret := RegVal
  Abort := Nat
  Outcome := Outcome
  returned := Outcome.returned
  aborted := Outcome.aborted
  EndsIn := EndsIn
  endsIn_mono inc h := runMono inc h
  Preserved := Preserved
  endsIn_frame h := EndsIn.frame h

end Sonatina.Reg
