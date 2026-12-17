import Backend.Reg.Dialects
import Backend.Reg.Layout
import Sonatina.Backend.Program

/-! # Two calls to one store routine

The first result supplies the second key. The caller also returns its
original argument, which must survive both invocations. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg.Checks.Writer
open Prelude Sequent Cells

private abbrev machine : Container.Machine (Eff (KV Scalar) Value) Mem Unit :=
  KVStorage.machine id id

abbrev rt := runtime (Container.Section.graphEvidence machine) (fun _ _ => False)

def effects {lib : Library} : EffectCompiler tags rt lib :=
  compileKV (P := Scalar) rt.ev (fun _ _ => False) id
    (fun x => by change machine x = Sum.map id id (machine x); cases machine x <;> rfl)
    (fun _ h => h)

private def step (x : Nat) (s : Mem) : Relational.Out Mem Unit Nat :=
  match s x with
  | none => .inl ()
  | some _ => .inr (x+1,s.set x (x+1))

abbrev sig (_ : Unit) : Ty Kind × Ty Kind := (N,N)

/-- The callee is total even when a cell is missing. Its caller must rule
out that fault to obtain a target result. -/
def table : CallTable.{0,0,0,0,0,0,0,0,0,0} sig Scalar.ops rt.spec where
  body _ := .perform .store (.pair .var (.both .nil) (.prim .succ .var)) (.both .nil)
    (.drop (.cut (.prim .succ .var) (.left .nil) (.covar .here)))
  post _ x s out := PLift (out = step x s)
  verify := by
    intro _ x s
    change Nat at x
    refine .perform ⟨⟩ ?_ ?_
    · intro e h
      have stop : machine (⟨.store,(x,x+1)⟩,s) = .inl e := h.down
      unfold machine at stop
      rw [KVStorage.storeStep] at stop
      refine ⟨?_⟩
      unfold step
      cases own : s x <;> dsimp only [id] at stop <;> rw [own] at stop <;> cases stop
      rfl
    · intro y t h
      have put : machine (⟨.store,(x,x+1)⟩,s) = .inr (y,t) := h.down
      unfold machine at put
      rw [KVStorage.storeStep] at put
      refine .drop (.cut (.covar ⟨?_⟩))
      unfold step
      cases own : s x <;> dsimp only [id] at put <;> rw [own] at put <;> cases put
      rfl

abbrev service := rt.ofCalls table
abbrev L := CallOp.sig sig
abbrev Pair := N.tensor N
def ops : PureOp L Value := fun op => nomatch op

private def frame : Backend.Framing service (fun _ => Unit) :=
  Backend.Framing.ofCalls rt table
    (framing (KVStorage.localMachine (P := Scalar) (V := Value)
      (k := .nat) (v := .nat) id id) (fun _ _ h => h.elim)) (fun _ => .inl ())

def caller : Command L [Pair] [N] :=
  .perform (.call ()) .var (.both .nil) (.muTilde
    (.perform (.call ()) .var (.left (.right .nil)) (.muTilde
      (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) (.covar .here)))))

def input : Input tags [N] := .one tags fun r => (r 0).num

def update (x : Nat) (s : Mem) := (s.set x (x+1)).set (x+1) (x+2)

private def verify (x : Nat) (s : Mem) (first : s x ≠ none) (second : s (x+1) ≠ none) :
    Command.Verify ops service.spec true (D := [Pair])
      (fun out => PLift (out = .inr (.inl (x+2,x),update x s)))
      caller (x,⟨⟩) s := by
  have a : step x s = .inr (x+1,s.set x (x+1)) := by
    unfold step
    cases h : s x with
    | some => rfl
    | none => exact False.elim (first h)
  have b : step (x+1) (s.set x (x+1)) = .inr (x+2,update x s) := by
    unfold step
    rw [PMap.set_other s (Nat.succ_ne_self x)]
    cases h : s (x+1) with
    | some => rfl
    | none => exact False.elim (second h)
  refine .perform ⟨⟩ ?_ ?_
  · intro e stop; cases stop.down.trans a
  intro y t success
  cases success.down.trans a
  refine .muTilde (.perform ⟨⟩ ?_ ?_)
  · intro e stop; cases stop.down.trans b
  intro y t success
  cases success.down.trans b
  exact .muTilde (.cut (.covar ⟨rfl⟩))

abbrev Compiled := Backend.Program.{0,0,0,0,0,0,0} regMachine service ops
  input.read (tags.val Pair) caller

theorem framed (p : Compiled) (x : Nat) {sent held whole : Mem}
    (σ : PRSA.Sep sent held whole) (w : World) (ref : Refines whole w)
    (first : sent x ≠ none) (second : sent (x+1) ≠ none) :
    ∃ g t u, EndsIn (argument (.nat x)) p.code (Allows sent) w g
      (.returned (.pair (.nat (x+2)) (.nat x)) t) ∧
      t x = x+1 ∧ t (x+1) = x+2 ∧
      Refines u t ∧ Nonempty (PRSA.Sep (update x sent) held u) ∧
      ∀ i, sent i = none → t i = w i := by
  have h := verify x sent first second
  obtain ⟨out,path,receipt⟩ := h.total service.ev
  cases receipt.down
  obtain ⟨g,t,u,_,run,fresh,whole',kept,_,join⟩ :=
    p.framed frame (argument (.nat x)) σ w ref h path
  refine ⟨g,t,u,run,fresh x _ ?_,fresh (x+1) _ (PMap.set_same _ _ _),whole',join,
    fun i free => kept i (fun allowed => allowed free)⟩
  change update x sent x = some (x+1)
  unfold update
  rw [PMap.set_other _ (Nat.ne_of_lt (Nat.lt_succ_self _)),PMap.set_same]

end Sonatina.Reg.Checks.Writer
