import Backend.Reg.Interface

/-! # Assigning live bindings to registers

An immutable binding keeps its register until control leaves its scope.
Overlapping supports can name the same register, including on a back edge. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg
open Prelude Sequent Binding
universe s p e v

abbrev Names {S : Type s} (Γ : Ctx S) := All (fun _ => Reg) Γ

section
variable {S : Type s} {V : S → Type v} {enc : Encoding V} {A B : Ty S}
  {Γ Δ Θ : Ctx S} {n : Nat} {r : Regs}

def Live (enc : Encoding V) (n : Nat) (r : Regs) :
    {Γ : Ctx S} → Names Γ → Env V Γ → Prop
  | [], _, _ => True
  | A :: _, ns, ρ => ns.1 < n ∧ r ns.1 = enc.val A ρ.1 ∧ Live enc n r ns.2 ρ.2

theorem setHere {x : RegVal} : setReg r n x n = x := if_pos rfl

variable {ns : Names Γ} {ρ : Env V Γ}

theorem Live.write (h : Live enc n r ns ρ) (x : RegVal) :
    Live enc n (setReg r n x) ns ρ := by
  induction Γ with
  | nil => trivial
  | cons _ _ ih => exact ⟨h.1, (if_neg (Nat.ne_of_lt h.1)).trans h.2.1, ih h.2.2⟩

theorem Live.inc (h : Live enc n r ns ρ) : Live enc (n+1) r ns ρ := by
  induction Γ with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.lt_succ_of_lt h.1,h.2.1,ih h.2.2⟩

theorem Live.divide {ov : Bool} {ns : Names Θ} {ρ : Env V Θ} (h : Live enc n r ns ρ) (c : Sep ov Γ Δ Θ) :
    Live enc n r (c.split ns).1 (c.split ρ).1 ∧ Live enc n r (c.split ns).2 (c.split ρ).2 := by
  induction c with
  | nil => exact ⟨trivial,trivial⟩
  | left _ ih => exact ⟨⟨h.1,h.2.1,(ih h.2.2).1⟩,(ih h.2.2).2⟩
  | right _ ih => exact ⟨(ih h.2.2).1,⟨h.1,h.2.1,(ih h.2.2).2⟩⟩
  | both _ ih => exact ⟨⟨h.1,h.2.1,(ih h.2.2).1⟩,⟨h.1,h.2.1,(ih h.2.2).2⟩⟩

theorem Live.thin (h : Live enc n r ns ρ) (t : Thin Δ Γ) :
    Live enc n r (t.select ns) (t.select ρ) := by
  induction t with
  | nil => trivial
  | keep _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩
  | skip _ ih => exact ih h.2.2

theorem Live.append {js : Names Δ} {δ : Env V Δ} (h : Live enc n r ns ρ) (k : Live enc n r js δ) :
    Live enc n r (All.append ns js) (All.append ρ δ) := by
  induction Γ with
  | nil => exact k
  | cons _ _ ih => exact ⟨h.1,h.2.1,ih h.2.2⟩

theorem Live.unpack (h : Live enc n r ns ρ) (mask : Thin Δ [A,B]) (x : Val V A) (y : Val V B) :
    Live enc (n+2) (setReg (setReg r n (enc.val A x)) (n+1) (enc.val B y))
      (All.append (mask.select (n,n+1,⟨⟩)) ns) (All.append (mask.select (x,y,⟨⟩)) ρ) := by
  have first : Live enc (n+1) (setReg r n (enc.val A x)) (Γ := [A]) (n,⟨⟩) (x,⟨⟩) :=
    ⟨Nat.lt_succ_self _,setHere,trivial⟩
  have left := (first.write (enc.val B y)).inc
  have both : Live enc (n+2) (setReg (setReg r n (enc.val A x)) (n+1) (enc.val B y))
      (Γ := [A,B]) (n,n+1,⟨⟩) (x,y,⟨⟩) := ⟨left.1,left.2.1,Nat.lt_succ_self _,setHere,trivial⟩
  exact Live.append (both.thin mask)
    (((h.write _).inc.write _).inc)

/-- Input i is delivered to register i, counted from the tail of Γ. -/
def indices : (Γ : Ctx S) → Names Γ
  | [] => ⟨⟩
  | _ :: Γ => (Γ.length, indices Γ)

def loadRegs (enc : Encoding V) : {Γ : Ctx S} → Env V Γ → Regs
  | [], _ => fun _ => .unit
  | A :: Γ, ρ => setReg (loadRegs enc ρ.2) Γ.length (enc.val A ρ.1)

theorem loadLive (ρ : Env V Γ) :
    Live enc Γ.length (loadRegs enc ρ) (indices Γ) ρ := by
  induction Γ with
  | nil => trivial
  | cons _ _ ih => exact ⟨Nat.lt_succ_self _,setHere, ((ih ρ.2).write _).inc⟩

structure Input (enc : Encoding V) (Γ : Ctx S) where
  read : Regs → Env V Γ

def Input.load (enc : Encoding V) (read : Regs → Env V Γ) : Input enc Γ := ⟨read⟩

def Input.one (enc : Encoding V) (read : Regs → Val V A) : Input enc [A] :=
  ⟨fun s => (read s, ⟨⟩)⟩

def Input.empty (enc : Encoding V) : Input enc [] := ⟨fun _ => ⟨⟩⟩

end

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {enc : Encoding V}
  {ops : PureOp L V} {A : Ty L.Base} {Γ : Ctx L.Base}

structure Operand (enc : Encoding V) (ops : PureOp L V) (ns : Names Γ) (p : Producer L A Γ) where
  expr : Expr
  sound : ∀ {n r ρ}, Live enc n r ns ρ → expr.eval r = enc.val A (p.evalVal V ops ρ)

set_option backward.match.sparseCases false in
def producer (c : PureCompiler (L := L) enc ops) (path : List Driver.Locus) :
    {A : Ty L.Base} → {Γ : Ctx L.Base} → (ns : Names Γ) → (p : Producer L A Γ) →
    Checked (Operand enc ops ns p)
  | _,_,ns,.var => .ok ⟨.read ns.1,fun h => h.2.1⟩
  | _,_,_,.unit => .ok ⟨.unit,fun _ => rfl⟩
  | _,_,ns,.prim op p => do
    let some op ← pure (c op) | .error ⟨path.reverse,.unsupportedPureOp⟩
    let a ← producer c path ns p
    return ⟨.op op.run a.expr,fun h => (congrArg op.run (a.sound h)).trans (op.sound _)⟩
  | _,_,ns,.inl p => do
    let a ← producer c path ns p
    return ⟨.op .inl a.expr,fun h => congrArg RegVal.inl (a.sound h)⟩
  | _,_,ns,.inr p => do
    let a ← producer c path ns p
    return ⟨.op .inr a.expr,fun h => congrArg RegVal.inr (a.sound h)⟩
  | _,_,ns,.pair p w q => do
    let a ← producer c path (w.split ns).1 p
    let b ← producer c path (w.split ns).2 q
    return ⟨.pair a.expr b.expr,fun h => congr (congrArg RegVal.pair
      (a.sound (h.divide w).1)) (b.sound (h.divide w).2)⟩

end Sonatina.Reg
