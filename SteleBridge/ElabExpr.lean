import SteleBridge.TempRead
import SteleBridge.Extra
import SteleBridge.Keys
import SteleBridge.ElabRange
import SteleBridge.ElabAffine

/-! # Structural simulation of scalar expressions

The induction is over syntax. A successful continuation may return in a
larger environment that projects to the original one. Checks that fail
short-circuit the continuation and yield a clean revert in both machines.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

private def Sound (w : Context) (e : Expr) : Prop :=
  Admission.checkedIn w.b e = true → ∀ mode : Bool, (mode = true → scalarLeaf e = true) →
    Sim w (expr w.slots e mode) (source e)

private theorem plain {w : Context} {o : BinaryOp} {x y : Expr}
    (h : Admission.checkedIn w.b (.binary o x y) = true) :
    arithmetic o = false ∧ Admission.checkedIn w.b x = true ∧ Admission.checkedIn w.b y = true := by
  cases o <;> first | contradiction | exact ⟨rfl,Bool.and_eq_true_iff.mp h⟩

private theorem guarded {w : Context} {o : BinaryOp} {x y : Expr}
    (plain : ¬∃ e a b, o = .add ∧ x = .binary .mul e (.intLit a) ∧ y = .intLit b)
    (h : Admission.checkedIn w.b (.inRange .uint256 (.binary o x y)) = true)
    (k : checkable (.binary o x y) = true) :
    Admission.checkedIn w.b x = true ∧ Admission.checkedIn w.b y = true ∧
      scalarLeaf x = true ∧ scalarLeaf y = true := by
  have same : Admission.checkedIn w.b (.inRange .uint256 (.binary o x y)) = (Admission.checkedIn w.b x && Admission.checkedIn w.b y)
      ∧ checkable (.binary o x y) = (scalarLeaf x && scalarLeaf y) := by
    cases o <;> try exact ⟨rfl,rfl⟩
    cases x <;> try exact ⟨rfl,rfl⟩
    rename_i op a b
    cases op <;> try exact ⟨rfl,rfl⟩
    cases b <;> try exact ⟨rfl,rfl⟩
    cases y <;> try exact ⟨rfl,rfl⟩
    exact (plain ⟨_,_,_,rfl,rfl,rfl⟩).elim
  rw [same.1] at h
  rw [same.2] at k
  exact ⟨(Bool.and_eq_true_iff.mp h).1,(Bool.and_eq_true_iff.mp h).2,Bool.and_eq_true_iff.mp k⟩

private theorem rangeBinary {w : Context} {o : BinaryOp} {x y : Expr}
    (ih : ∀ e, sizeOf e < sizeOf (Expr.inRange .uint256 (.binary o x y)) → Sound w e)
    (ok : Admission.checkedIn w.b (.inRange .uint256 (.binary o x y)) = true)
    (valid : checkable (.binary o x y) = true) : Range w (.binary o x y) := by
  by_cases aff : ∃ e a b, o = .add ∧ x = .binary .mul e (.intLit a) ∧ y = .intLit b
  · obtain ⟨e,a,b,rfl,rfl,rfl⟩ := aff
    refine ⟨_,.inr rfl,?_⟩
    exact affineSim (ih e (by simp; omega) ok true (fun _ => valid)) a b
  obtain ⟨cx,cy,lx,ly⟩ := guarded aff ok valid
  have l := ih x (by simp; omega)
  have r := ih y (by simp; omega)
  exact rangedBinary lx (l cx true (fun _ => lx)) (r cy true (fun _ => ly))
    (l cx false (by nofun)) (r cy false (by nofun))

private theorem rangeOther {w : Context} {x : Expr} (ih : Sound w x)
    (ok : Admission.checkedIn w.b (.inRange .uint256 x) = true)
    (other : ∀ o a b, x ≠ .binary o a b) : Range w x := by
  refine ⟨_,.inl rfl,?_⟩
  cases x with
  | extra => exact ih ok true (fun _ => rfl)
  | binary => exact (other _ _ _ rfl).elim
  | intLit => exact ih ok true (fun _ => ok)
  | var | storage | mapped | env | inRange => exact ih ok true (fun _ => rfl)
  | boolLit | unary => exact ih ok false (by nofun)

private theorem keysBelow (w : Context) (xs : Keys) (N : Nat)
    (ih : ∀ e : Expr, sizeOf e < N → Sound w e)
    (sm : sizeOf xs < N) (ok : Admission.checkedKeysIn w.b xs = true) : KeySound w xs := by
  cases xs with
  | nil => trivial
  | cons a rest =>
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp ok
    simp at sm
    exact ⟨ih a (by omega) h false (by nofun),keysBelow w rest N ih (by omega) t⟩

private theorem structural (w : Context) (a : Expr) : Sound w a := by
  induction a using WellFounded.induction (measure (sizeOf (α := Expr))).wf with
  | h a ih =>
    change ∀ x, sizeOf x < sizeOf a → Sound w x at ih
    intro ok mode leaf
    cases a with
    | extra o xs =>
      have keys : Admission.checkedKeysIn w.b xs = true := by
        cases o <;> first | exact ok | exact (Bool.and_eq_true_iff.mp ok).2
      have hs := keysBelow w xs _ ih (by simp) keys
      intro Γ D
      rcases Classical.em (∃ d, o = .transient d) with t | t
      · obtain ⟨d,rfl⟩ := t
        exact tempRead w d (Admission.mem (Bool.and_eq_true_iff.mp ok).1) hs mode
      exact extraSim w o ok hs mode (fun d h => t ⟨d,h⟩)
    | intLit => exact leafSim _ _ _ ok (.inl ok) (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h)
    | boolLit b => exact leafSim _ _ _ ok (.inr ⟨b,rfl⟩) (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h)
    | var | env | storage => exact leafSim _ _ _ ok (.inl rfl) (by intro _ _ h; cases h) (by intro _ _ h; cases h) (by intro _ _ h; cases h)
    | mapped n xs => exact mapRead w n (keysBelow w xs _ ih (by simp) ok) mode
    | unary op x =>
      cases op
      exact unarySim (ih x (by simp) ok false (by nofun))
    | binary o x y =>
      cases mode with
      | true => cases leaf rfl
      | false =>
        obtain ⟨quiet,cx,cy⟩ := plain ok
        exact openBinary quiet (ih x (by simp; omega) cx false (by nofun))
          (ih y (by simp) cy false (by nofun))
    | inRange t x =>
      cases t with
      | bool | address => cases ok
      | uint256 =>
        apply wrapSim
        intro valid
        by_cases binary : ∃ op l r, x = .binary op l r
        · obtain ⟨_,_,_,rfl⟩ := binary
          exact rangeBinary ih ok valid
        · exact rangeOther (ih x (by simp)) ok (fun o a b h => binary ⟨o,a,b,h⟩)

theorem keySim (w : Context) (xs : Keys) (ok : Admission.checkedKeysIn w.b xs = true) : KeySound w xs :=
  keysBelow w xs (sizeOf xs + 1) (fun e _ => structural w e) (Nat.lt_succ_self _) ok

theorem exprSourceSim (w : Context) {a : Expr} (ok : Admission.checkedIn w.b a = true) :
    Sim w (expr w.slots a false) (source a) := structural w a ok false (by nofun)

theorem exprSim (w : Context) {e : Stele.Expr} {a : Expr} (ing : Ingest.exprIn w.b e = .ok a)
    (ok : Admission.checkedIn w.b a = true) : Sim w (expr w.slots a false) e := by
  rw [shape ing]
  exact structural w a ok false (by nofun)

end SteleBridge.Elab
