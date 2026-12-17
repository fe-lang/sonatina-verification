import SteleBridge.Basic
import SteleBridge.While
import SteleBridge.Branch

/-! # Structural simulation of admitted statement lists -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Frontend.Stele Frontend.Stele.Internal

def ExprSound (u : Site) : Prop :=
  ∀ {x y}, Ingest.expr x = .ok y → Admission.checked y = true →
    Reads u (expr u.slots y false) x

variable {u : Site}

private theorem checked {y} (h : Admission.expression y = .ok ()) :
    Admission.checked y = true := by
  unfold Admission.expression at h
  split at h <;> first | assumption | contradiction

private theorem both {a b : Except String Unit} (h : (do a; b) = .ok ()) :
    a = .ok () ∧ b = .ok () := by
  cases a with
  | error => cases h
  | ok val => cases val; exact ⟨rfl,h⟩

mutual
  theorem statements_ok (exp : ExprSound u) (xs : List Stele.Stmt) {ys}
      (ing : Ingest.block xs = .ok ys) (adm : Admission.statements ys = .ok ()) :
      Correct u (stmts u.slots ys) (Seq u xs) := by
    cases xs with
    | nil => cases ing; exact emptyBlock
    | cons x xs =>
      change (do return (← Ingest.stmt x) :: (← Ingest.block xs)) = Except.ok ys at ing
      cases h : Ingest.stmt x <;> rw [h] at ing
      · cases ing
      cases t : Ingest.block xs <;> rw [t] at ing <;> cases ing
      rename_i y ys
      obtain ⟨hx,ht⟩ := both (a := Admission.statement y) (b := Admission.statements ys) adm
      exact sequence_ok (statement_ok exp x h hx) (statements_ok exp xs t ht)

  theorem statement_ok (exp : ExprSound u) (x : Stele.Stmt) {y}
      (ing : Ingest.stmt x = .ok y) (adm : Admission.statement y = .ok ()) :
      Correct u (stmt u.slots y) (S u x) := by
    cases x <;> try contradiction
    case letDecl n a v =>
      change (do return .letDecl n (← a.mapM Ingest.abi) (← Ingest.expr v)) = Except.ok y at ing
      cases ty : a.mapM Ingest.abi <;> rw [ty] at ing
      · cases ing
      cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
      exact let_ok (exp e (checked adm)) n _ a
    case assign loc r v =>
      change (do return .assign (← Ingest.location loc) (← Ingest.refName r) (← Ingest.expr v)) = Except.ok y at ing
      cases e : Ingest.expr v <;> rw [e] at ing
      · cases loc <;> rcases r with ⟨_,_|_⟩ <;> cases ing
      cases loc <;> rcases r with ⟨_,_|_⟩ <;> cases ing
      · exact assign_ok (exp e (checked adm)) _
      · exact slot_ok (exp e (checked adm)) _
    case require v =>
      change (Stmt.require <$> Ingest.expr v) = Except.ok y at ing
      cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
      exact require_ok (exp e (checked adm))
    case ite cond xs ys =>
      change (do return .ite (← Ingest.expr cond) (← Ingest.block xs) (← Ingest.block ys)) = Except.ok y at ing
      cases e : Ingest.expr cond <;> rw [e] at ing
      · cases ing
      cases a : Ingest.block xs <;> rw [a] at ing
      · cases ing
      cases b : Ingest.block ys <;> rw [b] at ing <;> cases ing
      rename_i c left right
      obtain ⟨g,h⟩ := both (a := Admission.expression c) (b := do Admission.statements left; Admission.statements right) adm
      obtain ⟨hx,hy⟩ := both h
      exact branch_ok (exp e (checked g)) (statements_ok exp xs a hx) (statements_ok exp ys b hy)
    case «while» cond xs =>
      change (do return .while (← Ingest.expr cond) (← Ingest.block xs)) = Except.ok y at ing
      cases e : Ingest.expr cond <;> rw [e] at ing
      · cases ing
      cases a : Ingest.block xs <;> rw [a] at ing <;> cases ing
      rename_i c body
      obtain ⟨g,hx⟩ := both (a := Admission.expression c) (b := Admission.statements body) adm
      exact loop_ok (exp e (checked g)) (statements_ok exp xs a hx)
    case internalCall n args dest =>
      change (do return .internalCall n (← args.mapM Ingest.expr) dest) = Except.ok y at ing
      cases e : args.mapM Ingest.expr <;> rw [e] at ing <;> cases ing
      cases adm
    case «return» args =>
      rcases args with _ | ⟨v,_|_⟩
      · cases ing; exact void_ok
      · change (do return .return [← Ingest.expr v]) = Except.ok y at ing
        cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
        exact returning_ok (exp e (checked adm))
      · cases ing
end

end SteleBridge.Elab
