import SteleBridge.Arithmetic

/-! # Recovering exact source syntax after checked translation -/
set_option autoImplicit false
namespace SteleBridge.Elab
open Frontend.Stele

theorem shape {b : Ingest.Bindings} {e : Stele.Expr} {a : Expr} (ing : Ingest.exprIn b e = .ok a) :
    e = source a := by
  unfold Ingest.exprIn at ing
  cases h : Ingest.raw b e <;> rw [h] at ing
  · cases ing
  simp only [bind,Except.bind] at ing
  split at ing <;> cases ing
  exact Ingest.same_eq (by assumption)

theorem shapeKeys {b : Ingest.Bindings} {steps : List Stele.StorageRefStep} {xs : Keys}
    (h : Ingest.keysIn b steps = .ok xs) : steps = sourceKeys xs := by
  unfold Ingest.keysIn at h
  cases eq : Ingest.indices b steps <;> rw [eq] at h
  · cases h
  simp only [bind,Except.bind] at h
  split at h <;> cases h
  exact Ingest.sameKeys_eq (by assumption)

end SteleBridge.Elab
