/-!
# Signatures and effect tokens

Shared operation signatures for Layer 1 (RVSDG) and Layer 2 (`Int(Poly_*)` wiring).

An operation has ordered input value types, ordered output value types, and a finite list of
linear effect tokens (`Eff`) that it consumes and produces. Operations with `effects = []` are
pure; operations touching disjoint effect tokens are independent in the Layer 1 DAG and commute
in the partial-state separation semantics.
-/

set_option autoImplicit false

universe u v w

namespace Sonatina

/-- Axiom-free list lookup by index (avoids `GetElem?`'s `propext` dependency in Lean 4). -/
def nth? {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth? xs n

/-- Axiom-free list lookup with a default value. -/
def nthD {α : Type u} (xs : List α) (n : Nat) (d : α) : α :=
  match nth? xs n with
  | some x => x
  | none => d

@[simp] theorem nth?_eq_getElem? {α : Type u} (xs : List α) (n : Nat) :
    nth? xs n = xs[n]? := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => simpa [nth?] using ih k

/-- An operation signature over value types `Ty` and finite linear effect tokens `Eff`. -/
structure Signature (Ty : Type u) (Eff : Type v) : Type (max u v (w + 1)) where
  Op      : Type w
  inVals  : Op → List Ty
  outVals : Op → List Ty
  effects : Op → List Eff

namespace Signature

variable {Ty : Type u} {Eff : Type v} (S : Signature.{u, v, w} Ty Eff)

/-- An operation is pure when it threads no effect tokens. -/
def isPure (o : S.Op) : Bool :=
  (S.effects o).isEmpty

/-- Two operations have statically disjoint effect footprints. -/
def DisjointEff (o₁ o₂ : S.Op) : Prop :=
  ∀ e, e ∈ S.effects o₁ → e ∉ S.effects o₂

theorem isPure_iff (o : S.Op) : S.isPure o = true ↔ S.effects o = [] := by
  unfold isPure
  cases S.effects o <;> simp

theorem disjointEff_of_pure_left {o₁ o₂ : S.Op} (h : S.effects o₁ = []) :
    S.DisjointEff o₁ o₂ := by
  intro e he
  rw [h] at he
  cases he

theorem disjointEff_of_pure_right {o₁ o₂ : S.Op} (h : S.effects o₂ = []) :
    S.DisjointEff o₁ o₂ := by
  intro e _ he₂
  rw [h] at he₂
  cases he₂

end Signature

end Sonatina
