import Init

/-!
# Isomorphisms and pointwise equality

Isomorphisms (`Iso`), pointwise function equality (`Homotopy`), contractibility (`IsContr`),
and propositional types (`IsProp`) over Lean's native zero-axiom `Eq`.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v w

namespace Prelude

/-- Maps in the two directions, with the round-trip equality at each element. -/
structure Iso (α : Type u) (β : Type v) where
  /-- The map from `α` to `β`. -/
  to : α → β
  /-- The map from `β` to `α`. -/
  inv : β → α
  /-- The round trip from `α`. -/
  invTo : ∀ x : α, inv (to x) = x
  /-- The round trip from `β`. -/
  toInv : ∀ y : β, to (inv y) = y

namespace Iso

variable {α : Type u} {β : Type v} {γ : Type w}

protected def refl (α : Type u) : Iso α α :=
  ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

def symm (e : Iso α β) : Iso β α := ⟨e.inv, e.to, e.toInv, e.invTo⟩

def trans (e : Iso α β) (f : Iso β γ) : Iso α γ where
  to x := f.to (e.to x)
  inv z := e.inv (f.inv z)
  invTo x := (congrArg e.inv (f.invTo (e.to x))).trans (e.invTo x)
  toInv z := (congrArg f.to (e.toInv (f.inv z))).trans (f.toInv z)

end Iso

/-- Pointwise equality of dependent functions. -/
abbrev Homotopy {α : Type u} {P : α → Type v} (f g : (x : α) → P x) : Prop :=
  ∀ x : α, f x = g x

namespace Homotopy

variable {α : Type u} {P : α → Type v} {f g h : (x : α) → P x}

protected theorem refl (f : (x : α) → P x) : Homotopy f f := fun _ => rfl

theorem symm (p : Homotopy f g) : Homotopy g f := fun x => (p x).symm

/-- Composition in traversal order: first `p`, then `q`. -/
theorem trans (p : Homotopy f g) (q : Homotopy g h) : Homotopy f h := fun x => (p x).trans (q x)

end Homotopy

/-- A type is contractible: it has a center equal to every element. -/
structure IsContr (α : Type u) where
  center : α
  contract : ∀ x : α, center = x

/-- A type is a proposition: every two elements are equal. -/
abbrev IsProp (α : Type u) : Prop := ∀ x y : α, x = y

end Prelude
