import Init

/-!
# Isomorphisms and pointwise equality

Isomorphisms (`Iso`), pointwise function equality (`Homotopy`), contractibility (`IsContr`),
and propositional types (`IsProp`) over Lean's native zero-axiom `Eq`.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v w z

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

/-- A family on `α`, as a family on `β`. -/
abbrev Moved (e : Iso α β) (Q : α → Type w) : β → Type w := fun y => Q (e.inv y)

/-- Evidence at `x` moves to evidence at `e.to x` along the round-trip equality. -/
def across (e : Iso α β) (Q : α → Type w) (x : α) (evidence : Q x) : e.Moved Q (e.to x) :=
  Eq.rec (motive := fun z _ => Q z) evidence (e.invTo x).symm

/-- Evidence at `e.to x` in the moved family returns to evidence at `x`. -/
def back (e : Iso α β) (Q : α → Type w) (x : α) (evidence : e.Moved Q (e.to x)) : Q x :=
  Eq.rec (motive := fun z _ => Q z) evidence (e.invTo x)

private theorem recSymmRec {Q : α → Type w} {a b : α} (h : a = b) (x : Q b) :
    Eq.rec (motive := fun z _ => Q z) (Eq.rec (motive := fun z _ => Q z) x h.symm) h = x := by
  cases h; rfl

private theorem recRecSymm {Q : α → Type w} {a b : α} (h : a = b) (x : Q a) :
    Eq.rec (motive := fun z _ => Q z) (Eq.rec (motive := fun z _ => Q z) x h) h.symm = x := by
  cases h; rfl

/-- The round trip of evidence at `x`: across, and then back. -/
theorem backAcross (e : Iso α β) (Q : α → Type w) (x : α) (evidence : Q x) :
    e.back Q x (e.across Q x evidence) = evidence :=
  recSymmRec (e.invTo x) evidence

/-- The round trip of evidence at `e.to x`: back, and then across. -/
theorem acrossBack (e : Iso α β) (Q : α → Type w) (x : α) (evidence : e.Moved Q (e.to x)) :
    e.across Q x (e.back Q x evidence) = evidence :=
  recRecSymm (e.invTo x) evidence

/-- An isomorphism of the fibres at each element gives an isomorphism of the sums. -/
def sigmaFiber {B : Type u} {C : B → Type v} {C' : B → Type w}
    (φ : (b : B) → Iso (C b) (C' b)) : Iso ((b : B) × C b) ((b : B) × C' b) where
  to x := Sigma.casesOn x fun b c => ⟨b, (φ b).to c⟩
  inv x := Sigma.casesOn x fun b c => ⟨b, (φ b).inv c⟩
  invTo x := Sigma.casesOn x fun b c => congrArg (Sigma.mk b) ((φ b).invTo c)
  toInv x := Sigma.casesOn x fun b c => congrArg (Sigma.mk b) ((φ b).toInv c)

private theorem sigmaBaseBack {B' : Type u} {B : Type v} (e : Iso B' B) (C : B → Type w)
    {b b' : B'} (h : b = b') (p : e.to b = e.to b') (c : C (e.to b')) :
    (⟨b, p.symm ▸ c⟩ : (x : B') × C (e.to x)) = ⟨b', c⟩ := by
  cases h
  rfl

private theorem sigmaMkEq {B : Type u} {C : B → Type w} {b b' : B}
    (h : b = b') (c : C b) :
    (⟨b', h ▸ c⟩ : (x : B) × C x) = ⟨b, c⟩ := by
  cases h
  rfl

/-- An isomorphism `e` of the bases gives an isomorphism of the sums of a family `C` on the
second base. -/
def sigmaBase {B' : Type u} {B : Type v} (e : Iso B' B) (C : B → Type w) :
    Iso ((b' : B') × C (e.to b')) ((b : B) × C b) where
  to x := ⟨e.to x.1, x.2⟩
  inv y := ⟨e.inv y.1, (e.toInv y.1).symm ▸ y.2⟩
  invTo x := sigmaBaseBack e C (e.invTo x.1) (e.toInv (e.to x.1)) x.2
  toInv y := sigmaMkEq (C := C) (e.toInv y.1).symm y.2

/-- An isomorphism of the bases, and an isomorphism of the fibres over it, give an isomorphism
of the sums. -/
def sigma {B' : Type u} {B : Type v} {C' : B' → Type w} {C : B → Type z} (e : Iso B' B)
    (φ : (b' : B') → Iso (C' b') (C (e.to b'))) : Iso ((b' : B') × C' b') ((b : B) × C b) :=
  (sigmaFiber φ).trans (sigmaBase e C)

/-- Contract a family indexed by lifted equalities from a fixed origin. -/
def contract {α : Type u} {x₀ : α} (H : (m : α) → ULift.{v} (PLift (x₀ = m)) → Type w) :
    Iso ((m : α) × (e : ULift.{v} (PLift (x₀ = m))) × H m e) (H x₀ ⟨⟨rfl⟩⟩) where
  to t :=
    match t with
    | ⟨_, ⟨⟨rfl⟩⟩, h⟩ => h
  inv h := ⟨x₀, ⟨⟨rfl⟩⟩, h⟩
  invTo t := by
    rcases t with ⟨_, ⟨⟨rfl⟩⟩, _⟩
    rfl
  toInv _ := rfl

/-- Contract a family indexed by equalities from a fixed origin. -/
def contractAt {α : Type u} {a : α} (H : (b : α) → PLift (a = b) → Type w) :
    Iso ((b : α) × (e : PLift (a = b)) × H b e) (H a ⟨rfl⟩) where
  to t :=
    match t with
    | ⟨_, ⟨rfl⟩, h⟩ => h
  inv h := ⟨a, ⟨rfl⟩, h⟩
  invTo t := by
    rcases t with ⟨_, ⟨rfl⟩, _⟩
    rfl
  toInv _ := rfl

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
