import Prelude.Container.Core

/-!
# Agreement of extensions and of morphisms

Pointwise equality of container extensions and morphisms without function extensionality.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' s'' p'' s''' p''' u v w

namespace Prelude.Container

variable {α : Type u}

namespace Ext

variable (C : Container.{s, p})

/-- Agreement of the shape and every value, across position transport. -/
structure Agreement (x y : C.Ext α) : Prop where
  /-- The equality of the two shapes. -/
  shape : x.1 = y.1
  /-- The equality of the two values at each position, across the transport of the position. -/
  values : ∀ i : C.Pos x.1, x.2 i = y.2 (shape ▸ i)

namespace Agreement

variable {C}

/-- Eliminate the shape equality while retaining the pointwise value equality. -/
def ind (motive : (x y : C.Ext α) → Agreement C x y → Sort w)
    (base : (a : C.Shape) → (f g : C.Pos a → α) → (h : Homotopy f g) →
      motive ⟨a, f⟩ ⟨a, g⟩ ⟨rfl, h⟩)
    {x y : C.Ext α} (h : Agreement C x y) : motive x y h :=
  Eq.rec (motive := fun b shape => (g : C.Pos b → α) →
      (values : ∀ i : C.Pos x.1, x.2 i = g (shape ▸ i)) →
      motive x ⟨b, g⟩ ⟨shape, values⟩)
    (fun g values => base x.1 x.2 g values) h.shape y.2 h.values

theorem refl (x : C.Ext α) : Agreement C x x := ⟨rfl, fun _ => rfl⟩

theorem ofEq {x y : C.Ext α} (same : x = y) : Agreement C x y :=
  same ▸ refl x

theorem symm {x y : C.Ext α} (same : Agreement C x y) : Agreement C y x := by
  rcases x with ⟨a, f⟩
  rcases y with ⟨b, g⟩
  rcases same with ⟨shape, values⟩
  cases shape
  exact ⟨rfl, fun i => (values i).symm⟩

theorem trans {x y z : C.Ext α} (first : Agreement C x y) (second : Agreement C y z) :
    Agreement C x z := by
  rcases x with ⟨a, f⟩
  rcases y with ⟨b, g⟩
  rcases z with ⟨c, h⟩
  rcases first with ⟨s1, v1⟩
  rcases second with ⟨s2, v2⟩
  cases s1
  cases s2
  exact ⟨rfl, fun i => (v1 i).trans (v2 i)⟩

/-- A function of the values keeps the agreement. -/
theorem map {β : Type v} {x y : C.Ext α} (same : Agreement C x y) (f : α → β) :
    Agreement C (C.map f x) (C.map f y) :=
  ⟨same.shape, fun i => congrArg f (same.values i)⟩

/-- Two functions that agree pointwise give maps that agree, at two elements that agree. -/
theorem mapCongr {β : Type v} {x y : C.Ext α} {f g : α → β}
    (same : Agreement C x y) (h : Homotopy f g) :
    Agreement C (C.map f x) (C.map g y) :=
  ⟨same.shape, fun i => (congrArg f (same.values i)).trans (h (y.2 (same.shape ▸ i)))⟩

/-- A value-indexed specification is carried across each position separately. -/
def all {x y : C.Ext α} (same : Agreement C x y) (P : α → Type v)
    (proof : All C P x) : All C P y :=
  ind (fun x y _ => All C P x → All C P y)
    (fun _ _ _ h proof i => Eq.rec (motive := fun v _ => P v) (proof i) (h i)) same proof

end Agreement

end Ext

variable {C : Container.{s, p}} {D : Container.{s', p'}}

namespace Hom

/-- A morphism at one source shape is an extension of the target container. -/
def component (f : Hom C D) (a : C.Shape) : D.Ext (C.Pos a) :=
  ⟨f.shape a, f.position a⟩

/-- Agreement compares each routing decision using `Ext.Agreement`. -/
def Agreement (f g : Hom C D) : Prop :=
  ∀ a : C.Shape, Ext.Agreement D (f.component a) (g.component a)

namespace Agreement

theorem refl (f : Hom C D) : Agreement f f := fun a => Ext.Agreement.refl (f.component a)

theorem symm {f g : Hom C D} (h : Agreement f g) : Agreement g f :=
  fun a => (h a).symm

theorem trans {f g k : Hom C D} (h : Agreement f g) (j : Agreement g k) : Agreement f k :=
  fun a => (h a).trans (j a)

theorem ofEq {f g : Hom C D} (h : f = g) : Agreement f g :=
  h ▸ refl f

/-- Value action respects agreement in both the morphism and the supplied extension. -/
theorem apply {f g : Hom C D} {x y : C.Ext α} (h : Agreement f g)
    (k : Ext.Agreement C x y) : Ext.Agreement D (f.apply x) (g.apply y) := by
  rcases x with ⟨a, u⟩
  rcases y with ⟨b, v⟩
  rcases k with ⟨shape, values⟩
  cases shape
  exact Ext.Agreement.mapCongr (h a) values

end Agreement

/-- Composition respects agreement of the two morphisms. -/
theorem transCongr {E : Container.{s'', p''}} {f f' : Hom C D} {g g' : Hom D E}
    (h : Agreement f f') (k : Agreement g g') : Agreement (f.trans g) (f'.trans g') :=
  fun a => k.apply (h a)

end Hom

end Prelude.Container
