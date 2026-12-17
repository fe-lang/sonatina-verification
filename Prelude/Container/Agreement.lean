import Prelude.Container.Core

/-!
# Agreement of extensions

Pointwise equality of container extensions without function extensionality.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' u v w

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

end Hom

end Prelude.Container
