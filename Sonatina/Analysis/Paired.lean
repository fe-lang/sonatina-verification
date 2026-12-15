import Prelude

/-! # Relational contracts for pairs of total functions -/

set_option autoImplicit false

universe x y w z o

namespace Sonatina.Contextual

open Prelude Prelude.Container
open scoped Prelude

def Kernel {O : Type o} {Y : Type y} (T : Y → O) (y z : Y) := T y ≡ T z

variable {X : Type x} {Y : Type y}

/-- A request is a pair of inputs. The response contains both outputs. -/
abbrev paired (X : Type x) (Y : Type y) : Container where
  Shape := X × X
  Pos _ := Y × Y

abbrev Spec (X : Type x) (Y : Type y) := DepPoly.{x, y, w, z} (paired X Y)

def pair (f g : X → Y) : Section (paired X Y) := fun x => (f x.1, g x.2)

abbrev Entry (r : Spec X Y) := (x : X × X) × r.Pre x

/-- Indexing by the entire entry preserves the particular precondition witness. -/
abbrev Result (r : Spec X Y) (i : Entry r) := (y : Y × Y) × r.Post i.1 i.2 y

/-- A joint run projects to each underlying function. -/
structure Lift (r : Spec X Y) (f g : X → Y) where
  run : (i : Entry r) → Result r i
  left : (i : Entry r) → (run i).1.1 ≡ f i.1.1
  right : (i : Entry r) → (run i).1.2 ≡ g i.1.2

variable {r : Spec X Y} {l m : X → Y}

def makeLift (h : Evidence r (pair l m)) : Lift r l m where
  run i := ⟨pair l m i.1, h i.1 i.2⟩
  left _ := .refl
  right _ := .refl

def Lift.evidence (w : Lift r l m) : Evidence r (pair l m) :=
  fun x pre =>
    let i : Entry r := ⟨x, pre⟩
    Identity.transport (r.Post x pre)
      (Identity.cong₂ Prod.mk (w.left i) (w.right i)) (w.run i).2

end Sonatina.Contextual
