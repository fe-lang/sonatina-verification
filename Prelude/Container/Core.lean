import Prelude.Iso

/-!
# Containers, extensions, and morphisms

Containers, their polynomial extensions, and shape/position morphisms.

A container `C` has a type of shapes `C.Shape` and a type of positions `C.Pos s` at each shape.
Its extension at a type `α` is `C.Ext α = (s : C.Shape) × (C.Pos s → α)`: a shape with an `α` at
each position. The shapes, the positions, and the values have independent universe levels. A
morphism `Hom C D` has a map of the shapes and a backward map of the positions, and
`Hom.apply` is its action on an extension.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' s'' p'' s''' p''' u v w z

namespace Prelude

/-- A type of shapes with a type of positions at each shape. The shapes and the positions have
independent universe levels. -/
structure Container where
  /-- The shapes. -/
  Shape : Type s
  /-- The positions of a shape. -/
  Pos : Shape → Type p

namespace Container

/-- A shape with an `α` at each of its positions. A position can hold a value or a reference,
and two positions can hold the same reference. -/
def Ext (C : Container.{s, p}) (α : Type u) : Type (max s p u) :=
  (shape : C.Shape) × (C.Pos shape → α)

variable (C : Container.{s, p})
variable {α : Type u} {β : Type v} {γ : Type w}

/-- Relabel positions while retaining the shape. The two types of values can be in different
universes. -/
def map (f : α → β) (x : C.Ext α) : C.Ext β :=
  ⟨x.1, fun i => f (x.2 i)⟩

/-- The map by the identity function is the identity. -/
theorem mapId (x : C.Ext α) : C.map id x = x := rfl

/-- The map by a composite is the composite of the maps. -/
theorem mapComp (f : α → β) (g : β → γ) (x : C.Ext α) :
    C.map g (C.map f x) = C.map (g ∘ f) x := rfl

/-- Lean's `Functor` interface of an extension, with `map`. -/
instance : Functor C.Ext where
  map := C.map

/-- Lean's `LawfulFunctor` interface of an extension. -/
instance : LawfulFunctor C.Ext where
  map_const := rfl
  id_map _ := rfl
  comp_map _ _ _ := rfl

namespace Ext

/-- Type-valued evidence at every occupied position. -/
def All (P : α → Type v) (x : C.Ext α) : Type (max p v) :=
  (i : C.Pos x.1) → P (x.2 i)

end Ext

/-- A shape map and a contravariant map of positions. The position map can select, repeat, or
reorder the positions of the source. -/
structure Hom (C : Container.{s, p}) (D : Container.{s', p'}) where
  /-- The map of the shapes. -/
  shape : C.Shape → D.Shape
  /-- The backward map of the positions at each shape. -/
  position : (s : C.Shape) → D.Pos (shape s) → C.Pos s

namespace Hom

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}

/-- The identity morphism. -/
def id (C : Container.{s, p}) : Hom C C where
  shape := _root_.id
  position _ := _root_.id

/-- Composition in traversal order: first `f`, then `g`. -/
def trans (f : Hom C D) (g : Hom D E) : Hom C E where
  shape s := g.shape (f.shape s)
  position s i := f.position s (g.position (f.shape s) i)

/-- The action of a morphism on an extension: the image of the shape, with the value at the
source position of each position. -/
def apply (f : Hom C D) (x : C.Ext α) : D.Ext α :=
  ⟨f.shape x.1, fun i => x.2 (f.position x.1 i)⟩

/-- The action of a morphism commutes with a map of the values. -/
theorem natural (f : Hom C D) (g : α → β) (x : C.Ext α) :
    f.apply (C.map g x) = D.map g (f.apply x) := rfl

/-- The identity morphism is a left unit of composition. -/
theorem idTrans (f : Hom C D) : (id C).trans f = f := rfl

/-- The identity morphism is a right unit of composition. -/
theorem transId (f : Hom C D) : f.trans (id D) = f := rfl

/-- Composition of morphisms is associative. -/
theorem transAssoc {F : Container} (f : Hom C D) (g : Hom D E) (h : Hom E F) :
    (f.trans g).trans h = f.trans (g.trans h) := rfl

/-- The action of the identity morphism is the identity. -/
theorem applyId (x : C.Ext α) : (id C).apply x = x := rfl

/-- The action of a composite is the composite of the actions. -/
theorem applyTrans (f : Hom C D) (g : Hom D E) (x : C.Ext α) :
    (f.trans g).apply x = g.apply (f.apply x) := rfl

end Hom

/-- The constant polynomial with value `α`: a shape is a value, and it has no position. -/
def const (α : Type u) : Container.{u, 0} where
  Shape := α
  Pos _ := Empty

/-- The polynomial with no shape. An implementation by calls to it makes no call. -/
def zero : Container.{s, p} where
  Shape := PEmpty
  Pos _ := PEmpty

/-- The polynomial with one shape and one position. -/
def identity : Container.{0, 0} where
  Shape := Unit
  Pos _ := Unit

/-- A choice of a shape from either container. The positions have a `ULift`, so the positions
of the two containers can be in different universes. -/
def sum (C : Container.{s, p}) (D : Container.{s', p'}) :
    Container.{max s s', max p p'} where
  Shape := Sum C.Shape D.Shape
  Pos
    | .inl a => ULift.{p'} (C.Pos a)
    | .inr b => ULift.{p} (D.Pos b)

variable {C : Container.{s, p}} {D : Container.{s', p'}}

/-- An extension of one of two containers, as an extension of their sum. It adds the lift of
the positions. -/
def sumIn : Sum (C.Ext α) (D.Ext α) → (C.sum D).Ext α
  | .inl x => ⟨.inl x.1, fun i => x.2 i.down⟩
  | .inr x => ⟨.inr x.1, fun i => x.2 i.down⟩

/-- An extension of a sum, as an extension of one of the two containers. It removes the lift
of the positions. -/
def sumOut : (C.sum D).Ext α → Sum (C.Ext α) (D.Ext α)
  | ⟨.inl s, f⟩ => .inl ⟨s, fun i => f ⟨i⟩⟩
  | ⟨.inr s, f⟩ => .inr ⟨s, fun i => f ⟨i⟩⟩

/-- The extension of a sum is the sum of the extensions. -/
def sumIso : Iso (Sum (C.Ext α) (D.Ext α)) ((C.sum D).Ext α) where
  to := sumIn
  inv := sumOut
  invTo
    | .inl _ => rfl
    | .inr _ => rfl
  toInv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl

/-- The sum of a family of containers: a choice of an index and of a shape from the container
at that index. The index type has its own universe level. -/
def sigma {ι : Type z} (F : ι → Container.{s, p}) : Container.{max z s, p} where
  Shape := (i : ι) × (F i).Shape
  Pos a := (F a.1).Pos a.2

namespace Hom

variable {ι : Type z} {F : ι → Container.{s, p}}

/-- The inclusion of one member of a family. -/
def inj (F : ι → Container.{s, p}) (i : ι) : Hom (F i) (sigma F) where
  shape a := ⟨i, a⟩
  position _ := _root_.id

/-- The morphism out of a family sum that has a given morphism at each index. -/
def copair (f : (i : ι) → Hom (F i) D) : Hom (sigma F) D where
  shape a := (f a.1).shape a.2
  position a := (f a.1).position a.2

/-- The copairing after the inclusion of one member is the morphism at that index. -/
theorem injCopair (f : (i : ι) → Hom (F i) D) (i : ι) : (inj F i).trans (copair f) = f i := rfl

/-- A morphism out of a family sum is the copairing of its restrictions. -/
theorem copairInj (f : Hom (sigma F) D) : copair (fun i => (inj F i).trans f) = f := rfl

end Hom

end Container

end Prelude
