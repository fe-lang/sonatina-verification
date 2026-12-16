import Prelude.Container.Agreement

/-!
# Closed providers, specifications, and evidence

Closed providers, specifications, and dependent evidence for container interfaces.
`DepPoly` is Aberlé's `def:deppoly`, and `Evidence` is the one-call case of `⇒Dep`:
verification retains the supplied precondition witness and depends on the actual
response. Reindexing consumes identities of responses, not of whole functions.

A closed provider `Section C` gives a response at each shape. A specification `DepPoly C` has
a precondition on each shape, and a postcondition on each response that depends on the witness
of the precondition. `DepPoly.Map` is a map of two specifications of one interface, and
`DepPoly.Cartesian` is a map with an isomorphism at each response. `Evidence r provider` is
the evidence that a closed provider satisfies a specification.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' s'' p'' u v w z w' z' w'' z''

namespace Prelude.Container

/-- A closed provider of an interface: a response at each shape. -/
def Section (C : Container.{s, p}) := (a : C.Shape) → C.Pos a

namespace Ext

variable {C : Container.{s, p}} {α : Type u}

/-- The value of an element of an extension at the response of a closed provider. -/
def run (x : C.Ext α) (provider : Section C) : α := x.2 (provider x.1)

def Agreement.run {x y : C.Ext α} {f g : Section C}
    (h : Agreement C x y) (k : Homotopy f g) : x.run f ≡ y.run g :=
  ind (fun x y _ => x.run f ≡ y.run g)
    (fun a left _ values => (Identity.cong left (k a)).trans (values (g a))) h

end Ext

namespace Hom

variable {C : Container.{s, p}} {D : Container.{s', p'}}

/-- The interpretation of a morphism: the closed provider of its source, from a closed provider
of its target. -/
def run (f : Hom C D) (provider : Section D) : Section C :=
  fun a => (f.component a).run provider

def runCongr {f g : Hom C D} {provider provider' : Section D}
    (h : Agreement f g) (k : Homotopy provider provider') :
    Homotopy (f.run provider) (g.run provider') := fun a => (h a).run k

def runTrans {E : Container.{s'', p''}} (f : Hom C D) (g : Hom D E)
    (provider : Section E) :
    Homotopy ((f.trans g).run provider) (f.run (g.run provider)) := fun _ => .refl

def runId (provider : Section C) : Homotopy ((Hom.id C).run provider) provider :=
  fun _ => .refl

end Hom

variable {C : Container.{s, p}}

/-- A specification of an interface: a precondition on each shape, and a postcondition on each
response that depends on the witness of the precondition. -/
structure DepPoly (C : Container.{s, p}) where
  /-- The precondition on each shape. -/
  Pre : C.Shape → Type w
  /-- The postcondition on each response, over a witness of the precondition. -/
  Post : (a : C.Shape) → Pre a → C.Pos a → Type z

namespace DepPoly

variable {P : DepPoly.{s, p, w, z} C} {Q : DepPoly.{s, p, w', z'} C}
  {T : DepPoly.{s, p, w'', z''} C}

/-- Aberlé's dependent action with the continuation substituted into the goal
`K`. Choose one admission before seeing the reply. See C. B. Aberlé,
*Compositional Program Verification with Polynomial Functors in Dependent
Type Theory*, arXiv:2604.01303v1 (2026), p. 25, `⊙Dep`. -/
abbrev act (S : DepPoly.{s, p, w, z} C) (a : C.Shape) (K : C.Pos a → Type v) :=
  (h : S.Pre a) × ((d : C.Pos a) → S.Post a h d → K d)

/-- The reply map carries each response and its proof back to the first goal. -/
def act.comp {D : Container.{s', p'}} {B : DepPoly.{s', p', w', z'} D}
    {a : C.Shape} {d : D.Shape} {K : C.Pos a → Type v}
    (f : P.act a K) (back : D.Pos d → C.Pos a)
    (g : B.act d (fun i => P.Post a f.1 (back i))) :
    B.act d (fun i => K (back i)) :=
  ⟨g.1, fun i h => f.2 _ (g.2 i h)⟩

/-- At a fixed input index, each reply retains its output index. -/
abbrev atIndex (S : DepPoly.{s, p, w, z} C) (a : C.Shape) : Container :=
  ⟨S.Pre a, fun h => (d : C.Pos a) × S.Post a h d⟩

/-- A map over one interface takes an admission forward and evidence for each response
back to the postcondition of the supplied admission. It sends a witness of `P.Pre a` to a
witness of `Q.Pre a`. At each response, it takes evidence of `Q.Post` over the new witness back
to evidence of `P.Post` over the first witness. -/
abbrev Map (P : DepPoly.{s, p, w, z} C) (Q : DepPoly.{s, p, w', z'} C) :=
  (a : C.Shape) → (h : P.Pre a) → Q.act a (P.Post a h)

/-- The induced morphism maps replies at the same output index. -/
def Map.hom (f : Map P Q) (a : C.Shape) : Hom (P.atIndex a) (Q.atIndex a) where
  shape h := (f a h).1
  position h d := ⟨d.1, (f a h).2 d.1 d.2⟩

/-- The identity map of a specification. -/
def Map.id (P : DepPoly.{s, p, w, z} C) : Map P P :=
  fun _ pre => ⟨pre, fun _ post => post⟩

/-- Composition in traversal order: first `f`, then `g`. -/
def Map.trans (f : Map P Q) (g : Map Q T) : Map P T :=
  fun a h =>
    let step := f a h
    step.comp (fun i => i) (g a step.1)

/-- A cartesian map identifies the two fibres of response evidence at the mapped admission: it
has an isomorphism of the two types of response evidence at each response. -/
abbrev Cartesian (P : DepPoly.{s, p, w, z} C) (Q : DepPoly.{s, p, w', z'} C) :=
  (a : C.Shape) → (pre : P.Pre a) →
    (q : Q.Pre a) × ((o : C.Pos a) → Iso (Q.Post a q o) (P.Post a pre o))

/-- The map of a cartesian map. Its backward response map is the direction of each isomorphism
from `Q.Post` to `P.Post`. -/
def Cartesian.toMap (f : Cartesian P Q) : Map P Q :=
  fun a pre => ⟨(f a pre).1, fun o => ((f a pre).2 o).to⟩

def Cartesian.id (P : DepPoly.{s, p, w, z} C) : Cartesian P P :=
  fun _ pre => ⟨pre, fun _ => Iso.refl _⟩

def Cartesian.comp (f : Cartesian P Q) (g : Cartesian Q T) : Cartesian P T :=
  fun a pre => ⟨(g a (f a pre).1).1, fun o => ((g a (f a pre).1).2 o).trans ((f a pre).2 o)⟩

end DepPoly

/-- The specification of a family sum that has a given specification at each index. This is
Aberlé's `sumDep`. -/
def DepPoly.sigma {ι : Type u} {F : ι → Container.{s, p}}
    (r : (i : ι) → DepPoly.{s, p, w, z} (F i)) : DepPoly.{max u s, p, w, z} (sigma F) where
  Pre a := (r a.1).Pre a.2
  Post a := (r a.1).Post a.2

/-- Evidence that a closed provider satisfies a specification. -/
def Evidence (r : DepPoly.{s, p, w, z} C) (provider : Section C) :=
  (a : C.Shape) → (pre : r.Pre a) → r.Post a pre (provider a)

/-- The graph of a closed provider: the specification that has the response of the provider at
each shape. -/
def Section.graph (f : Section C) : DepPoly.{s, p, 0, p} C where
  Pre _ := PUnit
  Post a _ b := f a ≡ b

/-- A closed provider has evidence of its graph. -/
def Section.graphEvidence (f : Section C) : Evidence f.graph f := fun _ _ => .refl

/-- The closed provider of the polynomial with no shape. -/
def Section.zero : Section Container.zero.{s, p} := fun a => nomatch a

/-- The specification of the polynomial with no shape. -/
def DepPoly.zero : DepPoly.{s, p, w, z} Container.zero where
  Pre _ := PEmpty
  Post _ _ _ := PEmpty

/-- The specification that admits no call: no shape has a witness of its precondition. -/
def DepPoly.noCall (C : Container.{s, p}) : DepPoly.{s, p, w, z} C where
  Pre _ := PEmpty
  Post _ pre _ := nomatch pre

/-- Each specification of the polynomial with no shape has evidence. -/
def Evidence.zero (r : DepPoly.{s, p, w, z} Container.zero) : Evidence r Section.zero :=
  fun a => nomatch a

namespace Evidence

variable {r : DepPoly.{s, p, w, z} C} {f g h : Section C}

/-- Evidence moves along an identity of two providers at each shape. The transport moves the
evidence of the response, and it keeps the shape and the witness of the precondition. -/
def reindex (same : Homotopy f g) (e : Evidence r f) : Evidence r g :=
  fun a pre => Identity.transport (r.Post a pre) (same a) (e a pre)

/-- The move along the reflexivity is the identity, by computation. -/
def reindexRefl (e : Evidence r f) (a : C.Shape) (pre : r.Pre a) :
    reindex (Homotopy.refl f) e a pre ≡ e a pre := .refl

/-- The move along a composite is the two moves in sequence. -/
def reindexTrans (same : Homotopy f g) (next : Homotopy g h)
    (e : Evidence r f) (a : C.Shape) (pre : r.Pre a) :
    reindex (same.trans next) e a pre ≡ reindex next (reindex same e) a pre :=
  Identity.transportTrans (r.Post a pre) (same a) (next a) (e a pre)

/-- The move along an identity and then along its inverse is the identity. -/
def reindexSymm (same : Homotopy f g) (e : Evidence r f)
    (a : C.Shape) (pre : r.Pre a) :
    reindex same.symm (reindex same e) a pre ≡ e a pre :=
  Identity.transportSymm (r.Post a pre) (same a) (e a pre)

/-- The move respects an identity of the evidence at each shape and witness. -/
def reindexCongr (same : Homotopy f g) {e e' : Evidence r f}
    (k : (a : C.Shape) → (pre : r.Pre a) → e a pre ≡ e' a pre)
    (a : C.Shape) (pre : r.Pre a) : reindex same e a pre ≡ reindex same e' a pre :=
  Identity.cong (Identity.transport (r.Post a pre) (same a)) (k a pre)

end Evidence

/-- Transport provider evidence backward across a specification map. -/
def Evidence.map {C : Container.{s, p}} {r : DepPoly.{s, p, w, z} C}
    {t : DepPoly.{s, p, w', z'} C} (m : r.Map t) {f : Section C} (e : Evidence t f) :
    Evidence r f :=
  fun a pre =>
    match m a pre with
    | ⟨pre', back⟩ => back (f a) (e a pre')

end Prelude.Container
