import Sonatina.Binding.Interface
import Sonatina.Core.Route

/-!
# Reassociate two importing fragments and one provider

The shared requirement of the callers can be bound once and hidden, or
the second caller can bind first and leave the first caller's entries
visible. In both trees the source of a transfer is an original occurrence.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u y w

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {A B D Z X : List S} {x : S}

/-- The two leaves are tagged even if their entire import contexts coincide. -/
abbrev Site (A B : List S) (x : S) := Elem x A ⊕ Elem x B

namespace Comp

def shared (s : Comp (need A) (need B) (need D)) : Site A B x → Elem x D :=
  Sum.elim (fun i => Sum.elim Elem.ofNil id (s.left i))
    (fun i => Sum.elim Elem.ofNil id (s.right i))

def destination (s : Comp (need D) (offer Z) closed) (i : Elem x D) : Elem x Z :=
  Sum.elim id Elem.ofNil (s.left i)

def exposed (s : Comp (need B) (offer Z) (offer X)) (i : Elem x X) : Elem x Z :=
  Sum.elim Elem.ofNil id (s.expose i)

def direct (s : Comp (need B) (offer Z) (offer X)) (i : Elem x B) : Elem x Z :=
  Sum.elim id Elem.ofNil (s.left i)

def shareLeft (w : BagSplit true A B D) (i : Elem x A) :
    (contract w).shared (.inl i) ≡ w.fromLeft i :=
  Identity.cong (fun r => Sum.elim Elem.ofNil id (Sum.map id w.fromLeft r))
    (Binds.unboundRoute i)

def shareRight (w : BagSplit true A B D) (i : Elem x B) :
    (contract w).shared (.inr i) ≡ w.fromRight i :=
  Identity.cong (fun r => Sum.elim Elem.ofNil id (Sum.map id w.fromRight r))
    (Binds.unboundRoute i)

def hideRoute (p : Elem.Same D Z) (i : Elem x D) :
    (hide p).destination i ≡ (p x).to i :=
  Identity.cong (fun r => Sum.elim id Elem.ofNil (Sum.map id (hide p).imports.fromLeft r))
    (Binds.consumeRoute p i)

def directRoute (w : BagSplit true X B Z) (i : Elem x B) :
    (reexport w).direct i ≡ w.fromRight i :=
  Identity.cong (fun r => Sum.elim id Elem.ofNil (Sum.map id (reexport w).imports.fromLeft r))
    (Binds.keepRoute w i)

def exposedRoute (w : BagSplit true X B Z) (i : Elem x X) :
    (reexport w).exposed i ≡ w.fromLeft i :=
  Identity.cong (fun r => Sum.elim Elem.ofNil id
    (Sum.map (reexport w).bindLeft.exports.fromLeft w.fromLeft (Sum.map id id r)))
    (Split.classifyRight i)

end Comp

/-- Retain both actual composition witnesses of a factorization. -/
structure Contracted (A B D Z : List S) where
  inner : Comp (need A) (need B) (need D)
  outer : Comp (need D) (offer Z) closed

structure Reexported (A B X Z : List S) where
  inner : Comp (need B) (offer Z) (offer X)
  outer : Comp (need A) (offer X) closed

def Contracted.route (t : Contracted A B D Z) (x : S) : Route (Elem x Z) (Site A B x) :=
  .via t.inner.shared (.enter t.outer.destination)

def Reexported.route (t : Reexported A B X Z) (x : S) : Route (Elem x Z) (Site A B x) :=
  .casesOf (.via t.outer.destination (.enter t.inner.exposed)) (.enter t.inner.direct)

abbrev Contracted.resolve (t : Contracted A B D Z) (x : S) := (t.route x).resolve
abbrev Reexported.resolve (t : Reexported A B X Z) (x : S) := (t.route x).resolve

/-- The public occurrences and the particular binder reached are invariant. -/
def SameRoute (l : Contracted A B D Z) (r : Reexported A B X Z) :=
  (x : S) → (i : Site A B x) → l.resolve x i ≡ r.resolve x i

/-- Pull back any assignment of typed addresses along both trees. -/
def SameRoute.address {l : Contracted A B D Z} {r : Reexported A B X Z} (w : SameRoute l r)
    {Addr : S → Type y} (env : (x : S) → Elem x Z → Addr x) (x : S) (i : Site A B x) :
    env x (l.resolve x i) ≡ env x (r.resolve x i) :=
  Identity.cong (env x) (w x i)

/-- Every execution of the selected body, including its evidence, can
be wrapped in either routing derivation. -/
def SameRoute.runs {l : Contracted A B D Z} {r : Reexported A B X Z} (w : SameRoute l r)
    (x : S) {Y : Type y} (body : Rel.{u,y,w} (Elem x Z) Y) :
    Rel.Agreement (Route.run body (l.route x)) (Route.run body (r.route x)) :=
  Route.lift body (w x)

/-- An arbitrary typed overlap and a permutation matching every remaining
requirement to the provider. No decidable equality of signatures is needed. -/
structure Cover (A B D Z : List S) where
  overlap : BagSplit true A B D
  bind : Elem.Same D Z

namespace Cover

variable (c : Cover A B D Z) (p : Elem.Same A X)

def contract : Contracted A B D Z :=
  ⟨.contract c.overlap, .hide c.bind⟩

/-- The overlap that grouped imports now determines which exports to keep.
The fresh numbering of those exports is used at both ends of the cut. -/
def expose : BagSplit true X B Z :=
  { c.overlap.renameOut c.bind with permL := c.overlap.permL.trans p }

def reexport : Reexported A B X Z :=
  ⟨.reexport (c.expose p), .hide p⟩

def leftPath (i : Elem x A) :
    (c.contract.route x).resolve (.inl i) ≡ ((c.reexport p).route x).resolve (.inl i) :=
  let o := c.overlap
  let k := (c.bind x).to
  let first := (Comp.hideRoute c.bind ((Comp.contract o).shared (.inl i))).trans
    (Identity.cong k (Comp.shareLeft o i))
  let second := (Identity.cong (Comp.reexport (c.expose p)).exposed (Comp.hideRoute p i)).trans
    ((Comp.exposedRoute (c.expose p) ((p x).to i)).trans
      (Identity.cong (fun j => k (o.fromLeft j)) ((p x).invTo i)))
  first.trans second.symm

def rightPath (i : Elem x B) :
    (c.contract.route x).resolve (.inr i) ≡ ((c.reexport p).route x).resolve (.inr i) :=
  let o := c.overlap
  (Comp.hideRoute c.bind ((Comp.contract o).shared (.inr i))).trans
    ((Identity.cong (c.bind x).to (Comp.shareRight o i)).trans
      (Comp.directRoute (c.expose p) i).symm)

def agrees : SameRoute c.contract (c.reexport p)
  | _, .inl i => c.leftPath p i
  | _, .inr i => c.rightPath p i

end Cover
end Sonatina.Binding
