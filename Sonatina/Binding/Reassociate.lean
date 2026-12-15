import Sonatina.Binding.Contraction

/-!
# Reassociate a supplied contraction tree

Read the matching and overlap out of the two composition proofs. Even a
split with a vacant side can permute all the surviving occurrences.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {A B D Z X : List S} {k : Bool}

abbrev Vacant (A : List S) := {x : S} → Elem x A → Empty

namespace Split

/-- With the left side empty the ordered split consists of right steps. -/
def onlyRight : {k : Bool} → {A B D : List S} → (w : Split k A B D) → Vacant A →
    (P : {A B D : List S} → Split k A B D → Type v) →
    ((T : List S) → P (allRight k T)) → P w
  | _, _, _, _, .nil, _, _, base => base []
  | _, _, _, _, .left _, empty, _, _ => (empty .here).elim
  | _, _, x :: _, _, .right w, empty, P, base =>
    w.onlyRight empty (fun s => P (.right (x := x) s)) (fun T => base (x :: T))
  | _, _, _, _, .both _, empty, _, _ => (empty .here).elim

def onlyLeft : {A B D : List S} → (w : Split false A B D) → Vacant B →
    (P : {A B D : List S} → Split false A B D → Type v) →
    ((T : List S) → P (allLeft false T)) → P w
  | _, _, _, .nil, _, _, base => base []
  | x :: _, _, _, .left w, empty, P, base =>
    w.onlyLeft empty (fun s => P (.left (x := x) s)) (fun T => base (x :: T))
  | _, _, _, .right _, empty, _, _ => (empty .here).elim

end Split

namespace BagSplit

def onlyRight (w : BagSplit k A B D) (empty : Vacant A) (P : BagSplit k A B D → Type v)
    (base : (T : List S) → (l : Elem.Same [] A) → (r : Elem.Same T B) →
      (o : Elem.Same T D) → P ⟨l, r, o, .allRight k T⟩) : P w :=
  w.parts.onlyRight (fun i => empty ((w.permL _).to i))
    (fun {xs ys zs} s => (l : Elem.Same xs A) → (r : Elem.Same ys B) →
      (o : Elem.Same zs D) → P ⟨l, r, o, s⟩)
    base w.permL w.permR w.permOut

def onlyLeft (w : BagSplit false A B D) (empty : Vacant B) (P : BagSplit false A B D → Type v)
    (base : (T : List S) → (l : Elem.Same T A) → (r : Elem.Same [] B) →
      (o : Elem.Same T D) → P ⟨l, r, o, .allLeft false T⟩) : P w :=
  w.parts.onlyLeft (fun i => empty ((w.permR _).to i))
    (fun {xs ys zs} s => (l : Elem.Same xs A) → (r : Elem.Same ys B) →
      (o : Elem.Same zs D) → P ⟨l, r, o, s⟩)
    base w.permL w.permR w.permOut

end BagSplit

namespace Binds

variable {E I E' I' : List S}

/-- An empty supply forces every import to survive. Keep its numbering. -/
def residual (w : Binds [] I E' I') :
    (p : Elem.Same I I') × ((x : S) → (i : Elem x I) →
      w.resolve i ≡ .inr ((p x).to i)) :=
  w.imports.onlyLeft (fun i => (w.exports.fromRight i).ofNil)
    (fun s => (p : Elem.Same I I') × ((x : S) → (i : Elem x I) →
      (Binds.mk s w.exports).resolve i ≡ .inr ((p x).to i)))
    (fun _ l r o =>
      ⟨o.symm.trans l, fun x i =>
        Identity.cong (fun z => Sum.elim Sum.inr (fun j => Sum.inl (w.exports.fromRight j))
          (Sum.map (l x).to (r x).to z)) (Split.classifyLeft ((o x).inv i))⟩)

/-- With no residuals on either side, binding determines a typed bijection. -/
def matched (w : Binds E I E' I') (e : Vacant E') (a : Vacant I') :
    (p : Elem.Same I E) × ((x : S) → (i : Elem x I) →
      w.resolve i ≡ .inl ((p x).to i)) :=
  let P := fun (s : BagSplit false I' w.bound I) (t : BagSplit true E' w.bound E) =>
    (p : Elem.Same I E) × ((x : S) → (i : Elem x I) →
      (Binds.mk s t).resolve i ≡ .inl ((p x).to i))
  w.imports.onlyRight a (fun s => P s w.exports) fun _ l r o =>
    w.exports.onlyRight e (P ⟨l, r, o, .allRight false _⟩) fun _ _ r' o' =>
      ⟨((o.symm.trans r).trans r'.symm).trans o', fun x i =>
        let get := fun j => (o' x).to
          ((Split.allRight true _).fromRight ((r' x).inv j))
        (Identity.cong (fun z => Sum.elim Sum.inr (fun j => Sum.inl (get j))
          (Sum.map (l x).to (r x).to z)) (Split.classifyRight ((o x).inv i))).trans
          (Identity.cong (fun j => Sum.inl ((o' x).to j))
            (Split.keepRight true ((r' x).inv ((r x).to ((o x).inv i)))))⟩

end Binds

namespace Contracted

variable (t : Contracted A B D Z) (p : Elem.Same A X)

/-- Pull the overlap back along both reindexings of surviving imports. -/
def overlap : BagSplit true A B D :=
  { t.inner.imports with
    permL := t.inner.imports.permL.trans t.inner.bindRight.residual.1.symm
    permR := t.inner.imports.permR.trans t.inner.bindLeft.residual.1.symm }

def matching :=
  t.outer.bindRight.matched (fun i => (t.outer.exports.fromRight i).ofNil)
    (fun i => (t.outer.imports.fromLeft i).ofNil)

def cover : Cover A B D Z := ⟨t.overlap, t.matching.1⟩

def sharedPath (x : S) (i : Site A B x) :
    t.inner.shared i ≡ (Comp.contract t.overlap).shared i :=
  match i with
  | .inl j =>
    (Identity.cong (fun z => Sum.elim Elem.ofNil id (Sum.map id t.inner.imports.fromLeft z))
      (t.inner.bindRight.residual.2 x j)).trans (Comp.shareLeft t.overlap j).symm
  | .inr j =>
    (Identity.cong (fun z => Sum.elim Elem.ofNil id (Sum.map id t.inner.imports.fromRight z))
      (t.inner.bindLeft.residual.2 x j)).trans (Comp.shareRight t.overlap j).symm

def outerPath (x : S) (i : Elem x D) :
    t.outer.destination i ≡ (Comp.hide t.matching.1).destination i :=
  (Identity.cong (fun z => Sum.elim id Elem.ofNil (Sum.map id t.outer.imports.fromLeft z))
    (t.matching.2 x i)).trans (Comp.hideRoute t.matching.1 i).symm

/-- Choose the numbering of the new intermediate interface. -/
def reassociate : Reexported A B X Z := t.cover.reexport p

/-- The comparison starts at the supplied witnesses, including any internal
permutations in the two joins. -/
def preserves : SameRoute t (t.reassociate p) := fun x i =>
  (Identity.cong t.outer.destination (t.sharedPath x i)).trans
    ((t.outerPath x ((Comp.contract t.overlap).shared i)).trans (t.cover.agrees p x i))

end Contracted

end Sonatina.Binding
