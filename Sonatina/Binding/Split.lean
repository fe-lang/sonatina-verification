import Prelude

/-!
# Proof-relevant separation of typed label bags

Rouvoet, Correct by Construction Language Implementations, TU Delft, 2021,
Figs. 4.7 and 5.9. A position is an occurrence of a particular signature.
The three permutations act on occurrences, including repeated signatures.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u
namespace Sonatina.Binding

open Prelude
open scoped Prelude

/-- Only the overlapping relation can take a head from both lists. -/
inductive Split {S : Type u} : Bool → List S → List S → List S → Type u where
  | nil {k} : Split k [] [] []
  | left {k x A B C} : Split k A B C → Split k (x :: A) B (x :: C)
  | right {k x A B C} : Split k A B C → Split k A (x :: B) (x :: C)
  | both {x A B C} : Split true A B C → Split true (x :: A) (x :: B) (x :: C)

variable {S : Type u} {A B C D : List S} {k : Bool} {x : S}

namespace Split

def fromLeft : {k : Bool} → {A B C : List S} → Split k A B C → {x : S} →
    Elem x A → Elem x C
  | _, _, _, _, .nil, _, i => i.ofNil
  | _, _, _, _ :: cs, .left w, _, i =>
    i.consCases (motive := fun y _ => Elem y (_ :: cs)) .here
      (fun _ j => .there (w.fromLeft j))
  | _, _, _, _, .right w, _, i => .there (w.fromLeft i)
  | _, _, _, _ :: cs, .both w, _, i =>
    i.consCases (motive := fun y _ => Elem y (_ :: cs)) .here
      (fun _ j => .there (w.fromLeft j))

def fromRight : {k : Bool} → {A B C : List S} → Split k A B C → {x : S} →
    Elem x B → Elem x C
  | _, _, _, _, .nil, _, i => i.ofNil
  | _, _, _, _, .left w, _, i => .there (w.fromRight i)
  | _, _, _, _ :: cs, .right w, _, i =>
    i.consCases (motive := fun y _ => Elem y (_ :: cs)) .here
      (fun _ j => .there (w.fromRight j))
  | _, _, _, _ :: cs, .both w, _, i =>
    i.consCases (motive := fun y _ => Elem y (_ :: cs)) .here
      (fun _ j => .there (w.fromRight j))

/-- A disjoint split classifies each occurrence unambiguously. -/
def classify : {A B C : List S} → Split false A B C → {x : S} →
    Elem x C → Elem x A ⊕ Elem x B
  | _, _, _, .nil, _, i => i.ofNil
  | a :: as, bs, _, .left w, _, i =>
    i.consCases (motive := fun y _ => Elem y (a :: as) ⊕ Elem y bs) (.inl .here)
      (fun _ j => Sum.map Elem.there id (w.classify j))
  | as, b :: bs, _, .right w, _, i =>
    i.consCases (motive := fun y _ => Elem y as ⊕ Elem y (b :: bs)) (.inr .here)
      (fun _ j => Sum.map id Elem.there (w.classify j))

def allLeft (k : Bool) : (A : List S) → Split k A [] A
  | [] => .nil
  | _ :: xs => .left (allLeft k xs)

def allRight (k : Bool) : (B : List S) → Split k [] B B
  | [] => .nil
  | _ :: xs => .right (allRight k xs)

def classifyLeft : {A : List S} → {x : S} → (i : Elem x A) →
    (allLeft false A).classify i ≡ .inl i
  | _, _, .here => .refl
  | _, _, .there i => Identity.cong (Sum.map Elem.there id) (classifyLeft i)

def classifyRight : {A : List S} → {x : S} → (i : Elem x A) →
    (allRight false A).classify i ≡ .inr i
  | _, _, .here => .refl
  | _, _, .there i => Identity.cong (Sum.map id Elem.there) (classifyRight i)

def keepRight (k : Bool) : {A : List S} → {x : S} → (i : Elem x A) →
    (allRight k A).fromRight i ≡ i
  | _, _, .here => .refl
  | _, _, .there i => Identity.cong Elem.there (keepRight k i)

end Split

/-- A list split up to three typed permutations. -/
structure BagSplit (k : Bool) (A B C : List S) where
  {xs : List S}
  {ys : List S}
  {zs : List S}
  permL : Elem.Same xs A
  permR : Elem.Same ys B
  permOut : Elem.Same zs C
  parts : Split k xs ys zs

namespace BagSplit

def ordered (w : Split k A B C) : BagSplit k A B C :=
  ⟨.refl _, .refl _, .refl _, w⟩

def fromLeft (w : BagSplit k A B C) (i : Elem x A) : Elem x C :=
  (w.permOut x).to (w.parts.fromLeft ((w.permL x).inv i))

def fromRight (w : BagSplit k A B C) (i : Elem x B) : Elem x C :=
  (w.permOut x).to (w.parts.fromRight ((w.permR x).inv i))

def classify (w : BagSplit false A B C) (i : Elem x C) : Elem x A ⊕ Elem x B :=
  Sum.map (w.permL x).to (w.permR x).to (w.parts.classify ((w.permOut x).inv i))

def renameOut (w : BagSplit k A B C) (p : Elem.Same C D) : BagSplit k A B D :=
  { w with permOut := w.permOut.trans p }

end BagSplit
end Sonatina.Binding
