import Prelude

/-!
# Proof-relevant separation of ordered contexts

A split assigns each occurrence to one child. It preserves the order within
each child, even when the same type occurs several times. See A. J. Rouvoet,
*Correct by Construction Language Implementations* (TU Delft, 2021), §§4.2–4.5.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v

namespace Sonatina.Binding

open Prelude
open scoped Prelude

inductive Split {S : Type u} : List S → List S → List S → Type u where
  | nil : Split [] [] []
  | left {x A B C} : Split A B C → Split (x :: A) B (x :: C)
  | right {x A B C} : Split A B C → Split A (x :: B) (x :: C)

namespace Split

variable {S : Type u} {A B C : List S}

def fromLeft : {A B C : List S} → Split A B C → {x : S} →
    Elem x A → Elem x C
  | _, _, _, .nil, _, i => i.ofNil
  | _, _, _ :: cs, .left w, _, i =>
    i.consCases (motive := fun y _ => Elem y (_ :: cs)) .here
      (fun _ j => .there (w.fromLeft j))
  | _, _, _, .right w, _, i => .there (w.fromLeft i)

def fromRight : {A B C : List S} → Split A B C → {x : S} →
    Elem x B → Elem x C
  | _, _, _, .nil, _, i => i.ofNil
  | _, _, _, .left w, _, i => .there (w.fromRight i)
  | _, _, _ :: cs, .right w, _, i =>
    i.consCases (motive := fun y _ => Elem y (_ :: cs)) .here
      (fun _ j => .there (w.fromRight j))

def allRight : (B : List S) → Split [] B B
  | [] => .nil
  | _ :: xs => .right (allRight xs)

def flip : {A B C : List S} → Split A B C → Split B A C
  | _, _, _, .nil => .nil
  | _, _, _, .left w => .right w.flip
  | _, _, _, .right w => .left w.flip

/-- A split partitions a runtime environment by occurrence. -/
def partition {F : S → Type v} :
    {X Y Z : List S} → Split X Y Z → All F Z → All F X × All F Y
  | _, _, _, .nil, _ => ⟨⟨⟩, ⟨⟩⟩
  | _, _, _, .left w, ρ =>
    let r := partition w ρ.2
    ⟨⟨ρ.1, r.1⟩, r.2⟩
  | _, _, _, .right w, ρ =>
    let r := partition w ρ.2
    ⟨r.1, ⟨ρ.1, r.2⟩⟩

private def emptyLeftInv : {A B : List S} → Split [] A B → A ≡ B
  | _, _, .nil => .refl
  | x :: _, _, .right w => Identity.cong (x :: ·) (emptyLeftInv w)

/-- Each outer occurrence belongs to exactly one of the three subcontexts.
Rebracket the choices in one traversal, preserving the order inside each. -/
private def regroup : {AB C Z : List S} → Split AB C Z → {A B : List S} → Split A B AB →
    (BC : List S) × Split A BC Z × Split B C BC
  | _, _, _, .nil, _, _, .nil => ⟨[], .nil, .nil⟩
  | _, _, _, .left t, _, _, .left w =>
    let r := regroup t w
    ⟨r.1, .left r.2.1, r.2.2⟩
  | _, _, _, .left t, _, _, .right w =>
    let r := regroup t w
    ⟨_ :: r.1, .right r.2.1, .left r.2.2⟩
  | _, _, _, .right t, _, _, w =>
    let r := regroup t w
    ⟨_ :: r.1, .right r.2.1, .right r.2.2⟩

/-- Disjoint ordered contexts. A repeated type still has distinct occurrences. -/
@[reducible] def disjoint {S : Type u} : PRSA (List S) where
  Eqv a b := a ≡ b
  eqvRefl _ := .refl
  eqvSymm h := h.symm
  eqvTrans h k := h.trans k
  Sep := Split
  unit := []
  idLeft := allRight
  idLeftInv := emptyLeftInv
  comm := flip
  assocMid w t := (regroup (t ()) (w ())).1
  assocOuter w t := (regroup (t ()) (w ())).2.1
  assocInner w t := (regroup (t ()) (w ())).2.2
  assoc w t := regroup t w
  resp a b c w := by cases a; cases b; cases c; exact w

private def first : {AB C Z : List S} → (t : Split AB C Z) → {A B : List S} →
    (w : Split A B AB) → {x : S} → (i : Elem x A) →
    (regroup t w).2.1.fromLeft i ≡ t.fromLeft (w.fromLeft i)
  | _, _, _, .nil, _, _, .nil, _, i => i.ofNil
  | _, _, _, .left _, _, _, .left _, _, .here => .refl
  | _, _, _, .left t, _, _, .left w, _, .there i => Identity.cong Elem.there (first t w i)
  | _, _, _, .left t, _, _, .right w, _, i => Identity.cong Elem.there (first t w i)
  | _, _, _, .right t, _, _, w, _, i => Identity.cong Elem.there (first t w i)

private def middle : {AB C Z : List S} → (t : Split AB C Z) → {A B : List S} →
    (w : Split A B AB) → {x : S} → (i : Elem x B) →
    (regroup t w).2.1.fromRight ((regroup t w).2.2.fromLeft i) ≡ t.fromLeft (w.fromRight i)
  | _, _, _, .nil, _, _, .nil, _, i => i.ofNil
  | _, _, _, .left t, _, _, .left w, _, i => Identity.cong Elem.there (middle t w i)
  | _, _, _, .left _, _, _, .right _, _, .here => .refl
  | _, _, _, .left t, _, _, .right w, _, .there i => Identity.cong Elem.there (middle t w i)
  | _, _, _, .right t, _, _, w, _, i => Identity.cong Elem.there (middle t w i)

private def last : {AB C Z : List S} → (t : Split AB C Z) → {A B : List S} →
    (w : Split A B AB) → {x : S} → (i : Elem x C) →
    (regroup t w).2.1.fromRight ((regroup t w).2.2.fromRight i) ≡ t.fromRight i
  | _, _, _, .nil, _, _, .nil, _, i => i.ofNil
  | _, _, _, .left t, _, _, .left w, _, i => Identity.cong Elem.there (last t w i)
  | _, _, _, .left t, _, _, .right w, _, i => Identity.cong Elem.there (last t w i)
  | _, _, _, .right _, _, _, _, _, .here => .refl
  | _, _, _, .right t, _, _, w, _, .there i => Identity.cong Elem.there (last t w i)

/-- The three occurrence injections computed by the algebra agree with the original
ones, including when all the occurrences have the same type. -/
def assocPreserves {AB Z : List S} (w : Split A B AB) (t : Split AB C Z) (x : S) :
    let r := disjoint.assoc w t
    ((i : Elem x A) → r.2.1.fromLeft i ≡ t.fromLeft (w.fromLeft i)) ×
    ((i : Elem x B) → r.2.1.fromRight (r.2.2.fromLeft i) ≡ t.fromLeft (w.fromRight i)) ×
    ((i : Elem x C) → r.2.1.fromRight (r.2.2.fromRight i) ≡ t.fromRight i) :=
  ⟨first t w, middle t w, last t w⟩

end Split

end Sonatina.Binding
