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

theorem emptyLeftInv : {A B : List S} → Split [] A B → A = B
  | _, _, .nil => rfl
  | x :: _, _, .right w => congrArg (x :: ·) (emptyLeftInv w)

theorem emptyRightInv (w : Split A [] B) : A = B := w.flip.emptyLeftInv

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
  Eqv a b := ULift.{u} (PLift (a = b))
  eqvRefl _ := ⟨⟨rfl⟩⟩
  eqvSymm h := ⟨⟨h.down.down.symm⟩⟩
  eqvTrans h k := ⟨⟨h.down.down.trans k.down.down⟩⟩
  Sep := Split
  unit := []
  idLeft := allRight
  idLeftInv w := ⟨⟨emptyLeftInv w⟩⟩
  comm := flip
  assocMid w t := (regroup (t ()) (w ())).1
  assocOuter w t := (regroup (t ()) (w ())).2.1
  assocInner w t := (regroup (t ()) (w ())).2.2
  assoc w t := regroup t w
  resp a b c w := a.down.down ▸ b.down.down ▸ c.down.down ▸ w

private theorem first : {AB C Z : List S} → (t : Split AB C Z) → {A B : List S} →
    (w : Split A B AB) → {x : S} → (i : Elem x A) →
    (regroup t w).2.1.fromLeft i = t.fromLeft (w.fromLeft i)
  | _, _, _, .nil, _, _, .nil, _, i => i.ofNil
  | _, _, _, .left _, _, _, .left _, _, .here => rfl
  | _, _, _, .left t, _, _, .left w, _, .there i => congrArg Elem.there (first t w i)
  | _, _, _, .left t, _, _, .right w, _, i => congrArg Elem.there (first t w i)
  | _, _, _, .right t, _, _, w, _, i => congrArg Elem.there (first t w i)

private theorem middle : {AB C Z : List S} → (t : Split AB C Z) → {A B : List S} →
    (w : Split A B AB) → {x : S} → (i : Elem x B) →
    (regroup t w).2.1.fromRight ((regroup t w).2.2.fromLeft i) = t.fromLeft (w.fromRight i)
  | _, _, _, .nil, _, _, .nil, _, i => i.ofNil
  | _, _, _, .left t, _, _, .left w, _, i => congrArg Elem.there (middle t w i)
  | _, _, _, .left _, _, _, .right _, _, .here => rfl
  | _, _, _, .left t, _, _, .right w, _, .there i => congrArg Elem.there (middle t w i)
  | _, _, _, .right t, _, _, w, _, i => congrArg Elem.there (middle t w i)

private theorem last : {AB C Z : List S} → (t : Split AB C Z) → {A B : List S} →
    (w : Split A B AB) → {x : S} → (i : Elem x C) →
    (regroup t w).2.1.fromRight ((regroup t w).2.2.fromRight i) = t.fromRight i
  | _, _, _, .nil, _, _, .nil, _, i => i.ofNil
  | _, _, _, .left t, _, _, .left w, _, i => congrArg Elem.there (last t w i)
  | _, _, _, .left t, _, _, .right w, _, i => congrArg Elem.there (last t w i)
  | _, _, _, .right _, _, _, _, _, .here => rfl
  | _, _, _, .right t, _, _, w, _, .there i => congrArg Elem.there (last t w i)

/-- The three occurrence injections computed by the algebra agree with the original
ones, including when all the occurrences have the same type. -/
theorem assocPreserves {AB Z : List S} (w : Split A B AB) (t : Split AB C Z) (x : S) :
    let r := disjoint.assoc w t
    (∀ i : Elem x A, r.2.1.fromLeft i = t.fromLeft (w.fromLeft i)) ∧
    (∀ i : Elem x B, r.2.1.fromRight (r.2.2.fromLeft i) = t.fromLeft (w.fromRight i)) ∧
    (∀ i : Elem x C, r.2.1.fromRight (r.2.2.fromRight i) = t.fromRight i) :=
  ⟨first t w, middle t w, last t w⟩

variable {F : S → Type v}

theorem partitionAllRight : {A : List S} → (ρ : All F A) →
    (allRight A).partition ρ = (⟨⟩, ρ)
  | [], _ => rfl
  | _ :: _, ρ => congrArg (fun r => (r.1, ρ.1, r.2)) (partitionAllRight ρ.2)

private theorem transportCons {x : S} (h : A = B) (v : F x) (ρ : All F A) :
    @Eq.rec (List S) (x :: A) (fun L _ => All F L) (v, ρ) (x :: B) (congrArg (x :: ·) h) =
      (v, Eq.rec (motive := fun L _ => All F L) ρ h) := by
  cases h
  rfl

theorem partitionFlip : {A B C : List S} → (w : Split A B C) → (ρ : All F C) →
    w.flip.partition ρ = ((w.partition ρ).2, (w.partition ρ).1)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left w, ρ => congrArg (fun r => (r.1, ρ.1, r.2)) (partitionFlip w ρ.2)
  | _, _, _, .right w, ρ => congrArg (fun r : _ × _ => ((ρ.1, r.1), r.2)) (partitionFlip w ρ.2)

/-- A cut with a closed producer leaves the entire environment to the consumer. -/
theorem partitionEmptyLeft : {A Z : List S} → (w : Split [] A Z) → (ρ : All F Z) →
    Eq.rec (motive := fun L _ => All F L) (w.partition ρ).2 (emptyLeftInv w) = ρ
  | _, _, .nil, _ => rfl
  | _, _, .right w, ρ =>
    (transportCons (emptyLeftInv w) ρ.1 (w.partition ρ.2).2).trans
      (congrArg (ρ.1, ·) (partitionEmptyLeft w ρ.2))

/-- Eliminating an empty right support leaves the entire environment on the left. -/
theorem partitionEmptyRight (w : Split A [] B) (ρ : All F B) :
    Eq.rec (motive := fun L _ => All F L) (w.partition ρ).1 (emptyRightInv w) = ρ :=
  (congrArg (fun r : _ × _ => Eq.rec (motive := fun L _ => All F L) r.2 (emptyRightInv w))
    (partitionFlip w ρ).symm).trans (partitionEmptyLeft w.flip ρ)

/-- Reassociating the witnesses preserves the environment at each of the three children. -/
theorem partitionAssoc : {A B C AB Z : List S} → (w : Split A B AB) → (t : Split AB C Z) →
    (ρ : All F Z) →
    let r := disjoint.assoc w t
    let a := t.partition ρ
    let b := partition r.2.1 ρ
    ((w.partition a.1).1, (w.partition a.1).2, a.2) =
      (b.1, (partition r.2.2 b.2).1, (partition r.2.2 b.2).2)
  | _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, .left w, .left t, ρ =>
    congrArg (fun r : _ × _ => ((ρ.1, r.1), r.2)) (partitionAssoc w t ρ.2)
  | _, _, _, _, _, .right w, .left t, ρ =>
    congrArg (fun r => (r.1, (ρ.1, r.2.1), r.2.2)) (partitionAssoc w t ρ.2)
  | _, _, _, _, _, w, .right t, ρ =>
    congrArg (fun r => (r.1, r.2.1, ρ.1, r.2.2)) (partitionAssoc w t ρ.2)

/-- The reverse regrouping is used when distributing a substitution over a binary node. -/
theorem partitionAssocLeft : {A B C BC Z : List S} → (w : Split A BC Z) → (t : Split B C BC) →
    (ρ : All F Z) →
    let p := disjoint.assocLeftOuter (fun _ => w) (fun _ => t)
    let q := disjoint.assocLeftInner (fun _ => w) (fun _ => t)
    let a := w.partition ρ
    let b := partition q ρ
    (a.1, (t.partition a.2).1, (t.partition a.2).2) =
      ((partition p b.1).1, (partition p b.1).2, b.2)
  | _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, .left w, t, ρ =>
    congrArg (fun r : _ × _ => ((ρ.1, r.1), r.2)) (partitionAssocLeft w t ρ.2)
  | _, _, _, _, _, .right w, .left t, ρ =>
    congrArg (fun r => (r.1, (ρ.1, r.2.1), r.2.2)) (partitionAssocLeft w t ρ.2)
  | _, _, _, _, _, .right w, .right t, ρ =>
    congrArg (fun r => (r.1, r.2.1, ρ.1, r.2.2)) (partitionAssocLeft w t ρ.2)

/-- Exchange two independent inputs of a three-way partition. The residual
context keeps the original interleaving of the first and third inputs. -/
def swapOuter : {A B C BC Z : List S} → Split A BC Z → Split B C BC →
    (AC : List S) × Split B AC Z × Split A C AC
  | _, _, _, _, _, .nil, .nil => ⟨[], .nil, .nil⟩
  | _, _, _, _, _, .left w, t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .right r.2.1, .left r.2.2⟩
  | _, _, _, _, _, .right w, .left t =>
    let r := swapOuter w t
    ⟨r.1, .left r.2.1, r.2.2⟩
  | _, _, _, _, _, .right w, .right t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .right r.2.1, .right r.2.2⟩

/-- Exchanging the splits delivers each operand and the continuation
exactly their original occurrence environments. -/
theorem partitionSwapOuter : {A B C BC Z : List S} → (w : Split A BC Z) →
    (t : Split B C BC) → (ρ : All F Z) →
    let r := swapOuter w t
    let a := w.partition ρ
    let b := r.2.1.partition ρ
    (a.1, (t.partition a.2).1, (t.partition a.2).2) =
      ((r.2.2.partition b.2).1, b.1, (r.2.2.partition b.2).2)
  | _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, .left w, t, ρ =>
    congrArg (fun r : _ × _ => ((ρ.1, r.1), r.2)) (partitionSwapOuter w t ρ.2)
  | _, _, _, _, _, .right w, .left t, ρ =>
    congrArg (fun r => (r.1, (ρ.1, r.2.1), r.2.2)) (partitionSwapOuter w t ρ.2)
  | _, _, _, _, _, .right w, .right t, ρ =>
    congrArg (fun r => (r.1, r.2.1, ρ.1, r.2.2)) (partitionSwapOuter w t ρ.2)

end Split

end Sonatina.Binding
