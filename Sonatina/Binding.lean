import Prelude

/-!
# Proof-relevant separation of ordered contexts

A `Split` assigns each occurrence to one child. A `Cover` also allows a
shared occurrence. A `Thin` embeds a support into a larger context.
Each witness preserves order and distinguishes equal-typed positions.
For the splitting of environments see A. J. Rouvoet, *Correct by Construction
Language Implementations* (TU Delft, 2021), §§4.2–4.5.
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

private theorem transportCons {S : Type u} {A B : List S} {F : S → Type v}
    {x : S} (h : A = B) (v : F x) (ρ : All F A) :
    @Eq.rec (List S) (x :: A) (fun L _ => All F L) (v, ρ) (x :: B) (congrArg (x :: ·) h) =
      (v, Eq.rec (motive := fun L _ => All F L) ρ h) := by
  cases h
  rfl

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

/-- Ordered separation with overlap. A shared occurrence occupies one position
in the parent and one in each child. -/
inductive Cover {L : Type u} : List L → List L → List L → Type u where
  | nil : Cover [] [] []
  | left {x A B C} : Cover A B C → Cover (x :: A) B (x :: C)
  | right {x A B C} : Cover A B C → Cover A (x :: B) (x :: C)
  | both {x A B C} : Cover A B C → Cover (x :: A) (x :: B) (x :: C)

variable {L : Type u} {F : L → Type v}

def Cover.split : {X Y Z : List L} → Cover X Y Z → All F Z → All F X × All F Y
  | _, _, _, .nil, _ => ⟨⟨⟩, ⟨⟩⟩
  | _, _, _, .left s, z =>
    let p := s.split z.2
    ((z.1, p.1), p.2)
  | _, _, _, .right s, z =>
    let p := s.split z.2
    (p.1, z.1, p.2)
  | _, _, _, .both s, z =>
    let p := s.split z.2
    ((z.1, p.1), z.1, p.2)

def Cover.allRight : (Y : List L) → Cover [] Y Y
  | [] => .nil
  | _ :: ys => .right (allRight ys)

def Cover.flip : {X Y Z : List L} → Cover X Y Z → Cover Y X Z
  | _, _, _, .nil => .nil
  | _, _, _, .left s => .right s.flip
  | _, _, _, .right s => .left s.flip
  | _, _, _, .both s => .both s.flip

/-- A pointwise invariant on an environment, indexed by occurrence type. -/
def AllHolds (P : ∀ x, F x → Prop) : {X : List L} → All F X → Prop
  | [], _ => True
  | x :: _, ρ => P x ρ.1 ∧ AllHolds P ρ.2

theorem AllHolds.imp (P Q : ∀ x, F x → Prop) (f : ∀ x a, P x a → Q x a) :
    {X : List L} → {ρ : All F X} → AllHolds P ρ → AllHolds Q ρ
  | [], _, _ => True.intro
  | _ :: _, ρ, h => ⟨f _ ρ.1 h.1, AllHolds.imp P Q f (ρ := ρ.2) h.2⟩

theorem Cover.split_ok (P : ∀ x, F x → Prop) :
    {X Y Z : List L} → (w : Cover X Y Z) → (z : All F Z) →
    AllHolds P z → AllHolds P (w.split z).1 ∧ AllHolds P (w.split z).2
  | _, _, _, .nil, _, _ => ⟨True.intro, True.intro⟩
  | _, _, _, .left w, z, hz =>
    let h := split_ok P w z.2 hz.2
    ⟨⟨hz.1, h.1⟩, h.2⟩
  | _, _, _, .right w, z, hz =>
    let h := split_ok P w z.2 hz.2
    ⟨h.1, hz.1, h.2⟩
  | _, _, _, .both w, z, hz =>
    let h := split_ok P w z.2 hz.2
    ⟨⟨hz.1, h.1⟩, hz.1, h.2⟩

theorem Cover.splitFlip : {X Y Z : List L} → (w : Cover X Y Z) →
    (z : All F Z) → w.flip.split z = ((w.split z).2, (w.split z).1)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left w, z =>
    congrArg (fun p : _ × _ => (p.1, z.1, p.2)) (splitFlip w z.2)
  | _, _, _, .right w, z =>
    congrArg (fun p : _ × _ => ((z.1, p.1), p.2)) (splitFlip w z.2)
  | _, _, _, .both w, z =>
    congrArg (fun p : _ × _ => ((z.1, p.1), z.1, p.2)) (splitFlip w z.2)

theorem Cover.emptyLeftInv : {X Y : List L} → Cover [] X Y → X = Y
  | _, _, .nil => rfl
  | x :: _, _, .right w => congrArg (x :: ·) w.emptyLeftInv

namespace Cover

/-- Rebracket a cover in one traversal. An occurrence may be present in
any nonempty selection of the three final children. -/
private def regroup : {AB C Z : List L} → Cover AB C Z → {A B : List L} → Cover A B AB →
    (BC : List L) × Cover A BC Z × Cover B C BC
  | _, _, _, .nil, _, _, .nil => ⟨[], .nil, .nil⟩
  | _, _, _, .left t, _, _, .left s =>
    let r := regroup t s
    ⟨_, .left r.2.1, r.2.2⟩
  | _, _, _, .left t, _, _, .right s =>
    let r := regroup t s
    ⟨_, .right r.2.1, .left r.2.2⟩
  | _, _, _, .left t, _, _, .both s =>
    let r := regroup t s
    ⟨_, .both r.2.1, .left r.2.2⟩
  | _, _, _, .right t, _, _, s =>
    let r := regroup t s
    ⟨_, .right r.2.1, .right r.2.2⟩
  | _, _, _, .both t, _, _, .left s =>
    let r := regroup t s
    ⟨_, .both r.2.1, .right r.2.2⟩
  | _, _, _, .both t, _, _, .right s =>
    let r := regroup t s
    ⟨_, .right r.2.1, .both r.2.2⟩
  | _, _, _, .both t, _, _, .both s =>
    let r := regroup t s
    ⟨_, .both r.2.1, .both r.2.2⟩

def assoc {A B AB C Z : List L} (s : Cover A B AB) (t : Cover AB C Z) :
    (BC : List L) × Cover A BC Z × Cover B C BC := regroup t s

theorem splitAssoc : {A B AB C Z : List L} → (s : Cover A B AB) → (t : Cover AB C Z) →
    (ρ : All F Z) →
    let r := assoc s t
    let a := t.split ρ
    let b := r.2.1.split ρ
    ((s.split a.1).1, (s.split a.1).2, a.2) =
      (b.1, (r.2.2.split b.2).1, (r.2.2.split b.2).2)
  | _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, .left s, .left t, ρ =>
    congrArg (fun k : _ × _ × _ => ((ρ.1, k.1), k.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, .right s, .left t, ρ =>
    congrArg (fun k : _ × _ × _ => (k.1, (ρ.1, k.2.1), k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, .both s, .left t, ρ =>
    congrArg (fun k : _ × _ × _ => ((ρ.1, k.1), (ρ.1, k.2.1), k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, s, .right t, ρ =>
    congrArg (fun k : _ × _ × _ => (k.1, k.2.1, ρ.1, k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, .left s, .both t, ρ =>
    congrArg (fun k : _ × _ × _ => ((ρ.1, k.1), k.2.1, ρ.1, k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, .right s, .both t, ρ =>
    congrArg (fun k : _ × _ × _ => (k.1, (ρ.1, k.2.1), ρ.1, k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, .both s, .both t, ρ =>
    congrArg (fun k : _ × _ × _ => ((ρ.1, k.1), (ρ.1, k.2.1), ρ.1, k.2.2)) (splitAssoc s t ρ.2)

/-- Ordered value contexts. A child can share an occurrence with its sibling.
Two occurrences of the same type still have distinct positions. -/
@[reducible] def overlapping {S : Type u} : PRSA (List S) where
  Eqv a b := ULift.{u} (PLift (a = b))
  eqvRefl _ := ⟨⟨rfl⟩⟩
  eqvSymm h := ⟨⟨h.down.down.symm⟩⟩
  eqvTrans h k := ⟨⟨h.down.down.trans k.down.down⟩⟩
  Sep := Cover
  unit := []
  idLeft := allRight
  idLeftInv w := ⟨⟨emptyLeftInv w⟩⟩
  comm := flip
  assocMid w t := (assoc (w ()) (t ())).1
  assocOuter w t := (assoc (w ()) (t ())).2.1
  assocInner w t := (assoc (w ()) (t ())).2.2
  assoc w t := assoc w t
  resp a b c w := a.down.down ▸ b.down.down ▸ c.down.down ▸ w

variable {A B C : List L}

theorem emptyRightInv (w : Cover A [] B) : A = B := w.flip.emptyLeftInv

def diag : (A : List L) → Cover A A A
  | [] => .nil
  | _ :: xs => .both (diag xs)

theorem splitDiag : {A : List L} → (ρ : All F A) → (diag A).split ρ = (ρ, ρ)
  | [], _ => rfl
  | _ :: _, ρ => congrArg (fun r : _ × _ => ((ρ.1, r.1), ρ.1, r.2)) (splitDiag ρ.2)

theorem splitAllRight : {A : List L} → (ρ : All F A) →
    (allRight A).split ρ = (⟨⟩, ρ)
  | [], _ => rfl
  | _ :: _, ρ => congrArg (fun r => (r.1, ρ.1, r.2)) (splitAllRight ρ.2)

/-- A cut with a closed producer leaves the entire environment to the consumer. -/
theorem splitEmptyLeft : {A Z : List L} → (w : Cover [] A Z) → (ρ : All F Z) →
    Eq.rec (motive := fun L _ => All F L) (w.split ρ).2 (emptyLeftInv w) = ρ
  | _, _, .nil, _ => rfl
  | _, _, .right w, ρ =>
    (transportCons (emptyLeftInv w) ρ.1 (w.split ρ.2).2).trans
      (congrArg (ρ.1, ·) (splitEmptyLeft w ρ.2))

/-- Eliminating an empty right support leaves the entire environment on the left. -/
theorem splitEmptyRight (w : Cover A [] B) (ρ : All F B) :
    Eq.rec (motive := fun L _ => All F L) (w.split ρ).1 (emptyRightInv w) = ρ :=
  (congrArg (fun r : _ × _ => Eq.rec (motive := fun L _ => All F L) r.2 (emptyRightInv w))
    (splitFlip w ρ).symm).trans (splitEmptyLeft w.flip ρ)

/-- The reverse regrouping is used when distributing a substitution over a binary node. -/
theorem splitAssocLeft : {A B C BC Z : List L} → (w : Cover A BC Z) → (t : Cover B C BC) →
    (ρ : All F Z) →
    let p := overlapping.assocLeftOuter (fun _ => w) (fun _ => t)
    let q := overlapping.assocLeftInner (fun _ => w) (fun _ => t)
    let a := w.split ρ
    let b := split q ρ
    (a.1, (t.split a.2).1, (t.split a.2).2) =
      ((split p b.1).1, (split p b.1).2, b.2) := by
  intro A B C BC Z w t ρ
  let r := assoc t.flip w.flip
  have h := splitAssoc t.flip w.flip ρ
  dsimp only at h ⊢
  change _ = (((r.2.2.flip).split (r.2.1.flip.split ρ).1).1,
    ((r.2.2.flip).split (r.2.1.flip.split ρ).1).2, (r.2.1.flip.split ρ).2)
  rw [splitFlip, splitFlip]
  rw [splitFlip, splitFlip] at h
  exact congrArg (fun x : _ × _ × _ => (x.2.2, x.2.1, x.1)) h

/-- Exchange two possibly overlapping supports. The residual
context keeps the original interleaving of the first and third inputs. -/
def swapOuter : {A B C BC Z : List L} → Cover A BC Z → Cover B C BC →
    (AC : List L) × Cover B AC Z × Cover A C AC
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
  | _, _, _, _, _, .right w, .both t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .both r.2.1, .right r.2.2⟩
  | _, _, _, _, _, .both w, .left t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .both r.2.1, .left r.2.2⟩
  | _, _, _, _, _, .both w, .right t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .right r.2.1, .both r.2.2⟩
  | _, _, _, _, _, .both w, .both t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .both r.2.1, .both r.2.2⟩

/-- Exchanging the covers delivers each operand and the continuation
exactly their original occurrence environments. -/
theorem splitSwapOuter : {A B C BC Z : List L} → (w : Cover A BC Z) →
    (t : Cover B C BC) → (ρ : All F Z) →
    let r := swapOuter w t
    let a := w.split ρ
    let b := r.2.1.split ρ
    (a.1, (t.split a.2).1, (t.split a.2).2) =
      ((r.2.2.split b.2).1, b.1, (r.2.2.split b.2).2)
  | _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, .left w, t, ρ =>
    congrArg (fun r : _ × _ => ((ρ.1, r.1), r.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, .right w, .left t, ρ =>
    congrArg (fun r => (r.1, (ρ.1, r.2.1), r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, .right w, .right t, ρ =>
    congrArg (fun r => (r.1, r.2.1, ρ.1, r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, .right w, .both t, ρ =>
    congrArg (fun r : _ × _ × _ => (r.1, (ρ.1, r.2.1), ρ.1, r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, .both w, .left t, ρ =>
    congrArg (fun r : _ × _ × _ => ((ρ.1, r.1), (ρ.1, r.2.1), r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, .both w, .right t, ρ =>
    congrArg (fun r : _ × _ × _ => ((ρ.1, r.1), r.2.1, ρ.1, r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, .both w, .both t, ρ =>
    congrArg (fun r : _ × _ × _ => ((ρ.1, r.1), (ρ.1, r.2.1), ρ.1, r.2.2)) (splitSwapOuter w t ρ.2)

end Cover

/-- An order-preserving embedding of a term's support into an ambient context.
Each ambient occurrence is either used once in the support or skipped. -/
inductive Thin {S : Type u} : List S → List S → Type u where
  | nil : Thin [] []
  | keep {x A B} : Thin A B → Thin (x :: A) (x :: B)
  | skip {x A B} : Thin A B → Thin A (x :: B)

variable {A B C : List L}

namespace Thin

def id : (A : List L) → Thin A A
  | [] => .nil
  | _ :: xs => .keep (id xs)

def comp : {A B C : List L} → Thin A B → Thin B C → Thin A C
  | _, _, _, i, .skip j => .skip (i.comp j)
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .keep i, .keep j => .keep (i.comp j)
  | _, _, _, .skip i, .keep j => .skip (i.comp j)

theorem idComp : {A B : List L} → (i : Thin A B) → (id A).comp i = i
  | _, _, .nil => rfl
  | _, _, .keep i => congrArg Thin.keep (idComp i)
  | _, _, .skip i => congrArg Thin.skip (idComp i)

theorem compId : {A B : List L} → (i : Thin A B) → i.comp (id B) = i
  | _, _, .nil => rfl
  | _, _, .keep i => congrArg Thin.keep (compId i)
  | _, _, .skip i => congrArg Thin.skip (compId i)

def select : {A B : List L} → Thin A B → All F B → All F A
  | _, _, .nil, _ => ⟨⟩
  | _, _, .keep i, ρ => (ρ.1, i.select ρ.2)
  | _, _, .skip i, ρ => i.select ρ.2

theorem selectId : {A : List L} → (ρ : All F A) → (id A).select ρ = ρ
  | [], _ => rfl
  | _ :: _, ρ => congrArg (ρ.1, ·) (selectId ρ.2)

theorem selectComp : {A B C : List L} → (i : Thin A B) → (j : Thin B C) → (ρ : All F C) →
    (i.comp j).select ρ = i.select (j.select ρ)
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, i, .skip j, ρ => selectComp i j ρ.2
  | _, _, _, .keep i, .keep j, ρ => congrArg (ρ.1, ·) (selectComp i j ρ.2)
  | _, _, _, .skip i, .keep j, ρ => selectComp i j ρ.2

/-- The image of an occurrence, distinguishing equal-typed neighbours. -/
def embed : {A B : List L} → Thin A B → {x : L} → Elem x A → Elem x B
  | _, _, .nil, _, i => i.ofNil
  | _, _ :: xs, .keep t, _, i =>
    i.consCases (motive := fun y _ => Elem y (_ :: xs)) .here
      (fun _ j => .there (t.embed j))
  | _, _, .skip t, _, i => .there (t.embed i)

/-- Retain the entire environment on the left and share a selection on the right. -/
def cover : {A B : List L} → Thin A B → Cover B A B
  | _, _, .nil => .nil
  | _, _, .keep i => .both i.cover
  | _, _, .skip i => .left i.cover

theorem splitCover : {A B : List L} → (i : Thin A B) → (ρ : All F B) →
    i.cover.split ρ = (ρ, i.select ρ)
  | _, _, .nil, _ => rfl
  | _, _, .keep i, ρ => congrArg (fun r : _ × _ => ((ρ.1, r.1), ρ.1, r.2)) (splitCover i ρ.2)
  | _, _, .skip i, ρ => congrArg (fun r : _ × _ => ((ρ.1, r.1), r.2)) (splitCover i ρ.2)

/-- The union of two supports inside one context. Both selections skip an
occurrence exactly when the resulting support also skips it. -/
def coprod : {A B C : List L} → Thin A C → Thin B C →
    (AB : List L) × Thin AB C × Cover A B AB
  | _, _, _, .nil, .nil => ⟨[], .nil, .nil⟩
  | _, _, _, .keep i, .keep j =>
    let r := coprod i j
    ⟨_, .keep r.2.1, .both r.2.2⟩
  | _, _, _, .keep i, .skip j =>
    let r := coprod i j
    ⟨_, .keep r.2.1, .left r.2.2⟩
  | _, _, _, .skip i, .keep j =>
    let r := coprod i j
    ⟨_, .keep r.2.1, .right r.2.2⟩
  | _, _, _, .skip i, .skip j =>
    let r := coprod i j
    ⟨_, .skip r.2.1, r.2.2⟩

theorem selectCoprod : {A B C : List L} → (i : Thin A C) → (j : Thin B C) → (ρ : All F C) →
    let u := i.coprod j
    u.2.2.split (u.2.1.select ρ) = (i.select ρ, j.select ρ)
  | _, _, _, .nil, .nil, _ => rfl
  | _, _, _, .keep i, .keep j, ρ =>
    congrArg (fun r : _ × _ => ((ρ.1, r.1), ρ.1, r.2)) (selectCoprod i j ρ.2)
  | _, _, _, .keep i, .skip j, ρ =>
    congrArg (fun r : _ × _ => ((ρ.1, r.1), r.2)) (selectCoprod i j ρ.2)
  | _, _, _, .skip i, .keep j, ρ =>
    congrArg (fun r : _ × _ => (r.1, ρ.1, r.2)) (selectCoprod i j ρ.2)
  | _, _, _, .skip i, .skip j, ρ => selectCoprod i j ρ.2

end Thin

namespace Cover

def thinLeft : {A B C : List L} → Cover A B C → Thin A C
  | _, _, _, .nil => .nil
  | _, _, _, .left w => .keep w.thinLeft
  | _, _, _, .right w => .skip w.thinLeft
  | _, _, _, .both w => .keep w.thinLeft

def thinRight : {A B C : List L} → Cover A B C → Thin B C
  | _, _, _, .nil => .nil
  | _, _, _, .left w => .skip w.thinRight
  | _, _, _, .right w => .keep w.thinRight
  | _, _, _, .both w => .keep w.thinRight

def fromLeft (w : Cover A B C) {x : L} (i : Elem x A) : Elem x C := w.thinLeft.embed i

def fromRight (w : Cover A B C) {x : L} (i : Elem x B) : Elem x C := w.thinRight.embed i

theorem selectLeft : {A B C : List L} → (w : Cover A B C) → (ρ : All F C) →
    w.thinLeft.select ρ = (w.split ρ).1
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left w, ρ => congrArg (ρ.1, ·) (selectLeft w ρ.2)
  | _, _, _, .right w, ρ => selectLeft w ρ.2
  | _, _, _, .both w, ρ => congrArg (ρ.1, ·) (selectLeft w ρ.2)

theorem selectRight : {A B C : List L} → (w : Cover A B C) → (ρ : All F C) →
    w.thinRight.select ρ = (w.split ρ).2
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left w, ρ => selectRight w ρ.2
  | _, _, _, .right w, ρ => congrArg (ρ.1, ·) (selectRight w ρ.2)
  | _, _, _, .both w, ρ => congrArg (ρ.1, ·) (selectRight w ρ.2)

/-- The union of a cover's selections recovers the whole support and the
same routing witness, including which occurrences are shared. -/
theorem coprod (w : Cover A B C) :
    w.thinLeft.coprod w.thinRight = ⟨C, Thin.id C, w⟩ := by
  induction w with
  | nil => rfl
  | left w ih | right w ih | both w ih =>
    dsimp only [thinLeft, thinRight]
    rw [Thin.coprod, ih]
    rfl

variable {A' B' : List L}

/-- Tightening a child recomputes the parent's support. A shared occurrence
remains live even when the tightened child no longer references it. -/
def thinL (w : Cover A B C) (i : Thin A' A) : (U : List L) × Thin U C × Cover A' B U :=
  (i.comp w.thinLeft).coprod w.thinRight

def thinR (w : Cover A B C) (i : Thin B' B) : (U : List L) × Thin U C × Cover A B' U :=
  w.thinLeft.coprod (i.comp w.thinRight)

theorem selectThinL (w : Cover A B C) (i : Thin A' A) (ρ : All F C) :
    let u := w.thinL i
    u.2.2.split (u.2.1.select ρ) = (i.select (w.split ρ).1, (w.split ρ).2) := by
  refine (Thin.selectCoprod _ _ ρ).trans ?_
  rw [Thin.selectComp, selectLeft, selectRight]

theorem selectThinR (w : Cover A B C) (i : Thin B' B) (ρ : All F C) :
    let u := w.thinR i
    u.2.2.split (u.2.1.select ρ) = ((w.split ρ).1, i.select (w.split ρ).2) := by
  refine (Thin.selectCoprod _ _ ρ).trans ?_
  rw [Thin.selectComp, selectLeft, selectRight]

end Cover

/-- A term over exactly the occurrences it uses, placed in a larger context. -/
structure Thinned {S : Type u} (P : List S → Type v) (Ω : List S) where
  supp : List S
  thin : Thin supp Ω
  term : P supp

def Thinned.full {P : List L → Type v} (x : P A) : Thinned P A :=
  ⟨A, .id A, x⟩

end Sonatina.Binding

namespace Sonatina.Binding.Cover
open Prelude

variable {S : Type u} {F : S → Type v}

/-- Share the support X with both children of a covered pair. This is the
common operation for a shared substitution and a distributed join handler. -/
def distribute : {X A B T Z : List S} → Cover X T Z → Cover A B T →
    (P : List S) × (Q : List S) × Cover X A P × Cover X B Q × Cover P Q Z
  | _, _, _, _, _, .nil, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | _, _, _, _, _, .left z, w =>
    let t := distribute z w
    ⟨_, _, .left t.2.2.1, .left t.2.2.2.1, .both t.2.2.2.2⟩
  | _, _, _, _, _, .right z, .left w =>
    let t := distribute z w
    ⟨_, _, .right t.2.2.1, t.2.2.2.1, .left t.2.2.2.2⟩
  | _, _, _, _, _, .right z, .right w =>
    let t := distribute z w
    ⟨_, _, t.2.2.1, .right t.2.2.2.1, .right t.2.2.2.2⟩
  | _, _, _, _, _, .right z, .both w =>
    let t := distribute z w
    ⟨_, _, .right t.2.2.1, .right t.2.2.2.1, .both t.2.2.2.2⟩
  | _, _, _, _, _, .both z, .left w =>
    let t := distribute z w
    ⟨_, _, .both t.2.2.1, .left t.2.2.2.1, .both t.2.2.2.2⟩
  | _, _, _, _, _, .both z, .right w =>
    let t := distribute z w
    ⟨_, _, .left t.2.2.1, .both t.2.2.2.1, .both t.2.2.2.2⟩
  | _, _, _, _, _, .both z, .both w =>
    let t := distribute z w
    ⟨_, _, .both t.2.2.1, .both t.2.2.2.1, .both t.2.2.2.2⟩

theorem splitDistribute : {X A B T Z : List S} → (z : Cover X T Z) → (w : Cover A B T) →
    (ρ : All F Z) →
    let u := distribute z w
    let a := z.split ρ
    let b := w.split a.2
    let c := u.2.2.2.2.split ρ
    ((a.1, b.1), (a.1, b.2)) = (u.2.2.1.split c.1, u.2.2.2.1.split c.2)
  | _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, .left z, w, ρ =>
    congrArg (fun t : (_ × _) × (_ × _) =>
      (((ρ.1, t.1.1), t.1.2), ((ρ.1, t.2.1), t.2.2))) (splitDistribute z w ρ.2)
  | _, _, _, _, _, .right z, .left w, ρ =>
    congrArg (fun t : (_ × _) × (_ × _) =>
      ((t.1.1, (ρ.1, t.1.2)), (t.2.1, t.2.2))) (splitDistribute z w ρ.2)
  | _, _, _, _, _, .right z, .right w, ρ =>
    congrArg (fun t : (_ × _) × (_ × _) =>
      ((t.1.1, t.1.2), (t.2.1, (ρ.1, t.2.2)))) (splitDistribute z w ρ.2)
  | _, _, _, _, _, .right z, .both w, ρ =>
    congrArg (fun t : (_ × _) × (_ × _) =>
      ((t.1.1, (ρ.1, t.1.2)), (t.2.1, (ρ.1, t.2.2)))) (splitDistribute z w ρ.2)
  | _, _, _, _, _, .both z, .left w, ρ =>
    congrArg (fun t : (_ × _) × (_ × _) =>
      (((ρ.1, t.1.1), (ρ.1, t.1.2)), ((ρ.1, t.2.1), t.2.2))) (splitDistribute z w ρ.2)
  | _, _, _, _, _, .both z, .right w, ρ =>
    congrArg (fun t : (_ × _) × (_ × _) =>
      (((ρ.1, t.1.1), t.1.2), ((ρ.1, t.2.1), (ρ.1, t.2.2)))) (splitDistribute z w ρ.2)
  | _, _, _, _, _, .both z, .both w, ρ =>
    congrArg (fun t : (_ × _) × (_ × _) =>
      (((ρ.1, t.1.1), (ρ.1, t.1.2)), ((ρ.1, t.2.1), (ρ.1, t.2.2)))) (splitDistribute z w ρ.2)

end Sonatina.Binding.Cover
