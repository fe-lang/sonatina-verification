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
universe u v

namespace Sonatina.Binding

open Prelude

private theorem transportCons {S : Type u} {A B : List S} {F : S → Type v}
    {x : S} (h : A = B) (v : F x) (ρ : All F A) :
    @Eq.rec (List S) (x :: A) (fun L _ => All F L) (v, ρ) (x :: B) (congrArg (x :: ·) h) =
      (v, Eq.rec (motive := fun L _ => All F L) ρ h) := by
  cases h
  rfl

variable {L : Type u} {F : L → Type v}

/-- McBride, *Everybody's Got To Be Somewhere* (MSFP 2018), §6.
The overlap index controls whether a position can be routed to both children. -/
inductive Sep {L : Type u} : Bool → List L → List L → List L → Type u where
  | nil {ov} : Sep ov [] [] []
  | left {ov x A B C} : Sep ov A B C → Sep ov (x :: A) B (x :: C)
  | right {ov x A B C} : Sep ov A B C → Sep ov A (x :: B) (x :: C)
  | both {x A B C} : Sep true A B C → Sep true (x :: A) (x :: B) (x :: C)

abbrev Split : List L → List L → List L → Type u := Sep false
abbrev Cover : List L → List L → List L → Type u := Sep true

/-- A pointwise invariant on an environment, indexed by occurrence type. -/
def AllHolds (P : ∀ x, F x → Prop) : {X : List L} → All F X → Prop
  | [], _ => True
  | x :: _, ρ => P x ρ.1 ∧ AllHolds P ρ.2

theorem AllHolds.imp (P Q : ∀ x, F x → Prop) (f : ∀ x a, P x a → Q x a) :
    {X : List L} → {ρ : All F X} → AllHolds P ρ → AllHolds Q ρ
  | [], _, _ => True.intro
  | _ :: _, ρ, h => ⟨f _ ρ.1 h.1, AllHolds.imp P Q f (ρ := ρ.2) h.2⟩

namespace Sep

variable {ov : Bool}

def split : {ov : Bool} → {X Y Z : List L} → Sep ov X Y Z → All F Z → All F X × All F Y
  | _, _, _, _, .nil, _ => ⟨⟨⟩, ⟨⟩⟩
  | _, _, _, _, .left s, z =>
    let p := s.split z.2
    ((z.1, p.1), p.2)
  | _, _, _, _, .right s, z =>
    let p := s.split z.2
    (p.1, z.1, p.2)
  | _, _, _, _, .both s, z =>
    let p := s.split z.2
    ((z.1, p.1), z.1, p.2)

def allRight : (Y : List L) → Sep ov [] Y Y
  | [] => .nil
  | _ :: ys => .right (allRight ys)

def flip : {ov : Bool} → {X Y Z : List L} → Sep ov X Y Z → Sep ov Y X Z
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .left s => .right s.flip
  | _, _, _, _, .right s => .left s.flip
  | _, _, _, _, .both s => .both s.flip

theorem split_ok (P : ∀ x, F x → Prop) :
    {ov : Bool} → {X Y Z : List L} → (w : Sep ov X Y Z) → (z : All F Z) →
    AllHolds P z → AllHolds P (w.split z).1 ∧ AllHolds P (w.split z).2
  | _, _, _, _, .nil, _, _ => ⟨True.intro, True.intro⟩
  | _, _, _, _, .left w, z, hz =>
    let h := split_ok P w z.2 hz.2
    ⟨⟨hz.1, h.1⟩, h.2⟩
  | _, _, _, _, .right w, z, hz =>
    let h := split_ok P w z.2 hz.2
    ⟨h.1, hz.1, h.2⟩
  | _, _, _, _, .both w, z, hz =>
    let h := split_ok P w z.2 hz.2
    ⟨⟨hz.1, h.1⟩, hz.1, h.2⟩

theorem splitFlip : {ov : Bool} → {X Y Z : List L} → (w : Sep ov X Y Z) →
    (z : All F Z) → w.flip.split z = ((w.split z).2, (w.split z).1)
  | _, _, _, _, .nil, _ => rfl
  | _, _, _, _, .left w, z =>
    congrArg (fun p : _ × _ => (p.1, z.1, p.2)) (splitFlip w z.2)
  | _, _, _, _, .right w, z =>
    congrArg (fun p : _ × _ => ((z.1, p.1), p.2)) (splitFlip w z.2)
  | _, _, _, _, .both w, z =>
    congrArg (fun p : _ × _ => ((z.1, p.1), z.1, p.2)) (splitFlip w z.2)

theorem emptyLeftInv : {ov : Bool} → {X Y : List L} → Sep ov [] X Y → X = Y
  | _, _, _, .nil => rfl
  | _, x :: _, _, .right w => congrArg (x :: ·) w.emptyLeftInv

/-- Rebracket a cover in one traversal. An occurrence may be present in
any nonempty selection of the three final children. -/
private def regroup : {ov : Bool} → {AB C Z : List L} → Sep ov AB C Z → {A B : List L} → Sep ov A B AB →
    (BC : List L) × Sep ov A BC Z × Sep ov B C BC
  | _, _, _, _, .nil, _, _, .nil => ⟨[], .nil, .nil⟩
  | _, _, _, _, .left t, _, _, .left s =>
    let r := regroup t s
    ⟨_, .left r.2.1, r.2.2⟩
  | _, _, _, _, .left t, _, _, .right s =>
    let r := regroup t s
    ⟨_, .right r.2.1, .left r.2.2⟩
  | _, _, _, _, .left t, _, _, .both s =>
    let r := regroup t s
    ⟨_, .both r.2.1, .left r.2.2⟩
  | _, _, _, _, .right t, _, _, s =>
    let r := regroup t s
    ⟨_, .right r.2.1, .right r.2.2⟩
  | _, _, _, _, .both t, _, _, .left s =>
    let r := regroup t s
    ⟨_, .both r.2.1, .right r.2.2⟩
  | _, _, _, _, .both t, _, _, .right s =>
    let r := regroup t s
    ⟨_, .right r.2.1, .both r.2.2⟩
  | _, _, _, _, .both t, _, _, .both s =>
    let r := regroup t s
    ⟨_, .both r.2.1, .both r.2.2⟩

def assoc {A B AB C Z : List L} (s : Sep ov A B AB) (t : Sep ov AB C Z) :
    (BC : List L) × Sep ov A BC Z × Sep ov B C BC := regroup t s

theorem splitAssoc : {ov : Bool} → {A B AB C Z : List L} → (s : Sep ov A B AB) → (t : Sep ov AB C Z) →
    (ρ : All F Z) →
    let r := assoc s t
    let a := t.split ρ
    let b := r.2.1.split ρ
    ((s.split a.1).1, (s.split a.1).2, a.2) =
      (b.1, (r.2.2.split b.2).1, (r.2.2.split b.2).2)
  | _, _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, _, .left s, .left t, ρ =>
    congrArg (fun k : _ × _ × _ => ((ρ.1, k.1), k.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, _, .right s, .left t, ρ =>
    congrArg (fun k : _ × _ × _ => (k.1, (ρ.1, k.2.1), k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, _, .both s, .left t, ρ =>
    congrArg (fun k : _ × _ × _ => ((ρ.1, k.1), (ρ.1, k.2.1), k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, _, s, .right t, ρ =>
    congrArg (fun k : _ × _ × _ => (k.1, k.2.1, ρ.1, k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, _, .left s, .both t, ρ =>
    congrArg (fun k : _ × _ × _ => ((ρ.1, k.1), k.2.1, ρ.1, k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, _, .right s, .both t, ρ =>
    congrArg (fun k : _ × _ × _ => (k.1, (ρ.1, k.2.1), ρ.1, k.2.2)) (splitAssoc s t ρ.2)
  | _, _, _, _, _, _, .both s, .both t, ρ =>
    congrArg (fun k : _ × _ × _ => ((ρ.1, k.1), (ρ.1, k.2.1), ρ.1, k.2.2)) (splitAssoc s t ρ.2)

/-- Both overlap policies give a proof-relevant separation algebra. -/
@[reducible] def prsa (ov : Bool) : PRSA (List L) where
  Eqv a b := ULift.{u} (PLift (a = b))
  eqvRefl _ := ⟨⟨rfl⟩⟩
  eqvSymm h := ⟨⟨h.down.down.symm⟩⟩
  eqvTrans h k := ⟨⟨h.down.down.trans k.down.down⟩⟩
  Sep := Sep ov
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

theorem emptyRightInv (w : Sep ov A [] B) : A = B := w.flip.emptyLeftInv

theorem splitAllRight : {A : List L} → (ρ : All F A) →
    (allRight (ov := ov) A).split ρ = (⟨⟩, ρ)
  | [], _ => rfl
  | _ :: _, ρ => congrArg (fun r => (r.1, ρ.1, r.2)) (splitAllRight ρ.2)

/-- A cut with a closed producer leaves the entire environment to the consumer. -/
theorem splitEmptyLeft : {ov : Bool} → {A Z : List L} → (w : Sep ov [] A Z) → (ρ : All F Z) →
    Eq.rec (motive := fun L _ => All F L) (w.split ρ).2 (emptyLeftInv w) = ρ
  | _, _, _, .nil, _ => rfl
  | _, _, _, .right w, ρ =>
    (transportCons (emptyLeftInv w) ρ.1 (w.split ρ.2).2).trans
      (congrArg (ρ.1, ·) (splitEmptyLeft w ρ.2))

/-- Eliminating an empty right support leaves the entire environment on the left. -/
theorem splitEmptyRight (w : Sep ov A [] B) (ρ : All F B) :
    Eq.rec (motive := fun L _ => All F L) (w.split ρ).1 (emptyRightInv w) = ρ :=
  (congrArg (fun r : _ × _ => Eq.rec (motive := fun L _ => All F L) r.2 (emptyRightInv w))
    (splitFlip w ρ).symm).trans (splitEmptyLeft w.flip ρ)

/-- Reverse the grouping without changing the three projected environments. -/
def assocLeft {A B C BC Z : List L} (w : Sep ov A BC Z) (t : Sep ov B C BC) :
    (AB : List L) × Sep ov A B AB × Sep ov AB C Z :=
  (prsa ov).assocLeft w t

theorem splitAssocLeft : {A B C BC Z : List L} → (w : Sep ov A BC Z) → (t : Sep ov B C BC) →
    (ρ : All F Z) →
    let r := assocLeft w t
    let a := w.split ρ
    let b := r.2.2.split ρ
    (a.1, (t.split a.2).1, (t.split a.2).2) =
      ((r.2.1.split b.1).1, (r.2.1.split b.1).2, b.2) := by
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
def swapOuter : {ov : Bool} → {A B C BC Z : List L} → Sep ov A BC Z → Sep ov B C BC →
    (AC : List L) × Sep ov B AC Z × Sep ov A C AC
  | _, _, _, _, _, _, .nil, .nil => ⟨[], .nil, .nil⟩
  | _, _, _, _, _, _, .left w, t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .right r.2.1, .left r.2.2⟩
  | _, _, _, _, _, _, .right w, .left t =>
    let r := swapOuter w t
    ⟨r.1, .left r.2.1, r.2.2⟩
  | _, _, _, _, _, _, .right w, .right t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .right r.2.1, .right r.2.2⟩
  | _, _, _, _, _, _, .right w, .both t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .both r.2.1, .right r.2.2⟩
  | _, _, _, _, _, _, .both w, .left t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .both r.2.1, .left r.2.2⟩
  | _, _, _, _, _, _, .both w, .right t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .right r.2.1, .both r.2.2⟩
  | _, _, _, _, _, _, .both w, .both t =>
    let r := swapOuter w t
    ⟨_ :: r.1, .both r.2.1, .both r.2.2⟩

/-- Exchanging the covers delivers each operand and the continuation
exactly their original occurrence environments. -/
theorem splitSwapOuter : {ov : Bool} → {A B C BC Z : List L} → (w : Sep ov A BC Z) →
    (t : Sep ov B C BC) → (ρ : All F Z) →
    let r := swapOuter w t
    let a := w.split ρ
    let b := r.2.1.split ρ
    (a.1, (t.split a.2).1, (t.split a.2).2) =
      ((r.2.2.split b.2).1, b.1, (r.2.2.split b.2).2)
  | _, _, _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, _, _, .left w, t, ρ =>
    congrArg (fun r : _ × _ => ((ρ.1, r.1), r.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, _, .right w, .left t, ρ =>
    congrArg (fun r => (r.1, (ρ.1, r.2.1), r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, _, .right w, .right t, ρ =>
    congrArg (fun r => (r.1, r.2.1, ρ.1, r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, _, .right w, .both t, ρ =>
    congrArg (fun r : _ × _ × _ => (r.1, (ρ.1, r.2.1), ρ.1, r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, _, .both w, .left t, ρ =>
    congrArg (fun r : _ × _ × _ => ((ρ.1, r.1), (ρ.1, r.2.1), r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, _, .both w, .right t, ρ =>
    congrArg (fun r : _ × _ × _ => ((ρ.1, r.1), r.2.1, ρ.1, r.2.2)) (splitSwapOuter w t ρ.2)
  | _, _, _, _, _, _, .both w, .both t, ρ =>
    congrArg (fun r : _ × _ × _ => ((ρ.1, r.1), (ρ.1, r.2.1), ρ.1, r.2.2)) (splitSwapOuter w t ρ.2)

/-- The inverse of merging disjoint environments. -/
abbrev partition {X Y Z : List L} (s : Split X Y Z) (z : All F Z) := s.split z

end Sep

namespace Split

@[match_pattern] abbrev nil : Split ([] : List L) [] [] := Sep.nil
@[match_pattern] abbrev left {x : L} {A B C : List L} (w : Split A B C) :
    Split (x :: A) B (x :: C) := Sep.left w
@[match_pattern] abbrev right {x : L} {A B C : List L} (w : Split A B C) :
    Split A (x :: B) (x :: C) := Sep.right w

abbrev allRight (Y : List L) : Split [] Y Y := Sep.allRight Y
abbrev disjoint : PRSA (List L) := Sep.prsa false

theorem partitionAllRight {A : List L} (ρ : All F A) :
    (allRight A).partition ρ = (⟨⟩, ρ) := Sep.splitAllRight ρ

end Split

def Sep.merge : {X Y Z : List L} → Split X Y Z → All F X → All F Y → All F Z
  | _, _, _, .nil, _, _ => ⟨⟩
  | _, _, _, .left s, x, y => (x.1, Sep.merge s x.2 y)
  | _, _, _, .right s, x, y => (y.1, Sep.merge s x y.2)

theorem Split.merge_ok (P : ∀ x, F x → Prop) :
    {X Y Z : List L} → (w : Split X Y Z) → (x : All F X) → (y : All F Y) →
    AllHolds P x → AllHolds P y → AllHolds P (w.merge x y)
  | _, _, _, .nil, _, _, _, _ => True.intro
  | _, _, _, .left w, x, y, hx, hy => ⟨hx.1, merge_ok P w x.2 y hx.2 hy⟩
  | _, _, _, .right w, x, y, hx, hy => ⟨hy.1, merge_ok P w x y.2 hx hy.2⟩

/-- Merging supplied values preserves the assignment at each occurrence. -/
theorem Split.partitionMerge : {X Y Z : List L} → (w : Split X Y Z) →
    (x : All F X) → (y : All F Y) → w.split (w.merge x y) = (x, y)
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .left w, x, y =>
    congrArg (fun p : _ × _ => ((x.1, p.1), p.2)) (partitionMerge w x.2 y)
  | _, _, _, .right w, x, y =>
    congrArg (fun p : _ × _ => (p.1, y.1, p.2)) (partitionMerge w x y.2)

theorem Split.mergeFlip : {X Y Z : List L} → (w : Split X Y Z) →
    (x : All F X) → (y : All F Y) → w.flip.merge y x = w.merge x y
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .left w, x, y => congrArg (x.1, ·) (mergeFlip w x.2 y)
  | _, _, _, .right w, x, y => congrArg (y.1, ·) (mergeFlip w x y.2)

theorem Split.mergePartition : {X Y Z : List L} → (w : Split X Y Z) → (z : All F Z) →
    w.merge (w.split z).1 (w.split z).2 = z
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left w, z => congrArg (z.1, ·) (mergePartition w z.2)
  | _, _, _, .right w, z => congrArg (z.1, ·) (mergePartition w z.2)

namespace Split
export Sep (merge partition)
end Split

namespace Cover

@[match_pattern] abbrev nil : Cover ([] : List L) [] [] := Sep.nil
@[match_pattern] abbrev left {x : L} {A B C : List L} (w : Cover A B C) :
    Cover (x :: A) B (x :: C) := Sep.left w
@[match_pattern] abbrev right {x : L} {A B C : List L} (w : Cover A B C) :
    Cover A (x :: B) (x :: C) := Sep.right w

@[match_pattern] abbrev both {x : L} {A B C : List L} (w : Cover A B C) :
    Cover (x :: A) (x :: B) (x :: C) := Sep.both w

abbrev allRight (Y : List L) : Cover [] Y Y := Sep.allRight Y
abbrev overlapping : PRSA (List L) := Sep.prsa true

theorem splitAllRight {A : List L} (ρ : All F A) :
    (allRight A).split ρ = (⟨⟩, ρ) := Sep.splitAllRight ρ

def diag : (A : List L) → Cover A A A
  | [] => .nil
  | _ :: xs => .both (diag xs)

theorem splitDiag : {A : List L} → (ρ : All F A) → (diag A).split ρ = (ρ, ρ)
  | [], _ => rfl
  | _ :: _, ρ => congrArg (fun r : _ × _ => ((ρ.1, r.1), ρ.1, r.2)) (splitDiag ρ.2)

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
  | _, _, _, .left w => .keep (thinLeft w)
  | _, _, _, .right w => .skip (thinLeft w)
  | _, _, _, .both w => .keep (thinLeft w)

def thinRight : {A B C : List L} → Cover A B C → Thin B C
  | _, _, _, .nil => .nil
  | _, _, _, .left w => .skip (thinRight w)
  | _, _, _, .right w => .keep (thinRight w)
  | _, _, _, .both w => .keep (thinRight w)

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
theorem coprod : {A B C : List L} → (w : Cover A B C) →
    w.thinLeft.coprod w.thinRight = ⟨C, Thin.id C, w⟩
  | _, _, _, .nil => rfl
  | _, _, _, .left w | _, _, _, .right w | _, _, _, .both w => by
    dsimp only [thinLeft, thinRight]
    rw [Thin.coprod, coprod w]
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

/-- Distribute a shared support X to both children, e.g. when pushing a
join handler into the arms of a case. -/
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

namespace Prelude.All

variable {S : Type u} {F : S → Type v}

/-- Put the selected binder values in front of the free environment. -/
def append : {A B : List S} → All F A → All F B → All F (A ++ B)
  | [], _, _, y => y
  | _ :: _, _, x, y => (x.1, append x.2 y)

def splitAppend : (A : List S) → {B : List S} → All F (A ++ B) → All F A × All F B
  | [], _, ρ => (⟨⟩, ρ)
  | _ :: A, _, ρ =>
    let r := splitAppend A ρ.2
    ((ρ.1, r.1), r.2)

theorem splitAppend_append : {A B : List S} → (x : All F A) → (y : All F B) →
    splitAppend A (append x y) = (x, y)
  | [], _, _, _ => rfl
  | _ :: _, _, x, y => congrArg (fun z : _ × _ => ((x.1, z.1), z.2)) (splitAppend_append x.2 y)

end Prelude.All

namespace Sonatina.Binding.Thin
open Prelude

variable {S : Type u} {F : S → Type v}

/-- McBride §7, with locally bound variables at the front of a list. -/
structure Prefix (Δ P Γ : List S) where
  bound : List S
  free : List S
  mask : Thin bound P
  rest : Thin free Γ
  eq : Δ = bound ++ free

def splitPrefix : (P : List S) → {Δ Γ : List S} → Thin Δ (P ++ Γ) → Prefix Δ P Γ
  | [], _, _, i => ⟨[], _, .nil, i, rfl⟩
  | _ :: P, _, _, .keep i =>
    let r := splitPrefix P i
    ⟨_, _, .keep r.mask, r.rest, congrArg (_ :: ·) r.eq⟩
  | _ :: P, _, _, .skip i =>
    let r := splitPrefix P i
    ⟨_, _, .skip r.mask, r.rest, r.eq⟩

theorem selectPrefix : (P : List S) → {Δ Γ : List S} → (i : Thin Δ (P ++ Γ)) →
    (x : All F P) → (ρ : All F Γ) →
    let r := splitPrefix P i
    Eq.rec (motive := fun X _ => All F X) (i.select (All.append x ρ)) r.eq =
      All.append (r.mask.select x) (r.rest.select ρ)
  | [], _, _, _, _, _ => rfl
  | _ :: P, _, _, .keep i, x, ρ => by
    have ih := selectPrefix P i x.2 ρ
    dsimp only [splitPrefix, select, All.append] at *
    exact (transportCons _ _ _).trans (congrArg (x.1, ·) ih)
  | _ :: P, _, _, .skip i, x, ρ => selectPrefix P i x.2 ρ

end Sonatina.Binding.Thin

namespace Sonatina.Binding
open Prelude

/-- Pull a passive/active partition back along a child's support. -/
def restrictSplit {S : Type u} : {Γ' Γ P Q : List S} → Thin Γ' Γ → Split P Q Γ →
    (P' : List S) × (Q' : List S) × Split P' Q' Γ' × Thin P' P × Thin Q' Q
  | _, _, _, _, .nil, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | _, _, _, _, .keep i, .left w =>
    let r := restrictSplit i w
    ⟨_, _, .left r.2.2.1, .keep r.2.2.2.1, r.2.2.2.2⟩
  | _, _, _, _, .keep i, .right w =>
    let r := restrictSplit i w
    ⟨_, _, .right r.2.2.1, r.2.2.2.1, .keep r.2.2.2.2⟩
  | _, _, _, _, .skip i, .left w =>
    let r := restrictSplit i w
    ⟨_, _, r.2.2.1, .skip r.2.2.2.1, r.2.2.2.2⟩
  | _, _, _, _, .skip i, .right w =>
    let r := restrictSplit i w
    ⟨_, _, r.2.2.1, r.2.2.2.1, .skip r.2.2.2.2⟩

theorem mergeRestrict {S : Type u} {F : S → Type v} : {Y X P Q : List S} → (i : Thin Y X) → (w : Split P Q X) →
    (a : All F P) → (b : All F Q) →
    let r := restrictSplit i w
    Sep.merge r.2.2.1 (r.2.2.2.1.select a) (r.2.2.2.2.select b) = i.select (Sep.merge w a b)
  | _, _, _, _, .nil, .nil, _, _ => rfl
  | _, _, _, _, .keep i, .left w, a, b => congrArg (a.1, ·) (mergeRestrict i w a.2 b)
  | _, _, _, _, .keep i, .right w, a, b => congrArg (b.1, ·) (mergeRestrict i w a b.2)
  | _, _, _, _, .skip i, .left w, a, b => mergeRestrict i w a.2 b
  | _, _, _, _, .skip i, .right w, a, b => mergeRestrict i w a b.2

theorem mergeNil {S : Type u} {F : S → Type v} : {P X : List S} → (w : Split P [] X) → (h : P = X) →
    (a : All F P) → (b : All F []) → Eq.rec (motive := fun Y _ => All F Y) a h = Sep.merge w a b
  | _, _, .nil, rfl, _, _ => rfl
  | _, _, .left w, h, a, b => by
    cases w.emptyRightInv
    exact congrArg (a.1, ·) (mergeNil w rfl a.2 b)

end Sonatina.Binding

namespace Sonatina.Binding

variable {S : Type u} {A B C D : List S}

namespace Thin

theorem compId : {A B : List S} → (i : Thin A B) → i.comp (.id B) = i
  | _, _, .nil => rfl
  | _, _, .keep i => congrArg keep (compId i)
  | _, _, .skip i => congrArg skip (compId i)

theorem compAssoc (i : Thin A B) (j : Thin B C) (k : Thin C D) :
    (i.comp j).comp k = i.comp (j.comp k) := by
  induction k generalizing A B with
  | nil => cases j; cases i; rfl
  | skip _ ih => exact congrArg skip (ih i j)
  | keep _ ih =>
    cases j with
    | skip j => exact congrArg skip (ih i j)
    | keep j =>
      cases i with
      | keep i => exact congrArg keep (ih i j)
      | skip i => exact congrArg skip (ih i j)

theorem coprodLeft : {A B C : List S} → (i : Thin A C) → (j : Thin B C) →
    (i.coprod j).2.2.thinLeft.comp (i.coprod j).2.1 = i
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .keep i, .keep j | _, _, _, .keep i, .skip j => congrArg keep (coprodLeft i j)
  | _, _, _, .skip i, .keep j | _, _, _, .skip i, .skip j => congrArg skip (coprodLeft i j)

theorem coprodRight : {A B C : List S} → (i : Thin A C) → (j : Thin B C) →
    (i.coprod j).2.2.thinRight.comp (i.coprod j).2.1 = j
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .keep i, .keep j | _, _, _, .skip i, .keep j => congrArg keep (coprodRight i j)
  | _, _, _, .keep i, .skip j | _, _, _, .skip i, .skip j => congrArg skip (coprodRight i j)

end Thin

/-- Exact output and input supports in their respective ambient contexts. -/
structure BiThinned (P : List S → List S → Type v) (D Γ : List S) where
  suppD : List S
  thinD : Thin suppD D
  suppG : List S
  thinG : Thin suppG Γ
  term : P suppD suppG

namespace BiThinned
variable {P : List S → List S → Type v}

def full (d : P A B) : BiThinned P A B := ⟨_, .id _, _, .id _, d⟩
abbrev supp (d : BiThinned P A B) := d.suppG
abbrev thin (d : BiThinned P A B) := d.thinG
def inputs (d : BiThinned P A B) : Thinned (P d.suppD) B := ⟨_, d.thinG, d.term⟩
def ofInputs (d : Thinned (P A) B) : BiThinned P A B := ⟨_, .id _, _, d.thin, d.term⟩
end BiThinned

end Sonatina.Binding

namespace Sonatina.Binding
open Prelude
variable {S : Type u} {A B C X Y : List S}

private def bits : (A : List S) → All (fun _ => Bool) A
  | [] => ⟨⟩
  | _ :: xs => (false, bits xs)

private theorem selectedBits (i : Thin A B) : i.select (bits B) = bits A := by
  induction i with
  | nil => rfl
  | skip _ ih => exact ih
  | keep _ ih => exact congrArg (false, ·) ih

/-- Two thinnings agree if they select the same flags for every tagging of the context. -/
theorem Thin.extSelect {i j : Thin A B}
    (h : ∀ ρ : All (fun _ => Bool) B, i.select ρ = j.select ρ) : i = j := by
  induction i with
  | nil => cases j; rfl
  | skip i ih =>
    cases j with
    | skip j => exact congrArg skip (ih fun ρ => h (false,ρ))
    | keep j =>
      have e := h (true, bits _)
      change i.select (bits _) = (true, _) at e
      rw [selectedBits] at e
      cases e
  | keep i ih =>
    cases j with
    | keep j => exact congrArg keep (ih fun ρ => congrArg Prod.snd (h (false,ρ)))
    | skip j =>
      have e := h (true, bits _)
      change (true, _) = j.select (bits _) at e
      rw [selectedBits j] at e
      cases e

namespace Cover
theorem thinDiagL (A : List S) : (diag A).thinLeft = .id A :=
  Thin.extSelect fun ρ => by rw [selectLeft, splitDiag, Thin.selectId]
theorem thinDiagR (A : List S) : (diag A).thinRight = .id A :=
  Thin.extSelect fun ρ => by rw [selectRight, splitDiag, Thin.selectId]
theorem thinAllRight (A : List S) : (allRight A).thinRight = .id A :=
  Thin.extSelect fun ρ => by rw [selectRight, splitAllRight, Thin.selectId]

theorem thinDistribute (z : Cover X C Y) (w : Cover A B C) :
    let u := distribute z w
    u.2.2.1.thinLeft.comp u.2.2.2.2.thinLeft = z.thinLeft ∧
    u.2.2.1.thinRight.comp u.2.2.2.2.thinLeft = w.thinLeft.comp z.thinRight ∧
    u.2.2.2.1.thinLeft.comp u.2.2.2.2.thinRight = z.thinLeft ∧
    u.2.2.2.1.thinRight.comp u.2.2.2.2.thinRight = w.thinRight.comp z.thinRight := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply Thin.extSelect <;> intro ρ <;>
    simp only [Thin.selectComp, selectLeft, selectRight]
  · exact congrArg (fun p => p.1.1) (splitDistribute z w ρ).symm
  · exact congrArg (fun p => p.1.2) (splitDistribute z w ρ).symm
  · exact congrArg (fun p => p.2.1) (splitDistribute z w ρ).symm
  · exact congrArg (fun p => p.2.2) (splitDistribute z w ρ).symm

theorem thinAssocLeft (z : Cover X C Y) (w : Cover A B C) :
    let u := z.assocLeft w
    (thinLeft u.2.1).comp (thinLeft u.2.2) = z.thinLeft ∧
    (thinRight u.2.1).comp (thinLeft u.2.2) = w.thinLeft.comp z.thinRight ∧
    (thinRight u.2.2) = w.thinRight.comp z.thinRight := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply Thin.extSelect <;> intro ρ <;>
    simp only [Thin.selectComp, selectLeft, selectRight]
  · exact congrArg Prod.fst (z.splitAssocLeft w ρ).symm
  · exact congrArg (fun p => p.2.1) (z.splitAssocLeft w ρ).symm
  · exact congrArg (fun p => p.2.2) (z.splitAssocLeft w ρ).symm

theorem thinSwap (z : Cover X C Y) (w : Cover A B C) :
    let u := z.swapOuter w
    (thinLeft u.2.2).comp (thinRight u.2.1) = z.thinLeft ∧
    (thinLeft u.2.1) = w.thinLeft.comp z.thinRight ∧
    (thinRight u.2.2).comp (thinRight u.2.1) = w.thinRight.comp z.thinRight := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> apply Thin.extSelect <;> intro ρ <;>
    simp only [Thin.selectComp, selectLeft, selectRight]
  · exact congrArg Prod.fst (z.splitSwapOuter w ρ).symm
  · exact congrArg (fun p => p.2.1) (z.splitSwapOuter w ρ).symm
  · exact congrArg (fun p => p.2.2) (z.splitSwapOuter w ρ).symm

end Cover
end Sonatina.Binding
