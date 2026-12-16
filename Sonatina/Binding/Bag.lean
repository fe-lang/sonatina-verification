import Sonatina.Binding

/-!
# Address routing for bags of occurrences

A. J. Rouvoet, *Correct by Construction Language Implementations* (TU Delft, 2021),
§5.4, Figure 5.9. Three proof-relevant permutations superimposed on an ordered
separation make order local to each interface. The environment action distinguishes
different permutations even at equal label types.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v

namespace Sonatina.Binding

open Prelude

/-- Ordered separation with overlap. A shared occurrence occupies one position
in the parent and one in each child. -/
inductive Cover {L : Type u} : List L → List L → List L → Type u where
  | nil : Cover [] [] []
  | left {x A B C} : Cover A B C → Cover (x :: A) B (x :: C)
  | right {x A B C} : Cover A B C → Cover A (x :: B) (x :: C)
  | both {x A B C} : Cover A B C → Cover (x :: A) (x :: B) (x :: C)

variable {L : Type u} {F : L → Type v} {X Y Z : List L}

def Split.merge : {X Y Z : List L} → Split X Y Z → All F X → All F Y → All F Z
  | _, _, _, .nil, _, _ => ⟨⟩
  | _, _, _, .left s, x, y => (x.1, s.merge x.2 y)
  | _, _, _, .right s, x, y => (y.1, s.merge x y.2)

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

/-- A pointwise invariant on addresses, optionally dependent on label type. -/
def AllHolds (P : ∀ x, F x → Prop) : {X : List L} → All F X → Prop
  | [], _ => True
  | x :: _, ρ => P x ρ.1 ∧ AllHolds P ρ.2

theorem AllHolds.imp (P Q : ∀ x, F x → Prop) (f : ∀ x a, P x a → Q x a) :
    {X : List L} → {ρ : All F X} → AllHolds P ρ → AllHolds Q ρ
  | [], _, _ => True.intro
  | _ :: _, ρ, h => ⟨f _ ρ.1 h.1, AllHolds.imp P Q f (ρ := ρ.2) h.2⟩

theorem Split.merge_ok (P : ∀ x, F x → Prop) :
    {X Y Z : List L} → (w : Split X Y Z) → (x : All F X) → (y : All F Y) →
    AllHolds P x → AllHolds P y → AllHolds P (w.merge x y)
  | _, _, _, .nil, _, _, _, _ => True.intro
  | _, _, _, .left w, x, y, hx, hy => ⟨hx.1, merge_ok P w x.2 y hx.2 hy⟩
  | _, _, _, .right w, x, y, hx, hy => ⟨hy.1, merge_ok P w x y.2 hx hy.2⟩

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

/-- Merging supplied values preserves the assignment at each occurrence. -/
theorem Split.partitionMerge : {X Y Z : List L} → (w : Split X Y Z) →
    (x : All F X) → (y : All F Y) → w.partition (w.merge x y) = (x, y)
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

theorem Split.mergePartition : {X Y Z : List L} → (w : Split X Y Z) → (z : All F Z) →
    w.merge (w.partition z).1 (w.partition z).2 = z
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left w, z => congrArg (z.1, ·) (mergePartition w z.2)
  | _, _, _, .right w, z => congrArg (z.1, ·) (mergePartition w z.2)

inductive Perm {L : Type u} : List L → List L → Type u where
  | nil : Perm [] []
  | skip {x X Y} : Perm X Y → Perm (x :: X) (x :: Y)
  | swap {x y Z} : Perm (x :: y :: Z) (y :: x :: Z)
  | trans {X Y Z} : Perm X Y → Perm Y Z → Perm X Z

private theorem pairEq {A B : Type v} {a a' : A} {b b' : B} (p : a = a') (q : b = b') :
    (a, b) = (a', b') := by cases p; cases q; rfl

namespace Perm

def refl : (X : List L) → Perm X X
  | [] => .nil
  | _ :: xs => .skip (refl xs)

def inv : {X Y : List L} → Perm X Y → Perm Y X
  | _, _, .nil => .nil
  | _, _, .skip p => .skip p.inv
  | _, _, .swap => .swap
  | _, _, .trans p q => .trans q.inv p.inv

def apply : {X Y : List L} → Perm X Y → All F X → All F Y
  | _, _, .nil, _ => ⟨⟩
  | _, _, .skip p, x => (x.1, p.apply x.2)
  | _, _, .swap, x => (x.2.1, x.1, x.2.2)
  | _, _, .trans p q, x => q.apply (p.apply x)

theorem apply_trans (p : Perm X Y) (q : Perm Y Z) (x : All F X) :
    (p.trans q).apply x = q.apply (p.apply x) := rfl

theorem apply_refl : {X : List L} → (x : All F X) → (refl X).apply x = x
  | [], _ => rfl
  | _ :: _, x => congrArg (x.1, ·) (apply_refl x.2)

theorem inv_refl : (X : List L) → (refl X).inv = refl X
  | [] => rfl
  | _ :: xs => congrArg Perm.skip (inv_refl xs)

theorem apply_inv_left : {X Y : List L} → (p : Perm X Y) → (x : All F X) →
    p.inv.apply (p.apply x) = x
  | _, _, .nil, _ => rfl
  | _, _, .skip p, x => congrArg (x.1, ·) (apply_inv_left p x.2)
  | _, _, .swap, _ => rfl
  | _, _, .trans p q, x =>
    (congrArg p.inv.apply (apply_inv_left q (p.apply x))).trans (apply_inv_left p x)

theorem apply_inv_right : {X Y : List L} → (p : Perm X Y) → (y : All F Y) →
    p.apply (p.inv.apply y) = y
  | _, _, .nil, _ => rfl
  | _, _, .skip p, y => congrArg (y.1, ·) (apply_inv_right p y.2)
  | _, _, .swap, _ => rfl
  | _, _, .trans p q, y =>
    (congrArg q.apply (apply_inv_right p (q.inv.apply y))).trans (apply_inv_right q y)

theorem apply_ok (P : ∀ l, F l → Prop) : {X Y : List L} → (p : Perm X Y) →
    (x : All F X) → AllHolds P x → AllHolds P (p.apply x)
  | _, _, .nil, _, _ => True.intro
  | _, _, .skip p, x, h => ⟨h.1, apply_ok P p x.2 h.2⟩
  | _, _, .swap, _, h => ⟨h.2.1, h.1, h.2.2⟩
  | _, _, .trans p q, x, h => apply_ok P q _ (apply_ok P p x h)

theorem empty (p : Perm X Y) : Y = [] → X = [] := by
  induction p with
  | nil => exact fun _ => rfl
  | skip | swap => intro h; cases h
  | trans _ _ ih ig => exact fun h => ih (ig h)

end Perm

/-- The permutations point from the ordered representation to the public lists. -/
inductive Bag {L : Type u} (R : List L → List L → List L → Type u)
    (X Y Z : List L) : Type u where
  | mk {U V W} : Perm U X → Perm V Y → Perm W Z → R U V W → Bag R X Y Z

abbrev BagSplit {L : Type u} := Bag (L := L) Split
abbrev BagCover {L : Type u} := Bag (L := L) Cover

namespace Bag

variable {R : List L → List L → List L → Type u} {X' Y' Z' : List L}

def ordered (w : R X Y Z) : Bag R X Y Z := .mk (.refl X) (.refl Y) (.refl Z) w

def resp (a : Perm X X') (b : Perm Y Y') (c : Perm Z Z') : Bag R X Y Z → Bag R X' Y' Z'
  | .mk p q r w => .mk (p.trans a) (q.trans b) (r.trans c) w

structure Normal (R : List L → List L → List L → Type u) (X Y Z : List L) where
  U : List L
  V : List L
  px : Perm U X
  py : Perm V Y
  w : R U V Z

end Bag

namespace BagSplit

def partition (s : BagSplit X Y Z) (z : All F Z) : All F X × All F Y :=
  match s with
  | .mk p q r w =>
    let parts := w.partition (r.inv.apply z)
    (p.apply parts.1, q.apply parts.2)

def merge (s : BagSplit X Y Z) (x : All F X) (y : All F Y) : All F Z :=
  match s with
  | .mk p q r w => r.apply (w.merge (p.inv.apply x) (q.inv.apply y))

theorem partitionMerge (s : BagSplit X Y Z) (x : All F X) (y : All F Y) :
    s.partition (s.merge x y) = (x, y) := by
  cases s with
  | mk p q r w =>
    dsimp only [partition, merge]
    rw [Perm.apply_inv_left, Split.partitionMerge, Perm.apply_inv_right, Perm.apply_inv_right]

theorem mergePartition (s : BagSplit X Y Z) (z : All F Z) :
    s.merge (s.partition z).1 (s.partition z).2 = z := by
  cases s with
  | mk p q r w =>
    dsimp only [partition, merge]
    rw [Perm.apply_inv_left, Perm.apply_inv_left, Split.mergePartition, Perm.apply_inv_right]

theorem merge_ok (P : ∀ l, F l → Prop) (s : BagSplit X Y Z)
    (x : All F X) (y : All F Y) (hx : AllHolds P x) (hy : AllHolds P y) :
    AllHolds P (s.merge x y) := by
  cases s with
  | mk p q r w =>
    exact r.apply_ok P _ (w.merge_ok P _ _ (p.inv.apply_ok P _ hx) (q.inv.apply_ok P _ hy))

end BagSplit

namespace BagCover

def split (s : BagCover X Y Z) (z : All F Z) : All F X × All F Y :=
  match s with
  | .mk p q r w =>
    let parts := w.split (r.inv.apply z)
    (p.apply parts.1, q.apply parts.2)

theorem split_ok (P : ∀ l, F l → Prop) (s : BagCover X Y Z)
    (z : All F Z) (hz : AllHolds P z) :
    AllHolds P (s.split z).1 ∧ AllHolds P (s.split z).2 := by
  cases s with
  | mk p q r w =>
    have h := w.split_ok P _ (r.inv.apply_ok P _ hz)
    exact ⟨p.apply_ok P _ h.1, q.apply_ok P _ h.2⟩

end BagCover

namespace BagSplit

variable {U V W X' Y' Z' : List L}

def Matches (s : BagSplit X Y Z) (x : All F X) (y : All F Y) (z : All F Z) : Prop :=
  s.partition z = (x, y)

theorem mk_matches (p : Perm U X) (q : Perm V Y) (r : Perm W Z) (w : Split U V W)
    {x : All F U} {y : All F V} {z : All F W} (h : w.partition z = (x, y)) :
    Matches (.mk p q r w) (p.apply x) (q.apply y) (r.apply z) := by
  dsimp only [Matches, partition]
  rw [Perm.apply_inv_left, h]

theorem ordered_matches (w : Split X Y Z) {x : All F X} {y : All F Y} {z : All F Z}
    (h : w.partition z = (x, y)) : Matches (.ordered w) x y z := by
  have k := mk_matches (.refl X) (.refl Y) (.refl Z) w h
  rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_refl] at k
  exact k

theorem resp_matches (a : Perm X X') (b : Perm Y Y') (c : Perm Z Z') (s : BagSplit X Y Z)
    {x : All F X} {y : All F Y} {z : All F Z} (h : s.Matches x y z) :
    Matches (s.resp a b c) (a.apply x) (b.apply y) (c.apply z) := by
  cases s with
  | mk p q r w =>
    dsimp only [Matches, Bag.resp, partition, Perm.inv, Perm.apply_trans]
    rw [Perm.apply_inv_left]
    exact congrArg (fun k => (a.apply k.1, b.apply k.2)) h

def flip : BagSplit X Y Z → BagSplit Y X Z
  | .mk p q r w => .mk q p r w.flip

theorem partitionFlip (s : BagSplit X Y Z) (z : All F Z) :
    s.flip.partition z = ((s.partition z).2, (s.partition z).1) := by
  cases s with
  | mk p q r w =>
    dsimp only [flip, partition]
    rw [Split.partitionFlip]

theorem flip_matches (s : BagSplit X Y Z) {x : All F X} {y : All F Y} {z : All F Z}
    (h : s.Matches x y z) : s.flip.Matches y x z := by
  unfold Matches at *
  rw [partitionFlip, h]

theorem positive (s : BagSplit X Y []) : X = [] ∧ Y = [] := by
  cases s with
  | mk p q r w =>
    cases r.empty rfl
    cases w
    exact ⟨p.inv.empty rfl, q.inv.empty rfl⟩

def emptyLeftInv : BagSplit [] X Y → Perm X Y
  | .mk p q r w => by
    cases p.empty rfl
    cases Split.emptyLeftInv w
    exact q.inv.trans r

theorem mergeFlip (s : BagSplit X Y Z) (x : All F X) (y : All F Y) :
    s.flip.merge y x = s.merge x y := by
  cases s with
  | mk p q r w => exact congrArg r.apply (w.mergeFlip _ _)

end BagSplit

namespace BagCover

variable {U V W X' Y' Z' : List L}

def Matches (s : BagCover X Y Z) (x : All F X) (y : All F Y) (z : All F Z) : Prop :=
  s.split z = (x, y)

theorem mk_matches (p : Perm U X) (q : Perm V Y) (r : Perm W Z) (w : Cover U V W)
    {x : All F U} {y : All F V} {z : All F W} (h : w.split z = (x, y)) :
    Matches (.mk p q r w) (p.apply x) (q.apply y) (r.apply z) := by
  dsimp only [Matches, split]
  rw [Perm.apply_inv_left, h]

theorem ordered_matches (w : Cover X Y Z) {x : All F X} {y : All F Y} {z : All F Z}
    (h : w.split z = (x, y)) : Matches (.ordered w) x y z := by
  have k := mk_matches (.refl X) (.refl Y) (.refl Z) w h
  rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_refl] at k
  exact k

theorem resp_matches (a : Perm X X') (b : Perm Y Y') (c : Perm Z Z') (s : BagCover X Y Z)
    {x : All F X} {y : All F Y} {z : All F Z} (h : s.Matches x y z) :
    Matches (s.resp a b c) (a.apply x) (b.apply y) (c.apply z) := by
  cases s with
  | mk p q r w =>
    dsimp only [Matches, Bag.resp, split, Perm.inv, Perm.apply_trans]
    rw [Perm.apply_inv_left]
    exact congrArg (fun k => (a.apply k.1, b.apply k.2)) h

def flip : BagCover X Y Z → BagCover Y X Z
  | .mk p q r w => .mk q p r w.flip

theorem splitFlip (s : BagCover X Y Z) (z : All F Z) :
    s.flip.split z = ((s.split z).2, (s.split z).1) := by
  cases s with
  | mk p q r w =>
    dsimp only [flip, split]
    rw [Cover.splitFlip]

theorem flip_matches (s : BagCover X Y Z) {x : All F X} {y : All F Y} {z : All F Z}
    (h : s.Matches x y z) : s.flip.Matches y x z := by
  unfold Matches at *
  rw [splitFlip, h]

theorem positive (s : BagCover X Y []) : X = [] ∧ Y = [] := by
  cases s with
  | mk p q r w =>
    cases r.empty rfl
    cases w
    exact ⟨p.inv.empty rfl, q.inv.empty rfl⟩

def emptyLeftInv : BagCover [] X Y → Perm X Y
  | .mk p q r w => by
    cases p.empty rfl
    cases w.emptyLeftInv
    exact q.inv.trans r

end BagCover

namespace BagSplit

variable {W : List L}

/-- Push the outer permutation through the ordered separation. A swap that
affects both children induces two swaps, one in each child environment. -/
private def push : {W Z : List L} → Perm W Z → {X Y : List L} → Split X Y W →
    Bag.Normal Split X Y Z
  | _, _, .nil, _, _, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | _, _, .skip p, _, _, .left w =>
    let n := push p w
    ⟨_, _, n.px.skip, n.py, .left n.w⟩
  | _, _, .skip p, _, _, .right w =>
    let n := push p w
    ⟨_, _, n.px, n.py.skip, .right n.w⟩
  | _, _, .swap, _, _, w =>
    match w with
    | .left s =>
      match s with
      | .left v => ⟨_, _, .swap, .refl _, .left (.left v)⟩
      | .right v => ⟨_, _, .refl _, .refl _, .right (.left v)⟩
    | .right s =>
      match s with
      | .left v => ⟨_, _, .refl _, .refl _, .left (.right v)⟩
      | .right v => ⟨_, _, .refl _, .swap, .right (.right v)⟩
  | _, _, .trans p q, _, _, w =>
    let n := push p w
    let m := push q n.w
    ⟨_, _, m.px.trans n.px, m.py.trans n.py, m.w⟩

private theorem push_sound : {W Z : List L} → (p : Perm W Z) → {X Y : List L} →
    (w : Split X Y W) → (z : All F W) →
    let n := push p w
    let t := n.w.partition (p.apply z)
    (n.px.apply t.1, n.py.apply t.2) = w.partition z
  | _, _, .nil, _, _, .nil, _ => rfl
  | _, _, .skip p, _, _, .left w, z =>
    congrArg (fun k : _ × _ => ((z.1, k.1), k.2)) (push_sound p w z.2)
  | _, _, .skip p, _, _, .right w, z =>
    congrArg (fun k : _ × _ => (k.1, (z.1, k.2))) (push_sound p w z.2)
  | _, _, .swap, _, _, w, _ =>
    match w with
    | .left s =>
      match s with
      | .left _ => pairEq rfl (Perm.apply_refl _)
      | .right _ => pairEq (Perm.apply_refl _) (Perm.apply_refl _)
    | .right s =>
      match s with
      | .left _ => pairEq (Perm.apply_refl _) (Perm.apply_refl _)
      | .right _ => pairEq (Perm.apply_refl _) rfl
  | _, _, .trans p q, _, _, w, z =>
    let n := push p w
    (congrArg (fun k : _ × _ => (n.px.apply k.1, n.py.apply k.2))
      (push_sound q n.w (p.apply z))).trans (push_sound p w z)

def normalize : BagSplit X Y Z → Bag.Normal Split X Y Z
  | .mk p q r w =>
    let n := push r w
    ⟨_, _, n.px.trans p, n.py.trans q, n.w⟩

theorem normalize_matches (s : BagSplit X Y Z) {x : All F X} {y : All F Y} {z : All F Z}
    (h : s.Matches x y z) : s.normalize.w.partition z =
      (s.normalize.px.inv.apply x, s.normalize.py.inv.apply y) := by
  have e : (s.normalize.px.apply (s.normalize.w.partition z).1,
            s.normalize.py.apply (s.normalize.w.partition z).2) = (x, y) := by
    cases s with
    | mk p q r w =>
      have k := push_sound r w (r.inv.apply z)
      dsimp only at k
      rw [Perm.apply_inv_right] at k
      exact (congrArg (fun t : _ × _ => (p.apply t.1, q.apply t.2)) k).trans h
  have h' := congrArg (fun a : _ × _ => (s.normalize.px.inv.apply a.1, s.normalize.py.inv.apply a.2)) e
  dsimp only at h'
  rw [Perm.apply_inv_left, Perm.apply_inv_left] at h'
  exact h'

end BagSplit

namespace BagCover

variable {W : List L}

/-- Push the outer permutation through the ordered separation. A swap that
affects both children induces two swaps, one in each child environment. -/
private def push : {W Z : List L} → Perm W Z → {X Y : List L} → Cover X Y W →
    Bag.Normal Cover X Y Z
  | _, _, .nil, _, _, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | _, _, .skip p, _, _, .left w =>
    let n := push p w
    ⟨_, _, n.px.skip, n.py, .left n.w⟩
  | _, _, .skip p, _, _, .right w =>
    let n := push p w
    ⟨_, _, n.px, n.py.skip, .right n.w⟩
  | _, _, .skip p, _, _, .both w =>
    let n := push p w
    ⟨_, _, n.px.skip, n.py.skip, .both n.w⟩
  | _, _, .swap, _, _, w =>
    match w with
    | .left s =>
      match s with
      | .left v => ⟨_, _, .swap, .refl _, .left (.left v)⟩
      | .right v => ⟨_, _, .refl _, .refl _, .right (.left v)⟩
      | .both v => ⟨_, _, .swap, .refl _, .both (.left v)⟩
    | .right s =>
      match s with
      | .left v => ⟨_, _, .refl _, .refl _, .left (.right v)⟩
      | .right v => ⟨_, _, .refl _, .swap, .right (.right v)⟩
      | .both v => ⟨_, _, .refl _, .swap, .both (.right v)⟩
    | .both s =>
      match s with
      | .left v => ⟨_, _, .swap, .refl _, .left (.both v)⟩
      | .right v => ⟨_, _, .refl _, .swap, .right (.both v)⟩
      | .both v => ⟨_, _, .swap, .swap, .both (.both v)⟩
  | _, _, .trans p q, _, _, w =>
    let n := push p w
    let m := push q n.w
    ⟨_, _, m.px.trans n.px, m.py.trans n.py, m.w⟩

private theorem push_sound : {W Z : List L} → (p : Perm W Z) → {X Y : List L} →
    (w : Cover X Y W) → (z : All F W) →
    let n := push p w
    let t := n.w.split (p.apply z)
    (n.px.apply t.1, n.py.apply t.2) = w.split z
  | _, _, .nil, _, _, .nil, _ => rfl
  | _, _, .skip p, _, _, .left w, z =>
    congrArg (fun k : _ × _ => ((z.1, k.1), k.2)) (push_sound p w z.2)
  | _, _, .skip p, _, _, .right w, z =>
    congrArg (fun k : _ × _ => (k.1, (z.1, k.2))) (push_sound p w z.2)
  | _, _, .skip p, _, _, .both w, z =>
    congrArg (fun k : _ × _ => ((z.1, k.1), (z.1, k.2))) (push_sound p w z.2)
  | _, _, .swap, _, _, w, _ =>
    match w with
    | .left s =>
      match s with
      | .left _ => pairEq rfl (Perm.apply_refl _)
      | .right _ => pairEq (Perm.apply_refl _) (Perm.apply_refl _)
      | .both _ => pairEq rfl (Perm.apply_refl _)
    | .right s =>
      match s with
      | .left _ => pairEq (Perm.apply_refl _) (Perm.apply_refl _)
      | .right _ => pairEq (Perm.apply_refl _) rfl
      | .both _ => pairEq (Perm.apply_refl _) rfl
    | .both s =>
      match s with
      | .left _ => pairEq rfl (Perm.apply_refl _)
      | .right _ => pairEq (Perm.apply_refl _) rfl
      | .both _ => pairEq rfl rfl
  | _, _, .trans p q, _, _, w, z =>
    let n := push p w
    (congrArg (fun k : _ × _ => (n.px.apply k.1, n.py.apply k.2))
      (push_sound q n.w (p.apply z))).trans (push_sound p w z)

def normalize : BagCover X Y Z → Bag.Normal Cover X Y Z
  | .mk p q r w =>
    let n := push r w
    ⟨_, _, n.px.trans p, n.py.trans q, n.w⟩

theorem normalize_matches (s : BagCover X Y Z) {x : All F X} {y : All F Y} {z : All F Z}
    (h : s.Matches x y z) : s.normalize.w.split z =
      (s.normalize.px.inv.apply x, s.normalize.py.inv.apply y) := by
  have e : (s.normalize.px.apply (s.normalize.w.split z).1,
            s.normalize.py.apply (s.normalize.w.split z).2) = (x, y) := by
    cases s with
    | mk p q r w =>
      have k := push_sound r w (r.inv.apply z)
      dsimp only at k
      rw [Perm.apply_inv_right] at k
      exact (congrArg (fun t : _ × _ => (p.apply t.1, q.apply t.2)) k).trans h
  have h' := congrArg (fun a : _ × _ => (s.normalize.px.inv.apply a.1, s.normalize.py.inv.apply a.2)) e
  dsimp only at h'
  rw [Perm.apply_inv_left, Perm.apply_inv_left] at h'
  exact h'

end BagCover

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

end Cover

variable {A B AB C : List L}

/-- Normalize the outer binding first. Its induced permutation on the
intermediate list determines how to normalize the inner binding. -/
private def Bag.group {R : List L → List L → List L → Type u}
    (norm : {X Y Z : List L} → Bag R X Y Z → Bag.Normal R X Y Z)
    (rot : {A B AB C Z : List L} → R A B AB → R AB C Z → (BC : List L) × R A BC Z × R B C BC)
    (s : Bag R A B AB) (t : Bag R AB C Z) : (BC : List L) × Bag R A BC Z × Bag R B C BC :=
  let n := norm t
  let m := norm (s.resp (.refl _) (.refl _) n.px.inv)
  let r := rot m.w n.w
  ⟨r.1, .mk m.px (.refl _) (.refl _) r.2.1, .mk m.py n.py (.refl _) r.2.2⟩

namespace BagSplit

def assoc (s : BagSplit A B AB) (t : BagSplit AB C Z) :
    (BC : List L) × BagSplit A BC Z × BagSplit B C BC :=
  Bag.group normalize Split.disjoint.assoc s t

theorem assoc_matches (s : BagSplit A B AB) (t : BagSplit AB C Z)
    {x : All F A} {y : All F B} {xy : All F AB} {z : All F C} {xyz : All F Z}
    (hs : s.Matches x y xy) (ht : t.Matches xy z xyz) :
    ∃ yz : All F (assoc s t).1,
      (assoc s t).2.1.Matches x yz xyz ∧ (assoc s t).2.2.Matches y z yz := by
  let n := t.normalize
  let u : BagSplit A B n.U := s.resp (.refl A) (.refl B) n.px.inv
  let m := u.normalize
  let r := Split.disjoint.assoc m.w n.w
  let yz := (r.2.1.partition xyz).2
  have ht' : n.w.partition xyz = (n.px.inv.apply xy, n.py.inv.apply z) := t.normalize_matches ht
  have hu := resp_matches (.refl A) (.refl B) n.px.inv s hs
  rw [Perm.apply_refl, Perm.apply_refl] at hu
  have hs' : m.w.partition (n.px.inv.apply xy) = (m.px.inv.apply x, m.py.inv.apply y) :=
    u.normalize_matches hu
  have k := Split.partitionAssoc m.w n.w xyz
  dsimp only at k
  rw [ht', hs'] at k
  have left : r.2.1.partition xyz = (m.px.inv.apply x, yz) :=
    pairEq (congrArg Prod.fst k).symm rfl
  have right : r.2.2.partition yz = (m.py.inv.apply y, n.py.inv.apply z) :=
    (congrArg Prod.snd k).symm
  have a := mk_matches m.px (.refl _) (.refl _) r.2.1 left
  have b := mk_matches m.py n.py (.refl _) r.2.2 right
  rw [Perm.apply_inv_right, Perm.apply_refl, Perm.apply_refl] at a
  rw [Perm.apply_inv_right, Perm.apply_inv_right, Perm.apply_refl] at b
  exact ⟨yz, a, b⟩

end BagSplit

namespace BagCover

def assoc (s : BagCover A B AB) (t : BagCover AB C Z) :
    (BC : List L) × BagCover A BC Z × BagCover B C BC :=
  Bag.group normalize Cover.assoc s t

theorem assoc_matches (s : BagCover A B AB) (t : BagCover AB C Z)
    {x : All F A} {y : All F B} {xy : All F AB} {z : All F C} {xyz : All F Z}
    (hs : s.Matches x y xy) (ht : t.Matches xy z xyz) :
    ∃ yz : All F (assoc s t).1,
      (assoc s t).2.1.Matches x yz xyz ∧ (assoc s t).2.2.Matches y z yz := by
  let n := t.normalize
  let u : BagCover A B n.U := s.resp (.refl A) (.refl B) n.px.inv
  let m := u.normalize
  let r := Cover.assoc m.w n.w
  let yz := (r.2.1.split xyz).2
  have ht' : n.w.split xyz = (n.px.inv.apply xy, n.py.inv.apply z) := t.normalize_matches ht
  have hu := resp_matches (.refl A) (.refl B) n.px.inv s hs
  rw [Perm.apply_refl, Perm.apply_refl] at hu
  have hs' : m.w.split (n.px.inv.apply xy) = (m.px.inv.apply x, m.py.inv.apply y) :=
    u.normalize_matches hu
  have k := Cover.splitAssoc m.w n.w xyz
  dsimp only at k
  rw [ht', hs'] at k
  have left : r.2.1.split xyz = (m.px.inv.apply x, yz) :=
    pairEq (congrArg Prod.fst k).symm rfl
  have right : r.2.2.split yz = (m.py.inv.apply y, n.py.inv.apply z) :=
    (congrArg Prod.snd k).symm
  have a := mk_matches m.px (.refl _) (.refl _) r.2.1 left
  have b := mk_matches m.py n.py (.refl _) r.2.2 right
  rw [Perm.apply_inv_right, Perm.apply_refl, Perm.apply_refl] at a
  rw [Perm.apply_inv_right, Perm.apply_inv_right, Perm.apply_refl] at b
  exact ⟨yz, a, b⟩

end BagCover

end Sonatina.Binding
