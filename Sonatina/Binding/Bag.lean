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

/-- Select one occurrence and keep the others in their original order. -/
inductive Pick {L : Type u} (x : L) : List L → List L → Type u where
  | here {X} : Pick x (x :: X) X
  | there {y X Y} : Pick x X Y → Pick x (y :: X) (y :: Y)

namespace Pick

variable {x y : L}

def take : {X Y : List L} → Pick x X Y → All F X → F x × All F Y
  | _, _, .here, ρ => ρ
  | _, _, .there t, ρ =>
    let a := t.take ρ.2
    (a.1, ρ.1, a.2)

def put : {X Y : List L} → Pick x X Y → F x → All F Y → All F X
  | _, _, .here, a, ρ => (a, ρ)
  | _, _, .there t, a, ρ => (ρ.1, t.put a ρ.2)

theorem put_take : {X Y : List L} → (t : Pick x X Y) → (ρ : All F X) →
    t.put (t.take ρ).1 (t.take ρ).2 = ρ
  | _, _, .here, _ => rfl
  | _, _, .there t, ρ => congrArg (ρ.1, ·) (put_take t ρ.2)

theorem take_put : {X Y : List L} → (t : Pick x X Y) → (a : F x) → (ρ : All F Y) →
    t.take (t.put a ρ) = (a, ρ)
  | _, _, .here, _, _ => rfl
  | _, _, .there t, a, ρ => congrArg (fun p : _ × _ => (p.1, ρ.1, p.2)) (take_put t a ρ.2)

theorem take_ok (P : ∀ l, F l → Prop) : {X Y : List L} → (t : Pick x X Y) →
    (ρ : All F X) → AllHolds P ρ → P x (t.take ρ).1 ∧ AllHolds P (t.take ρ).2
  | _, _, .here, _, h => h
  | _, _, .there t, ρ, h =>
    let k := take_ok P t ρ.2 h.2
    ⟨k.1, h.1, k.2⟩

/-- Exchange two successive selections without comparing their label types. -/
def exchange : {X Y Z : List L} → Pick x X Y → Pick y Y Z →
    (U : List L) × Pick y X U × Pick x U Z
  | _, _, _, .here, b => ⟨_, .there b, .here⟩
  | _, _, _, .there a, .here => ⟨_, .here, a⟩
  | _, _, _, .there a, .there b =>
    let r := exchange a b
    ⟨_, .there r.2.1, .there r.2.2⟩

theorem exchange_take : {X Y Z : List L} → (a : Pick x X Y) → (b : Pick y Y Z) →
    (ρ : All F X) →
    let r := exchange a b
    let u := a.take ρ
    let v := r.2.1.take ρ
    (v.1, r.2.2.take v.2) = ((b.take u.2).1, u.1, (b.take u.2).2)
  | _, _, _, .here, _, _ => rfl
  | _, _, _, .there _, .here, _ => rfl
  | _, _, _, .there a, .there b, ρ =>
    congrArg (fun p : _ × _ × _ => (p.1, p.2.1, ρ.1, p.2.2)) (exchange_take a b ρ.2)

end Pick

/-- A permutation is the sequence of source occurrences selected in output
order. Each selection shortens the source. The representation contains
exactly one choice per label, with at most n(n+1)/2 pick constructors. -/
inductive Perm {L : Type u} : List L → List L → Type u where
  | nil : Perm [] []
  | cons {x X U Y} : Pick x X U → Perm U Y → Perm X (x :: Y)

/-- Number of routing constructors, excluding the context indices. -/
def Pick.nodes {x : L} : {X Y : List L} → Pick x X Y → Nat
  | _, _, .here => 1
  | _, _, .there t => t.nodes + 1

private theorem Pick.nodes_le {x : L} : {X Y : List L} → (t : Pick x X Y) →
    X.length = Y.length + 1 ∧ t.nodes ≤ X.length
  | _, _, .here => ⟨rfl, Nat.succ_pos _⟩
  | _, _, .there t =>
    let h := nodes_le t
    ⟨congrArg Nat.succ h.1, Nat.succ_le_succ h.2⟩

/-- Count the permutation spine together with its occurrence selections. -/
def Perm.nodes : {X Y : List L} → Perm X Y → Nat
  | _, _, .nil => 1
  | _, _, .cons t p => p.nodes + t.nodes + 1

/-- The bound depends only on the current interface, including after
arbitrarily many compositions, reindexings or reassociations. -/
theorem Perm.nodes_le : {X Y : List L} → (p : Perm X Y) →
    p.nodes ≤ (X.length + 1) * (X.length + 1)
  | _, _, .nil => Nat.le_refl _
  | X, _, .cons t p => by
    have h := t.nodes_le
    have k := Nat.succ_le_succ (Nat.add_le_add (nodes_le p) h.2)
    rw [← h.1] at k
    rw [Nat.succ_mul, Nat.mul_succ]
    exact Nat.le_trans k (Nat.add_le_add_left (Nat.succ_pos _) _)

private theorem pairEq {A B : Type v} {a a' : A} {b b' : B} (p : a = a') (q : b = b') :
    (a, b) = (a', b') := by cases p; cases q; rfl

namespace Perm

variable {x : L}

def skip (p : Perm X Y) : Perm (x :: X) (x :: Y) := .cons .here p

def refl : (X : List L) → Perm X X
  | [] => .nil
  | _ :: xs => .skip (refl xs)

def swap {y : L} : Perm (x :: y :: Z) (y :: x :: Z) := .cons (.there .here) (.refl _)

def apply : {X Y : List L} → Perm X Y → All F X → All F Y
  | _, _, .nil, _ => ⟨⟩
  | _, _, .cons t p, ρ =>
    let u := t.take ρ
    (u.1, p.apply u.2)

/-- Route backwards without constructing an inverse permutation. -/
def applyInv : {X Y : List L} → Perm X Y → All F Y → All F X
  | _, _, .nil, _ => ⟨⟩
  | _, _, .cons t p, ρ => t.put ρ.1 (p.applyInv ρ.2)

theorem apply_refl : {X : List L} → (x : All F X) → (refl X).apply x = x
  | [], _ => rfl
  | _ :: _, x => congrArg (x.1, ·) (apply_refl x.2)

theorem applyInv_refl : {X : List L} → (x : All F X) → (refl X).applyInv x = x
  | [], _ => rfl
  | _ :: _, x => congrArg (x.1, ·) (applyInv_refl x.2)

theorem applyInv_left : {X Y : List L} → (p : Perm X Y) → (ρ : All F X) →
    p.applyInv (p.apply ρ) = ρ
  | _, _, .nil, _ => rfl
  | _, _, .cons t p, ρ =>
    (congrArg (t.put (t.take ρ).1) (applyInv_left p (t.take ρ).2)).trans (t.put_take ρ)

theorem applyInv_right : {X Y : List L} → (p : Perm X Y) → (ρ : All F Y) →
    p.apply (p.applyInv ρ) = ρ
  | _, _, .nil, _ => rfl
  | _, _, .cons t p, ρ =>
    (congrArg (fun k : _ × _ => (k.1, p.apply k.2))
      (t.take_put ρ.1 (p.applyInv ρ.2))).trans (congrArg (ρ.1, ·) (applyInv_right p ρ.2))

/-- A selection from a permuted sequence induces a selection from the
source and a permutation of the remaining occurrences. -/
private def peel : {X Y Z : List L} → Perm X Y → Pick x Y Z →
    (U : List L) × Pick x X U × Perm U Z
  | _, _, _, .cons t p, .here => ⟨_, t, p⟩
  | _, _, _, .cons t p, .there s =>
    let r := peel p s
    let a := t.exchange r.2.1
    ⟨_, a.2.1, .cons a.2.2 r.2.2⟩

private theorem peel_apply : {X Y Z : List L} → (p : Perm X Y) → (s : Pick x Y Z) →
    (ρ : All F X) →
    let r := peel p s
    let u := r.2.1.take ρ
    (u.1, r.2.2.apply u.2) = s.take (p.apply ρ)
  | _, _, _, .cons _ _, .here, _ => rfl
  | _, _, _, .cons t p, .there s, ρ =>
    let r := peel p s
    (congrArg (fun k : _ × _ × _ => (k.1, k.2.1, r.2.2.apply k.2.2))
      (t.exchange_take r.2.1 ρ)).trans
      (congrArg (fun k : _ × _ => (k.1, (t.take ρ).1, k.2)) (peel_apply p s (t.take ρ).2))

/-- Fuse both selections into one sequence. No record of the intermediate
permutation remains in the result. -/
def trans : {X Y Z : List L} → Perm X Y → Perm Y Z → Perm X Z
  | _, _, _, p, .nil => match p with | .nil => .nil
  | _, _, _, p, .cons t q =>
    let r := peel p t
    .cons r.2.1 (trans r.2.2 q)
termination_by structural _ _ _ _ q => q

theorem apply_trans (p : Perm X Y) (q : Perm Y Z) (ρ : All F X) :
    (p.trans q).apply ρ = q.apply (p.apply ρ) := by
  induction q generalizing X with
  | nil => cases p; rfl
  | cons t q ih =>
    let r := peel p t
    let u := r.2.1.take ρ
    exact (congrArg (u.1, ·) (ih r.2.2 u.2)).trans
      (congrArg (fun k : _ × _ => (k.1, q.apply k.2)) (peel_apply p t ρ))

theorem applyInv_trans (p : Perm X Y) (q : Perm Y Z) (ρ : All F Z) :
    (p.trans q).applyInv ρ = p.applyInv (q.applyInv ρ) := by
  rw [← applyInv_left (p.trans q) (p.applyInv _), apply_trans, applyInv_right, applyInv_right]

/-- Insert a new head into an existing permutation at a chosen output position. -/
def insert : {Y Z : List L} → Pick x Y Z → {X : List L} → Perm X Z → Perm (x :: X) Y
  | _, _, .here, _, p => .skip p
  | _, _, .there s, _, .cons t p => .cons (.there t) (insert s p)

theorem apply_insert : {Y Z : List L} → (s : Pick x Y Z) → {X : List L} →
    (p : Perm X Z) → (a : F x) → (ρ : All F X) →
    (insert s p).apply (All.cons a ρ) = s.put a (p.apply ρ)
  | _, _, .here, _, _, _, _ => rfl
  | _, _, .there s, _, .cons t p, a, ρ =>
    congrArg ((t.take ρ).1, ·) (apply_insert s p a (t.take ρ).2)

def inv : {X Y : List L} → Perm X Y → Perm Y X
  | _, _, .nil => .nil
  | _, _, .cons t p => insert t p.inv

theorem inv_refl : (X : List L) → (refl X).inv = refl X
  | [] => rfl
  | _ :: xs => congrArg Perm.skip (inv_refl xs)

theorem inv_apply : {X Y : List L} → (p : Perm X Y) → (ρ : All F Y) →
    p.inv.apply ρ = p.applyInv ρ
  | _, _, .nil, _ => rfl
  | _, _, .cons t p, ρ =>
    (apply_insert t p.inv ρ.1 ρ.2).trans (congrArg (t.put ρ.1) (inv_apply p ρ.2))

theorem apply_inv_left (p : Perm X Y) (ρ : All F X) :
    p.inv.apply (p.apply ρ) = ρ := by rw [inv_apply, applyInv_left]

theorem apply_inv_right (p : Perm X Y) (ρ : All F Y) :
    p.apply (p.inv.apply ρ) = ρ := by rw [inv_apply, applyInv_right]

theorem apply_ok (P : ∀ l, F l → Prop) : {X Y : List L} → (p : Perm X Y) →
    (ρ : All F X) → AllHolds P ρ → AllHolds P (p.apply ρ)
  | _, _, .nil, _, _ => True.intro
  | _, _, .cons t p, ρ, h =>
    let k := t.take_ok P ρ h
    ⟨k.1, apply_ok P p _ k.2⟩

theorem applyInv_ok (P : ∀ l, F l → Prop) (p : Perm X Y) (ρ : All F Y) (h : AllHolds P ρ) :
    AllHolds P (p.applyInv ρ) := by
  rw [← inv_apply]
  exact p.inv.apply_ok P ρ h

theorem empty (p : Perm X Y) : Y = [] → X = [] := by
  cases p with
  | nil => exact fun _ => rfl
  | cons => intro h; cases h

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
    let parts := w.partition (r.applyInv z)
    (p.apply parts.1, q.apply parts.2)

def merge (s : BagSplit X Y Z) (x : All F X) (y : All F Y) : All F Z :=
  match s with
  | .mk p q r w => r.apply (w.merge (p.applyInv x) (q.applyInv y))

theorem partitionMerge (s : BagSplit X Y Z) (x : All F X) (y : All F Y) :
    s.partition (s.merge x y) = (x, y) := by
  cases s with
  | mk p q r w =>
    dsimp only [partition, merge]
    rw [Perm.applyInv_left, Split.partitionMerge, Perm.applyInv_right, Perm.applyInv_right]

theorem mergePartition (s : BagSplit X Y Z) (z : All F Z) :
    s.merge (s.partition z).1 (s.partition z).2 = z := by
  cases s with
  | mk p q r w =>
    dsimp only [partition, merge]
    rw [Perm.applyInv_left, Perm.applyInv_left, Split.mergePartition, Perm.applyInv_right]

theorem merge_ok (P : ∀ l, F l → Prop) (s : BagSplit X Y Z)
    (x : All F X) (y : All F Y) (hx : AllHolds P x) (hy : AllHolds P y) :
    AllHolds P (s.merge x y) := by
  cases s with
  | mk p q r w =>
    exact r.apply_ok P _ (w.merge_ok P _ _ (p.applyInv_ok P _ hx) (q.applyInv_ok P _ hy))

end BagSplit

namespace BagCover

def split (s : BagCover X Y Z) (z : All F Z) : All F X × All F Y :=
  match s with
  | .mk p q r w =>
    let parts := w.split (r.applyInv z)
    (p.apply parts.1, q.apply parts.2)

theorem split_ok (P : ∀ l, F l → Prop) (s : BagCover X Y Z)
    (z : All F Z) (hz : AllHolds P z) :
    AllHolds P (s.split z).1 ∧ AllHolds P (s.split z).2 := by
  cases s with
  | mk p q r w =>
    have h := w.split_ok P _ (r.applyInv_ok P _ hz)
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
  rw [Perm.applyInv_left, h]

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
    dsimp only [Matches, Bag.resp, partition]
    rw [Perm.applyInv_trans, Perm.applyInv_left, Perm.apply_trans, Perm.apply_trans]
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
  rw [Perm.applyInv_left, h]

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
    dsimp only [Matches, Bag.resp, split]
    rw [Perm.applyInv_trans, Perm.applyInv_left, Perm.apply_trans, Perm.apply_trans]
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

/-- Removing one parent occurrence also identifies its position in each
affected child. The residual witness partitions the remaining inputs. -/
private inductive Hit (x : L) (X Y U : List L) : Type u where
  | left {A} : Pick x X A → Split A Y U → Hit x X Y U
  | right {B} : Pick x Y B → Split X B U → Hit x X Y U

private def Hit.route {x : L} {U : List L} (a : F x) (ρ : All F U) :
    Hit x X Y U → All F X × All F Y
  | .left t w =>
    let p := w.partition ρ
    (t.put a p.1, p.2)
  | .right u w =>
    let p := w.partition ρ
    (p.1, u.put a p.2)

private def locate {x : L} : {W U : List L} → Pick x W U → {X Y : List L} →
    Split X Y W → Hit x X Y U
  | _, _, .here, _, _, .left s => .left .here s
  | _, _, .here, _, _, .right s => .right .here s
  | _, _, .there p, _, _, .left s =>
    match locate p s with
    | .left t w => .left (.there t) (.left w)
    | .right u w => .right u (.left w)
  | _, _, .there p, _, _, .right s =>
    match locate p s with
    | .left t w => .left t (.right w)
    | .right u w => .right (.there u) (.right w)

private theorem locate_route {x : L} {U : List L} (p : Pick x W U) (s : Split X Y W) (z : All F W) :
    (locate p s).route (p.take z).1 (p.take z).2 = s.partition z := by
  induction p generalizing X Y with
  | here => cases s <;> rfl
  | there p ih =>
    cases s with
    | left s =>
      have h := congrArg (fun k : _ × _ => ((z.1, k.1), k.2)) (ih s z.2)
      rw [locate]
      cases e : locate p s <;> rw [e] at h <;> exact h
    | right s =>
      have h := congrArg (fun k : _ × _ => (k.1, (z.1, k.2))) (ih s z.2)
      rw [locate]
      cases e : locate p s <;> rw [e] at h <;> exact h

private def push : {W Z : List L} → Perm W Z → {X Y : List L} → Split X Y W →
    Bag.Normal Split X Y Z
  | _, _, .nil, _, _, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | _, _, .cons i p, _, _, w =>
    match locate i w with
    | .left t s =>
      let n := push p s
      ⟨_, _, Perm.insert t n.px, n.py, .left n.w⟩
    | .right u s =>
      let n := push p s
      ⟨_, _, n.px, Perm.insert u n.py, .right n.w⟩

private theorem push_sound (p : Perm W Z) (w : Split X Y W) (z : All F W) :
    let n := push p w
    let t := n.w.partition (p.apply z)
    (n.px.apply t.1, n.py.apply t.2) = w.partition z := by
  induction p generalizing X Y with
  | nil => cases w; rfl
  | cons i p ih =>
    refine Eq.trans ?_ (locate_route i w z)
    dsimp only [push, Perm.apply]
    cases locate i w with
    | left t s =>
      let a := (i.take z).1
      let b := (i.take z).2
      let n := push p s
      let v := n.w.partition (p.apply b)
      exact (pairEq (Perm.apply_insert t n.px a v.1) rfl).trans
        (congrArg (fun k : _ × _ => (t.put a k.1, k.2)) (ih s b))
    | right u s =>
      let a := (i.take z).1
      let b := (i.take z).2
      let n := push p s
      let v := n.w.partition (p.apply b)
      exact (pairEq rfl (Perm.apply_insert u n.py a v.2)).trans
        (congrArg (fun k : _ × _ => (k.1, u.put a k.2)) (ih s b))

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
      dsimp only [normalize]
      rw [Perm.apply_trans, Perm.apply_trans]
      rw [Perm.inv_apply] at k
      exact (congrArg (fun t : _ × _ => (p.apply t.1, q.apply t.2)) k).trans h
  have h' := congrArg (fun a : _ × _ => (s.normalize.px.inv.apply a.1, s.normalize.py.inv.apply a.2)) e
  dsimp only at h'
  rw [Perm.apply_inv_left, Perm.apply_inv_left] at h'
  exact h'

end BagSplit

namespace BagCover

variable {W : List L}

/-- Removing one parent occurrence also identifies its position in each
affected child. The residual witness partitions the remaining inputs. -/
private inductive Hit (x : L) (X Y U : List L) : Type u where
  | left {A} : Pick x X A → Cover A Y U → Hit x X Y U
  | right {B} : Pick x Y B → Cover X B U → Hit x X Y U
  | both {A B} : Pick x X A → Pick x Y B → Cover A B U → Hit x X Y U

private def Hit.route {x : L} {U : List L} (a : F x) (ρ : All F U) :
    Hit x X Y U → All F X × All F Y
  | .left t w =>
    let p := w.split ρ
    (t.put a p.1, p.2)
  | .right u w =>
    let p := w.split ρ
    (p.1, u.put a p.2)
  | .both t u w =>
    let p := w.split ρ
    (t.put a p.1, u.put a p.2)

private def locate {x : L} : {W U : List L} → Pick x W U → {X Y : List L} →
    Cover X Y W → Hit x X Y U
  | _, _, .here, _, _, .left s => .left .here s
  | _, _, .here, _, _, .right s => .right .here s
  | _, _, .here, _, _, .both s => .both .here .here s
  | _, _, .there p, _, _, .left s =>
    match locate p s with
    | .left t w => .left (.there t) (.left w)
    | .right u w => .right u (.left w)
    | .both t u w => .both (.there t) u (.left w)
  | _, _, .there p, _, _, .right s =>
    match locate p s with
    | .left t w => .left t (.right w)
    | .right u w => .right (.there u) (.right w)
    | .both t u w => .both t (.there u) (.right w)
  | _, _, .there p, _, _, .both s =>
    match locate p s with
    | .left t w => .left (.there t) (.both w)
    | .right u w => .right (.there u) (.both w)
    | .both t u w => .both (.there t) (.there u) (.both w)

private theorem locate_route {x : L} {U : List L} (p : Pick x W U) (s : Cover X Y W) (z : All F W) :
    (locate p s).route (p.take z).1 (p.take z).2 = s.split z := by
  induction p generalizing X Y with
  | here => cases s <;> rfl
  | there p ih =>
    cases s with
    | left s =>
      have h := congrArg (fun k : _ × _ => ((z.1, k.1), k.2)) (ih s z.2)
      rw [locate]
      cases e : locate p s <;> rw [e] at h <;> exact h
    | right s =>
      have h := congrArg (fun k : _ × _ => (k.1, (z.1, k.2))) (ih s z.2)
      rw [locate]
      cases e : locate p s <;> rw [e] at h <;> exact h
    | both s =>
      have h := congrArg (fun k : _ × _ => ((z.1, k.1), (z.1, k.2))) (ih s z.2)
      rw [locate]
      cases e : locate p s <;> rw [e] at h <;> exact h

private def push : {W Z : List L} → Perm W Z → {X Y : List L} → Cover X Y W →
    Bag.Normal Cover X Y Z
  | _, _, .nil, _, _, .nil => ⟨[], [], .nil, .nil, .nil⟩
  | _, _, .cons i p, _, _, w =>
    match locate i w with
    | .left t s =>
      let n := push p s
      ⟨_, _, Perm.insert t n.px, n.py, .left n.w⟩
    | .right u s =>
      let n := push p s
      ⟨_, _, n.px, Perm.insert u n.py, .right n.w⟩
    | .both t u s =>
      let n := push p s
      ⟨_, _, Perm.insert t n.px, Perm.insert u n.py, .both n.w⟩

private theorem push_sound (p : Perm W Z) (w : Cover X Y W) (z : All F W) :
    let n := push p w
    let t := n.w.split (p.apply z)
    (n.px.apply t.1, n.py.apply t.2) = w.split z := by
  induction p generalizing X Y with
  | nil => cases w; rfl
  | cons i p ih =>
    refine Eq.trans ?_ (locate_route i w z)
    dsimp only [push, Perm.apply]
    cases locate i w with
    | left t s =>
      let a := (i.take z).1
      let b := (i.take z).2
      let n := push p s
      let v := n.w.split (p.apply b)
      exact (pairEq (Perm.apply_insert t n.px a v.1) rfl).trans
        (congrArg (fun k : _ × _ => (t.put a k.1, k.2)) (ih s b))
    | right u s =>
      let a := (i.take z).1
      let b := (i.take z).2
      let n := push p s
      let v := n.w.split (p.apply b)
      exact (pairEq rfl (Perm.apply_insert u n.py a v.2)).trans
        (congrArg (fun k : _ × _ => (k.1, u.put a k.2)) (ih s b))
    | both t u s =>
      let a := (i.take z).1
      let b := (i.take z).2
      let n := push p s
      let v := n.w.split (p.apply b)
      exact (pairEq (Perm.apply_insert t n.px a v.1) (Perm.apply_insert u n.py a v.2)).trans
        (congrArg (fun k : _ × _ => (t.put a k.1, u.put a k.2)) (ih s b))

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
      dsimp only [normalize]
      rw [Perm.apply_trans, Perm.apply_trans]
      rw [Perm.inv_apply] at k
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
