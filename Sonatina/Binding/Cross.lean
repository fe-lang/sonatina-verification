import Sonatina.Binding.Bag

/-!
# Cross-splitting label occurrences

A. J. Rouvoet, *Correct by Construction Language Implementations* (TU Delft,
2021), §5.5, Figs. 5.11–5.14. A cover and a disjoint split on the same bag
induce four intersections. Conversely, a compatible grid determines a bag.
Both constructions preserve the values at every occurrence in a dependent
environment, including repeated labels of equal type.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v

namespace Sonatina.Binding

open Prelude

variable {L : Type u} {F : L → Type v} {a b c d z : List L}

/-- Disjoint rows and overlapping columns of the four intersections. -/
structure Grid {L : Type u} (a b c d : List L) where
  ac : List L
  ad : List L
  bc : List L
  bd : List L
  top : BagSplit ac ad a
  bottom : BagSplit bc bd b
  left : BagCover ac bc c
  right : BagCover ad bd d

private structure Rows {L : Type u} (a b c d : List L) where
  ac : List L
  ad : List L
  bc : List L
  bd : List L
  top : Split ac ad a
  bottom : Split bc bd b
  left : Cover ac bc c
  right : Cover ad bd d

private def intersect : {a b c d z : List L} → Cover a b z → Split c d z → Rows a b c d
  | _, _, _, _, _, .nil, .nil => ⟨[], [], [], [], .nil, .nil, .nil, .nil⟩
  | _, _, _, _, _, .left u, .left s =>
    let r := intersect u s
    ⟨_ :: r.ac, r.ad, r.bc, r.bd, .left r.top, r.bottom, .left r.left, r.right⟩
  | _, _, _, _, _, .left u, .right s =>
    let r := intersect u s
    ⟨r.ac, _ :: r.ad, r.bc, r.bd, .right r.top, r.bottom, r.left, .left r.right⟩
  | _, _, _, _, _, .right u, .left s =>
    let r := intersect u s
    ⟨r.ac, r.ad, _ :: r.bc, r.bd, r.top, .left r.bottom, .right r.left, r.right⟩
  | _, _, _, _, _, .right u, .right s =>
    let r := intersect u s
    ⟨r.ac, r.ad, r.bc, _ :: r.bd, r.top, .right r.bottom, r.left, .right r.right⟩
  | _, _, _, _, _, .both u, .left s =>
    let r := intersect u s
    ⟨_ :: r.ac, r.ad, _ :: r.bc, r.bd, .left r.top, .left r.bottom, .both r.left, r.right⟩
  | _, _, _, _, _, .both u, .right s =>
    let r := intersect u s
    ⟨r.ac, _ :: r.ad, r.bc, _ :: r.bd, .right r.top, .right r.bottom, r.left, .both r.right⟩

private theorem intersect_routes : {a b c d z : List L} →
    (u : Cover a b z) → (s : Split c d z) → (ρ : All F z) →
    let r := intersect u s
    let x := r.top.partition (u.split ρ).1
    let y := r.bottom.partition (u.split ρ).2
    r.left.split (s.partition ρ).1 = (x.1, y.1) ∧
    r.right.split (s.partition ρ).2 = (x.2, y.2)
  | _, _, _, _, _, .nil, .nil, _ => ⟨rfl, rfl⟩
  | _, _, _, _, _, .left u, .left s, ρ =>
    let h := intersect_routes u s ρ.2
    ⟨congrArg (fun p : _ × _ => ((ρ.1, p.1), p.2)) h.1, h.2⟩
  | _, _, _, _, _, .left u, .right s, ρ =>
    let h := intersect_routes u s ρ.2
    ⟨h.1, congrArg (fun p : _ × _ => ((ρ.1, p.1), p.2)) h.2⟩
  | _, _, _, _, _, .right u, .left s, ρ =>
    let h := intersect_routes u s ρ.2
    ⟨congrArg (fun p : _ × _ => (p.1, ρ.1, p.2)) h.1, h.2⟩
  | _, _, _, _, _, .right u, .right s, ρ =>
    let h := intersect_routes u s ρ.2
    ⟨h.1, congrArg (fun p : _ × _ => (p.1, ρ.1, p.2)) h.2⟩
  | _, _, _, _, _, .both u, .left s, ρ =>
    let h := intersect_routes u s ρ.2
    ⟨congrArg (fun p : _ × _ => ((ρ.1, p.1), ρ.1, p.2)) h.1, h.2⟩
  | _, _, _, _, _, .both u, .right s, ρ =>
    let h := intersect_routes u s ρ.2
    ⟨h.1, congrArg (fun p : _ × _ => ((ρ.1, p.1), ρ.1, p.2)) h.2⟩

/-- Intersect after aligning the common bag. Transport only the four external
sides of the grid, leaving the internal occurrences in their aligned order. -/
def crossSplit (u : BagCover a b z) (s : BagSplit c d z) : Grid a b c d :=
  let cols := u.normalize
  let rows := s.normalize
  let r := intersect cols.w rows.w
  ⟨r.ac, r.ad, r.bc, r.bd,
    .mk (.refl _) (.refl _) cols.px r.top,
    .mk (.refl _) (.refl _) cols.py r.bottom,
    .mk (.refl _) (.refl _) rows.px r.left,
    .mk (.refl _) (.refl _) rows.py r.right⟩

/-- The row partition and column cover agree pointwise on the four
intersections. Shared positions receive exactly the same value. -/
theorem crossSplit_matches (u : BagCover a b z) (s : BagSplit c d z)
    {xa : All F a} {xb : All F b} {xc : All F c} {xd : All F d} {xz : All F z}
    (hu : u.Matches xa xb xz) (hs : s.Matches xc xd xz) :
    let g := crossSplit u s
    ∃ xac xad xbc xbd, g.top.Matches xac xad xa ∧ g.bottom.Matches xbc xbd xb ∧
      g.left.Matches xac xbc xc ∧ g.right.Matches xad xbd xd := by
  let r := intersect u.normalize.w s.normalize.w
  let x := r.top.partition (u.normalize.px.inv.apply xa)
  let y := r.bottom.partition (u.normalize.py.inv.apply xb)
  have h := intersect_routes u.normalize.w s.normalize.w xz
  dsimp only at h
  rw [BagCover.normalize_matches u hu, BagSplit.normalize_matches s hs] at h
  refine ⟨x.1, x.2, y.1, y.2, ?_, ?_, ?_, ?_⟩
  · have p := BagSplit.mk_matches (.refl _) (.refl _) u.normalize.px r.top
      (show r.top.partition (u.normalize.px.inv.apply xa) = (x.1, x.2) from rfl)
    rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_inv_right] at p
    exact p
  · have p := BagSplit.mk_matches (.refl _) (.refl _) u.normalize.py r.bottom
      (show r.bottom.partition (u.normalize.py.inv.apply xb) = (y.1, y.2) from rfl)
    rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_inv_right] at p
    exact p
  · have p := BagCover.mk_matches (.refl _) (.refl _) s.normalize.px r.left h.1
    rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_inv_right] at p
    exact p
  · have p := BagCover.mk_matches (.refl _) (.refl _) s.normalize.py r.right h.2
    rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_inv_right] at p
    exact p

/-! For the inverse construction place the left column before the right.
Only the row orders need transport. A split records precisely the shuffle
that restores each row, even when every type is the same. -/

private def cat : {a b : List L} → All F a → All F b → All F (a ++ b)
  | [], _, _, y => y
  | _ :: _, _, x, y => (x.1, cat x.2 y)

private def concat : (a b : List L) → Split a b (a ++ b)
  | [], b => Split.allRight b
  | _ :: a, b => .left (concat a b)

private theorem concat_cat : {a b : List L} → (x : All F a) → (y : All F b) →
    (concat a b).partition (cat x y) = (x, y)
  | [], _, _, y => Split.partitionAllRight y
  | _ :: _, _, x, y => congrArg (fun p : _ × _ => ((x.1, p.1), p.2)) (concat_cat x.2 y)

private def concatCover {u v w : List L} (r : Cover u v w) :
    {a b c : List L} → Cover a b c → Cover (a ++ u) (b ++ v) (c ++ w)
  | _, _, _, .nil => r
  | _, _, _, .left s => .left (concatCover r s)
  | _, _, _, .right s => .right (concatCover r s)
  | _, _, _, .both s => .both (concatCover r s)

private theorem concatCover_cat {u v w : List L} (r : Cover u v w) (y : All F w) :
    {a b c : List L} → (s : Cover a b c) → (x : All F c) →
    (concatCover r s).split (cat x y) =
      (cat (s.split x).1 (r.split y).1, cat (s.split x).2 (r.split y).2)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left s, x =>
    congrArg (fun p : _ × _ => ((x.1, p.1), p.2)) (concatCover_cat r y s x.2)
  | _, _, _, .right s, x =>
    congrArg (fun p : _ × _ => (p.1, x.1, p.2)) (concatCover_cat r y s x.2)
  | _, _, _, .both s, x =>
    congrArg (fun p : _ × _ => ((x.1, p.1), x.1, p.2)) (concatCover_cat r y s x.2)

private def suffixPerm (p : Perm c d) : (a : List L) → Perm (a ++ c) (a ++ d)
  | [] => p
  | _ :: a => .skip (suffixPerm p a)

private theorem suffixPerm_cat (p : Perm c d) : {a : List L} →
    (x : All F a) → (y : All F c) → (suffixPerm p a).apply (cat x y) = cat x (p.apply y)
  | [], _, _ => rfl
  | _ :: _, x, y => congrArg (x.1, ·) (suffixPerm_cat p x.2 y)

private def prefixPerm (c : List L) : {a b : List L} → Perm a b → Perm (a ++ c) (b ++ c)
  | _, _, .nil => .refl c
  | _, _, .skip p => .skip (prefixPerm c p)
  | _, _, .swap => .swap
  | _, _, .trans p q => .trans (prefixPerm c p) (prefixPerm c q)

private theorem prefixPerm_cat (y : All F c) : {a b : List L} →
    (p : Perm a b) → (x : All F a) → (prefixPerm c p).apply (cat x y) = cat (p.apply x) y
  | _, _, .nil, _ => Perm.apply_refl y
  | _, _, .skip p, x => congrArg (x.1, ·) (prefixPerm_cat y p x.2)
  | _, _, .swap, _ => rfl
  | _, _, .trans p q, x => by
    rw [prefixPerm, Perm.apply_trans, prefixPerm_cat y p, prefixPerm_cat y q]; rfl

private def concatPerm (p : Perm a b) (q : Perm c d) : Perm (a ++ c) (b ++ d) :=
  .trans (prefixPerm c p) (suffixPerm q b)

private theorem concatPerm_cat (p : Perm a b) (q : Perm c d) (x : All F a) (y : All F c) :
    (concatPerm p q).apply (cat x y) = cat (p.apply x) (q.apply y) := by
  rw [concatPerm, Perm.apply_trans, prefixPerm_cat, suffixPerm_cat]

private def move (i : L) (b : List L) :
    (x : L) → (a : List L) → Perm (x :: (a ++ (i :: b))) (i :: x :: (a ++ b))
  | _, [] => .swap
  | _, x :: a => .trans (.skip (move i b x a)) .swap

private theorem move_cat {i : L} (v : F i) (y : All F b) :
    {x : L} → {a : List L} → (w : F x) → (t : All F a) →
    (move i b x a).apply (All.cons w (cat t (All.cons v y))) = (v, w, cat t y)
  | _, [], _, _ => rfl
  | _, _ :: _, w, t =>
    congrArg (fun p : _ × _ => (p.1, w, p.2)) (move_cat v y t.1 t.2)

/-- Each right occurrence crosses exactly the left occurrences still pending.
A right-only tail therefore needs no swaps. -/
private def shuffle : {a b c : List L} → Split a b c → Perm (a ++ b) c
  | _, _, _, .nil => .nil
  | _, _, _, .left s => .skip (shuffle s)
  | [], _, _, .right s => .skip (shuffle s)
  | x :: a, i :: b, _, .right s => .trans (move i b x a) (.skip (shuffle s))

private theorem shuffle_cat : {a b c : List L} → (s : Split a b c) → (z : All F c) →
    (shuffle s).apply (cat (s.partition z).1 (s.partition z).2) = z
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left s, z => congrArg (z.1, ·) (shuffle_cat s z.2)
  | [], _, _, .right s, z => congrArg (z.1, ·) (shuffle_cat s z.2)
  | x :: a, i :: b, _, .right s, z => by
    let p := s.partition z.2
    let h := move_cat z.1 p.2 p.1.1 p.1.2
    exact (congrArg (Perm.skip (x := i) (shuffle s)).apply h).trans
      (congrArg (z.1, ·) (shuffle_cat s z.2))

private def row : BagSplit a b c → Perm (a ++ b) c
  | .mk p q r w => .trans (concatPerm p.inv q.inv) (.trans (shuffle w) r)

private theorem row_cat (s : BagSplit a b c) {x : All F a} {y : All F b} {t : All F c}
    (h : s.Matches x y t) : (row s).apply (cat x y) = t := by
  unfold BagSplit.Matches at h
  have hx : (s.partition t).1 = x := congrArg Prod.fst h
  have hy : (s.partition t).2 = y := congrArg Prod.snd h
  rw [← hx, ← hy]
  cases s with
  | mk p q r w =>
    dsimp only [BagSplit.partition, row, Perm.apply_trans]
    rw [concatPerm_cat, Perm.apply_inv_left, Perm.apply_inv_left, shuffle_cat, Perm.apply_inv_right]

/-- Place disjoint columns in sequence, restoring the supplied order of
both rows via their binding witnesses. -/
def crossSplitInv (g : Grid a b c d) : (z : List L) × BagCover a b z × BagSplit c d z :=
  let l := g.left.normalize
  let r := g.right.normalize
  ⟨c ++ d, .mk ((concatPerm l.px r.px).trans (row g.top))
    ((concatPerm l.py r.py).trans (row g.bottom)) (.refl _) (concatCover r.w l.w),
    .ordered (concat c d)⟩

/-- Values already satisfying the four sides extend to an environment for
the computed common bag. Splitting it recovers the supplied environments. -/
theorem crossSplitInv_matches (g : Grid a b c d)
    {xa : All F a} {xb : All F b} {xc : All F c} {xd : All F d}
    {xac : All F g.ac} {xad : All F g.ad} {xbc : All F g.bc} {xbd : All F g.bd}
    (ht : g.top.Matches xac xad xa) (hb : g.bottom.Matches xbc xbd xb)
    (hl : g.left.Matches xac xbc xc) (hr : g.right.Matches xad xbd xd) :
    ∃ xz, (crossSplitInv g).2.1.Matches xa xb xz ∧
      (crossSplitInv g).2.2.Matches xc xd xz := by
  let l := g.left.normalize
  let r := g.right.normalize
  have h := concatCover_cat r.w xd l.w xc
  rw [BagCover.normalize_matches g.left hl, BagCover.normalize_matches g.right hr] at h
  have u := BagCover.mk_matches ((concatPerm l.px r.px).trans (row g.top))
    ((concatPerm l.py r.py).trans (row g.bottom)) (.refl _) _ h
  dsimp only [Perm.apply_trans] at u
  rw [concatPerm_cat, concatPerm_cat, Perm.apply_inv_right, Perm.apply_inv_right,
    Perm.apply_inv_right, Perm.apply_inv_right, row_cat g.top ht, row_cat g.bottom hb,
    Perm.apply_refl] at u
  exact ⟨cat xc xd, u, BagSplit.ordered_matches _ (concat_cat xc xd)⟩

end Sonatina.Binding
