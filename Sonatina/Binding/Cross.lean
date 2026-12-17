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
    let x := r.top.split (u.split ρ).1
    let y := r.bottom.split (u.split ρ).2
    r.left.split (s.split ρ).1 = (x.1, y.1) ∧
    r.right.split (s.split ρ).2 = (x.2, y.2)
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
  let x := r.top.split (u.normalize.px.inv.apply xa)
  let y := r.bottom.split (u.normalize.py.inv.apply xb)
  have h := intersect_routes u.normalize.w s.normalize.w xz
  dsimp only at h
  rw [Bag.normalize_matches u hu, Bag.normalize_matches s hs] at h
  refine ⟨x.1, x.2, y.1, y.2, ?_, ?_, ?_, ?_⟩
  · have p := Bag.mk_matches (.refl _) (.refl _) u.normalize.px r.top
      (show r.top.split (u.normalize.px.inv.apply xa) = (x.1, x.2) from rfl)
    rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_inv_right] at p
    exact p
  · have p := Bag.mk_matches (.refl _) (.refl _) u.normalize.py r.bottom
      (show r.bottom.split (u.normalize.py.inv.apply xb) = (y.1, y.2) from rfl)
    rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_inv_right] at p
    exact p
  · have p := Bag.mk_matches (.refl _) (.refl _) s.normalize.px r.left h.1
    rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_inv_right] at p
    exact p
  · have p := Bag.mk_matches (.refl _) (.refl _) s.normalize.py r.right h.2
    rw [Perm.apply_refl, Perm.apply_refl, Perm.apply_inv_right] at p
    exact p

/-! For the inverse construction place the left column before the right.
Only the row orders need transport. A split records precisely the shuffle
that restores each row, even when every type is the same. -/

private def concat : (a b : List L) → Split a b (a ++ b)
  | [], b => Split.allRight b
  | _ :: a, b => .left (concat a b)

private theorem concat_append : {a b : List L} → (x : All F a) → (y : All F b) →
    (concat a b).split (All.append x y) = (x, y)
  | [], _, _, y => Split.partitionAllRight y
  | _ :: _, _, x, y => congrArg (fun p : _ × _ => ((x.1, p.1), p.2)) (concat_append x.2 y)

private def concatCover {u v w : List L} (r : Cover u v w) :
    {a b c : List L} → Cover a b c → Cover (a ++ u) (b ++ v) (c ++ w)
  | _, _, _, .nil => r
  | _, _, _, .left s => .left (concatCover r s)
  | _, _, _, .right s => .right (concatCover r s)
  | _, _, _, .both s => .both (concatCover r s)

private theorem concatCover_append {u v w : List L} (r : Cover u v w) (y : All F w) :
    {a b c : List L} → (s : Cover a b c) → (x : All F c) →
    (concatCover r s).split (All.append x y) =
      (All.append (s.split x).1 (r.split y).1, All.append (s.split x).2 (r.split y).2)
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left s, x =>
    congrArg (fun p : _ × _ => ((x.1, p.1), p.2)) (concatCover_append r y s x.2)
  | _, _, _, .right s, x =>
    congrArg (fun p : _ × _ => (p.1, x.1, p.2)) (concatCover_append r y s x.2)
  | _, _, _, .both s, x =>
    congrArg (fun p : _ × _ => ((x.1, p.1), x.1, p.2)) (concatCover_append r y s x.2)

private def prefixPick {x : L} (c : List L) :
    {a b : List L} → Pick x a b → Pick x (a ++ c) (b ++ c)
  | _, _, .here => .here
  | _, _, .there t => .there (prefixPick c t)

private theorem prefixPick_append {x : L} (y : All F c) :
    {a b : List L} → (t : Pick x a b) → (w : All F a) →
    (prefixPick c t).take (All.append w y) = ((t.take w).1, All.append (t.take w).2 y)
  | _, _, .here, _ => rfl
  | _, _, .there t, w =>
    congrArg (fun p : _ × _ => (p.1, w.1, p.2)) (prefixPick_append y t w.2)

private def concatPerm : {a b : List L} → Perm a b → Perm c d → Perm (a ++ c) (b ++ d)
  | _, _, .nil, q => q
  | _, _, .cons t p, q => .cons (prefixPick c t) (concatPerm p q)

private theorem concatPerm_append : {a b : List L} → (p : Perm a b) → (q : Perm c d) →
    (x : All F a) → (y : All F c) → (concatPerm p q).apply (All.append x y) = All.append (p.apply x) (q.apply y)
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons t p, q, x, y =>
    (congrArg (fun k : _ × _ => (k.1, (concatPerm p q).apply k.2))
      (prefixPick_append y t x)).trans (congrArg ((t.take x).1, ·) (concatPerm_append p q (t.take x).2 y))

private def afterPrefix (i : L) (b : List L) :
    (a : List L) → Pick i (a ++ (i :: b)) (a ++ b)
  | [] => .here
  | _ :: a => .there (afterPrefix i b a)

private theorem afterPrefix_append {i : L} (v : F i) (y : All F b) :
    {a : List L} → (x : All F a) →
    (afterPrefix i b a).take (All.append x (All.cons v y)) = (v, All.append x y)
  | [], _ => rfl
  | _ :: _, x =>
    congrArg (fun k : _ × _ => (k.1, x.1, k.2)) (afterPrefix_append v y x.2)

/-- Each right occurrence skips the pending left occurrences. -/
private def shuffle : {a b c : List L} → Split a b c → Perm (a ++ b) c
  | _, _, _, .nil => .nil
  | _, _, _, .left s => .skip (shuffle s)
  | a, i :: b, _, .right s => .cons (afterPrefix i b a) (shuffle s)

private theorem shuffle_append : {a b c : List L} → (s : Split a b c) → (z : All F c) →
    (shuffle s).apply (All.append (s.split z).1 (s.split z).2) = z
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left s, z => congrArg (z.1, ·) (shuffle_append s z.2)
  | _, _, _, .right s, z =>
    let p := s.split z.2
    (congrArg (fun k : _ × _ => (k.1, (shuffle s).apply k.2))
      (afterPrefix_append z.1 p.2 p.1)).trans (congrArg (z.1, ·) (shuffle_append s z.2))

private def row : BagSplit a b c → Perm (a ++ b) c
  | .mk p q r w => .trans (concatPerm p.inv q.inv) (.trans (shuffle w) r)

private theorem row_append (s : BagSplit a b c) {x : All F a} {y : All F b} {t : All F c}
    (h : s.Matches x y t) : (row s).apply (All.append x y) = t := by
  unfold Bag.Matches at h
  have hx : (s.split t).1 = x := congrArg Prod.fst h
  have hy : (s.split t).2 = y := congrArg Prod.snd h
  rw [← hx, ← hy]
  cases s with
  | mk p q r w =>
    dsimp only [Bag.split, row]
    rw [Perm.apply_trans, Perm.apply_trans]
    rw [concatPerm_append, Perm.apply_inv_left, Perm.apply_inv_left, shuffle_append, Perm.applyInv_right]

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
  have h := concatCover_append r.w xd l.w xc
  rw [Bag.normalize_matches g.left hl, Bag.normalize_matches g.right hr] at h
  have u := Bag.mk_matches ((concatPerm l.px r.px).trans (row g.top))
    ((concatPerm l.py r.py).trans (row g.bottom)) (.refl _) _ h
  rw [Perm.apply_trans, Perm.apply_trans] at u
  rw [concatPerm_append, concatPerm_append, Perm.apply_inv_right, Perm.apply_inv_right,
    Perm.apply_inv_right, Perm.apply_inv_right, row_append g.top ht, row_append g.bottom hb,
    Perm.apply_refl] at u
  exact ⟨All.append xc xd, u, Bag.ordered_matches _ (concat_append xc xd)⟩

end Sonatina.Binding
