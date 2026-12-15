import Sonatina.Binding.Selection

/-!
# Cross-splitting typed occurrence sets

A set ranges over a fixed list of destinations. A membership witness can
carry the original occurrence and its path. Rouvoet, Correct by Construction
Language Implementations, TU Delft, 2021, §5.5, Figures 5.11–5.14.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {D : List S} {x : S} {k : Bool}

structure Region (D : List S) where
  has : Test D
  test : {x : S} → (i : Elem x D) → Dec (has i)

namespace Region

def union (a b : Region D) : Region D where
  has i := a.has i ⊕ b.has i
  test i :=
    match a.test i with
    | .yes h => .yes (.inl h)
    | .no f =>
      match b.test i with
      | .yes h => .yes (.inr h)
      | .no g => .no (Sum.elim f g)

def inter (a b : Region D) : Region D where
  has i := a.has i × b.has i
  test i := (a.test i).product (b.test i)

end Region

structure Merge (k : Bool) (a b c : Region D) where
  left : {x : S} → {i : Elem x D} → a.has i → c.has i
  right : {x : S} → {i : Elem x D} → b.has i → c.has i
  cover : {x : S} → {i : Elem x D} → c.has i → a.has i ⊕ b.has i
  overlap : {x : S} → {i : Elem x D} → a.has i → b.has i → k ≡ true

namespace Merge

variable {a b c d z ab : Region D}

def swap (m : Merge k a b c) : Merge k b a c :=
  ⟨m.right, m.left, fun h => Sum.elim Sum.inr Sum.inl (m.cover h),
    fun i j => m.overlap j i⟩

def apart (m : Merge false a b c) {i : Elem x D} (p : a.has i) (q : b.has i) : Empty :=
  Identity.transport (fun b => Bool.rec (motive := fun _ => Type) Unit Empty b) (m.overlap p q) ()

def assoc (m : Merge k a b ab) (n : Merge k ab c z) :
    Merge k a (b.union c) z × Merge k b c (b.union c) :=
  ⟨⟨fun p => n.left (m.left p),
      fun h => Sum.elim (fun q => n.left (m.right q)) n.right h,
      fun h => Sum.elim (fun v => Sum.map id Sum.inl (m.cover v))
        (fun r => .inr (.inr r)) (n.cover h),
      fun p h => Sum.elim (m.overlap p) (n.overlap (m.left p)) h⟩,
   ⟨Sum.inl, Sum.inr, id, fun q r => n.overlap (m.right q) r⟩⟩

/-- Split each row disjointly and allow overlap down each column. -/
structure Grid (a b c d ac ad bc bd : Region D) where
  rowA : Merge false ac ad a
  rowB : Merge false bc bd b
  colC : Merge true ac bc c
  colD : Merge true ad bd d

def cross (rows : Merge true a b z) (cols : Merge false c d z) :
    Grid a b c d (a.inter c) (a.inter d) (b.inter c) (b.inter d) where
  rowA := ⟨Prod.fst, Prod.fst, fun p =>
    Sum.map (Prod.mk p) (Prod.mk p) (cols.cover (rows.left p)),
    fun p q => cols.overlap p.2 q.2⟩
  rowB := ⟨Prod.fst, Prod.fst, fun p =>
    Sum.map (Prod.mk p) (Prod.mk p) (cols.cover (rows.right p)),
    fun p q => cols.overlap p.2 q.2⟩
  colC := ⟨Prod.snd, Prod.snd, fun p =>
    Sum.map (fun v => (v,p)) (fun v => (v,p)) (rows.cover (cols.left p)),
    fun _ _ => .refl⟩
  colD := ⟨Prod.snd, Prod.snd, fun p =>
    Sum.map (fun v => (v,p)) (fun v => (v,p)) (rows.cover (cols.right p)),
    fun _ _ => .refl⟩

/-- Inverse cross-split needs disjointness of the two columns in the
ambient destination list. The row conditions alone do not separate them. -/
def Grid.join {ac ad bc bd : Region D} (g : Grid a b c d ac ad bc bd)
    (sep : {x : S} → {i : Elem x D} → c.has i → d.has i → Empty) :
    Merge true a b (c.union d) × Merge false c d (c.union d) :=
  ⟨⟨fun h => Sum.map g.colC.left g.colD.left (g.rowA.cover h),
      fun h => Sum.map g.colC.right g.colD.right (g.rowB.cover h),
      fun h => Sum.elim
        (fun p => Sum.map g.rowA.left g.rowB.left (g.colC.cover p))
        (fun p => Sum.map g.rowA.right g.rowB.right (g.colD.cover p)) h,
      fun _ _ => .refl⟩,
    ⟨Sum.inl, Sum.inr, id, fun p q => (sep p q).elim⟩⟩

end Merge

end Sonatina.Binding
