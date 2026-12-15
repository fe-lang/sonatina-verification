import Sonatina.Binding.Cross

/-!
# Reconstructing splits from indexed regions

All occurrence permutations preserve the chosen destination. A boundary
keeps its existing enumeration. Internal contexts can use destination order.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {A B C D : List S} {x : S} {k : Bool} {a b c : Region D}

def Embedding.region (f : Embedding A D) : Region D := ⟨fun i => Fiber f.put i, f.find⟩

structure Represents (a : Region D) (A : List S) where
  emb : Embedding A D
  sound : {x : S} → (i : Elem x A) → a.has (emb.put i)
  full : {x : S} → (j : Elem x D) → a.has j → Fiber emb.put j

def Embedding.rep (f : Embedding A D) : Represents f.region A :=
  ⟨f, fun i => ⟨i, .refl⟩, fun _ h => h⟩

def Represents.number (r : Represents a A) (s : Represents a B) : Elem.Same A B :=
  fun _ => {
    to := fun i => (s.full _ (r.sound i)).1
    inv := fun j => (r.full _ (s.sound j)).1
    invTo := fun i => r.emb.mono ((r.full _ (s.sound (s.full _ (r.sound i)).1)).2.trans
      (s.full _ (r.sound i)).2)
    toInv := fun i => s.emb.mono ((s.full _ (r.sound (r.full _ (s.sound i)).1)).2.trans
      (r.full _ (s.sound i)).2) }

def Region.enumerate (a : Region D) : (A : List S) × Represents a A :=
  let w := Selection.build false D a.has (fun i => Refute (a.has i)) fun i =>
    match a.test i with
    | .yes h => .left h (fun n => n h)
    | .no n => .right n n
  ⟨w.xs, (BagSplit.ordered w.parts).lEmb, w.left, w.hitL⟩

/-- Each leg has the same destination before and after the merge. -/
structure Respects (w : BagSplit k A B C)
    (l : Embedding A D) (r : Embedding B D) (z : Embedding C D) where
  left : {x : S} → (i : Elem x A) → z.put (w.fromLeft i) ≡ l.put i
  right : {x : S} → (i : Elem x B) → z.put (w.fromRight i) ≡ r.put i

namespace Merge

def choose (m : Merge k a b c) (i : Elem x D) (h : c.has i) :
    Origin (a.has i) (b.has i) k :=
  match a.test i, b.test i with
  | .yes p, .yes q => Identity.transport (Origin (a.has i) (b.has i))
      (m.overlap p q).symm (.both p q)
  | .yes p, .no q => .left p q
  | .no p, .yes q => .right p q
  | .no p, .no q => (Sum.elim p q (m.cover h)).elim

def realize (m : Merge k a b c) (l : Represents a A) (r : Represents b B)
    (z : Represents c C) :
    (w : BagSplit k A B C) × Respects w l.emb r.emb z.emb :=
  let w := Selection.build k C (fun i => a.has (z.emb.put i)) (fun i => b.has (z.emb.put i))
    (fun i => m.choose _ (z.sound i))
  let left : Represents a w.xs :=
    { emb := (BagSplit.ordered w.parts).lEmb.trans z.emb
      sound := w.left
      full := fun j h =>
        let v := z.full j (m.left h)
        let y := w.hitL v.1 (Identity.transport a.has v.2.symm h)
        ⟨y.1, (Identity.cong z.emb.put y.2).trans v.2⟩ }
  let right : Represents b w.ys :=
    { emb := (BagSplit.ordered w.parts).rEmb.trans z.emb
      sound := w.right
      full := fun j h =>
        let v := z.full j (m.right h)
        let y := w.hitR v.1 (Identity.transport b.has v.2.symm h)
        ⟨y.1, (Identity.cong z.emb.put y.2).trans v.2⟩ }
  ⟨⟨left.number l, right.number r, .refl _, w.parts⟩,
    fun i => (left.full _ (l.sound i)).2, fun i => (right.full _ (r.sound i)).2⟩

end Merge

namespace Embedding

def Apart (l : Embedding A D) (r : Embedding B D) :=
  {x : S} → (i : Elem x A) → (j : Elem x B) → l.put i ≡ r.put j → Empty

variable {E F : List S} {l : Embedding A D} {r : Embedding B D}

def Apart.flip (h : Apart l r) : Apart r l := fun i j e => h j i e.symm

def Apart.sub (h : Apart l r) (p : Embedding E A) (q : Embedding F B) :
    Apart (p.trans l) (q.trans r) := fun i j => h (p.put i) (q.put j)

def Apart.regions (h : Apart l r) {i : Elem x D} (p : l.region.has i) (q : r.region.has i) :
    Empty := h p.1 q.1 (p.2.trans q.2.symm)

end Embedding

namespace BagSplit

def exclusive (w : BagSplit false A B C) : w.lEmb.Apart w.rEmb :=
  fun _ _ h => w.apart h

def up (w : BagSplit false A B C) (l : Embedding A D) (r : Embedding B D)
    (sep : l.Apart r) : (z : Embedding C D) × Respects w l r z :=
  let f : MapTo C D := fun i => Sum.elim l.put r.put (w.classify i)
  let hl : {x : S} → (i : Elem x A) → f (w.fromLeft i) ≡ l.put i :=
    fun i => Identity.cong (Sum.elim l.put r.put) (w.classL i)
  let hr : {x : S} → (i : Elem x B) → f (w.fromRight i) ≡ r.put i :=
    fun i => Identity.cong (Sum.elim l.put r.put) (w.classR i)
  let mono : {x : S} → {i j : Elem x C} → f i ≡ f j → i ≡ j :=
    fun {_ i j} eq =>
      match w.covers i, w.covers j with
      | .inl ⟨u,p⟩, .inl ⟨v,q⟩ =>
        let e := ((Identity.cong f p).trans eq).trans (Identity.cong f q).symm
        p.symm.trans ((Identity.cong w.fromLeft
          (l.mono ((hl u).symm.trans (e.trans (hl v))))).trans q)
      | .inr ⟨u,p⟩, .inr ⟨v,q⟩ =>
        let e := ((Identity.cong f p).trans eq).trans (Identity.cong f q).symm
        p.symm.trans ((Identity.cong w.fromRight
          (r.mono ((hr u).symm.trans (e.trans (hr v))))).trans q)
      | .inl ⟨u,p⟩, .inr ⟨v,q⟩ =>
        let e := ((Identity.cong f p).trans eq).trans (Identity.cong f q).symm
        (sep u v ((hl u).symm.trans (e.trans (hr v)))).elim
      | .inr ⟨u,p⟩, .inl ⟨v,q⟩ =>
        let e := ((Identity.cong f q).trans eq.symm).trans (Identity.cong f p).symm
        (sep v u ((hl v).symm.trans (e.trans (hr u)))).elim
  let find : {x : S} → (j : Elem x D) → Dec (Fiber f j) := fun j =>
    match l.find j with
    | .yes h => .yes ⟨w.fromLeft h.1, (hl h.1).trans h.2⟩
    | .no p =>
      match r.find j with
      | .yes h => .yes ⟨w.fromRight h.1, (hr h.1).trans h.2⟩
      | .no q => .no fun h =>
        match w.covers h.1 with
        | .inl v => p ⟨v.1, (hl v.1).symm.trans ((Identity.cong f v.2).trans h.2)⟩
        | .inr v => q ⟨v.1, (hr v.1).symm.trans ((Identity.cong f v.2).trans h.2)⟩
  ⟨⟨f, mono, find⟩, hl, hr⟩

end BagSplit

namespace Respects

variable {l : Embedding A D} {r : Embedding B D} {z : Embedding C D}

def down (w : BagSplit k A B C) (z : Embedding C D) :
    Respects w (w.lEmb.trans z) (w.rEmb.trans z) z :=
  ⟨fun _ => .refl, fun _ => .refl⟩

def collision : {k : Bool} → (w : BagSplit k A B C) → Respects w l r z →
    (i : Elem x A) → (j : Elem x B) → l.put i ≡ r.put j → k ≡ true
  | true, _, _, _, _, _ => .refl
  | false, w, h, i, j, eq =>
    (w.apart (z.mono ((h.left i).trans (eq.trans (h.right j).symm)))).elim

def merge {w : BagSplit k A B C} (h : Respects w l r z) :
    Merge k l.region r.region z.region where
  left p := ⟨w.fromLeft p.1, (h.left p.1).trans p.2⟩
  right p := ⟨w.fromRight p.1, (h.right p.1).trans p.2⟩
  cover p :=
    match w.covers p.1 with
    | .inl q => .inl ⟨q.1, (h.left q.1).symm.trans ((Identity.cong z.put q.2).trans p.2)⟩
    | .inr q => .inr ⟨q.1, (h.right q.1).symm.trans ((Identity.cong z.put q.2).trans p.2)⟩
  overlap p q := collision w h p.1 q.1 (p.2.trans q.2.symm)

end Respects

end Sonatina.Binding
