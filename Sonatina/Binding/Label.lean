import Sonatina.Binding.Cross

/-!
# Co-contextual label binding

See Rouvoet, *Correct by Construction Language Implementations* (TU Delft,
2021), §§5.4–5.5, Figs. 5.9–5.14. The interface records the occurrences
still open after composition. A binding consumes each reference exactly
once. An export may be shared and re-exported. Permutations name the
actual occurrences, including when two destinations have the same type.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v

namespace Sonatina.Binding

open Prelude

/-- Every exported binder still available and every reference still required. -/
structure LabelIntf (L : Type u) where
  exp : List L
  imp : List L

/-- Each bound reference uses one export. An export used in the binding may
also remain public via `Cover.both`. All unused exports must remain public. -/
inductive Binds {L : Type u} (E I E' I' : List L) : Type u where
  | mk {B : List L} : BagSplit I' B I → BagCover E' B E → Binds E I E' I'

/-- Bind in both directions, interleave residual exports disjointly and allow
residual imports to refer to a common destination. -/
inductive Comp {L : Type u} (A B C : LabelIntf L) : Type u where
  | mk {E₁ E₂ I₁ I₂ : List L} :
    Binds A.exp B.imp E₁ I₂ → Binds B.exp A.imp E₂ I₁ →
    BagSplit E₁ E₂ C.exp → BagCover I₁ I₂ C.imp → Comp A B C

variable {L : Type u} {F : L → Type v} {X Y Z : List L}

/-- Reindex the two lists independently. -/
abbrev LabelIntf.Eqv (A B : LabelIntf L) := Perm A.exp B.exp × Perm A.imp B.imp

def Binds.ordered {E I E' I' B : List L} (s : Split I' B I) (c : Cover E' B E) :
    Binds E I E' I' := .mk (.ordered s) (.ordered c)

/-- No references are discharged. -/
def Binds.pass {E I : List L} : Binds E I E I :=
  .ordered (Split.allRight I).flip (Cover.allRight E).flip

namespace Comp

variable {A B C : LabelIntf L} {h : L} {E I J : List L}

def ordered {E₁ E₂ I₁ I₂ : List L} (x : Binds A.exp B.imp E₁ I₂) (y : Binds B.exp A.imp E₂ I₁)
    (e : Split E₁ E₂ C.exp) (i : Cover I₁ I₂ C.imp) : Comp A B C :=
  .mk x y (.ordered e) (.ordered i)

def flip : Comp A B C → Comp B A C
  | .mk x y e i => .mk y x e.flip i.flip

/-- Combine the open ports without cross-binding. -/
def parallel (s : Split A.exp B.exp C.exp) (u : Cover A.imp B.imp C.imp) : Comp A B C :=
  .ordered .pass .pass s u

def emptyLeft : Comp ⟨[], []⟩ A A :=
  .parallel (Split.allRight A.exp) (Cover.allRight A.imp)

def emptyRight : Comp A ⟨[], []⟩ A := emptyLeft.flip

def label : Comp ⟨[h], []⟩ A ⟨h :: A.exp, A.imp⟩ :=
  .parallel (.left (Split.allRight _)) (Cover.allRight _)

/-- Select one import of the left fragment and hide the entry point that
satisfies it. The other imports may contract with the right fragment's. -/
def link {R : List L} (s : Split R [h] I) (u : Cover R J Z) :
    Comp ⟨[], I⟩ ⟨h :: E, J⟩ ⟨E, Z⟩ :=
  .ordered .pass (.ordered s (.right (Cover.allRight E).flip)) (Split.allRight E) u

def forward : Comp ⟨[], [h]⟩ ⟨h :: E, I⟩ ⟨E, I⟩ :=
  .link (.right .nil) (Cover.allRight I)

/-- Discharge a reference while keeping its binder available for other jumps. -/
def reexport : Comp ⟨[], [h]⟩ ⟨h :: E, I⟩ ⟨h :: E, I⟩ :=
  .ordered .pass (.ordered (.right .nil) (.both (Cover.allRight E).flip))
    (Split.allRight _) (Cover.allRight _)

def backward : Comp ⟨[h], []⟩ ⟨E, h :: I⟩ ⟨E, I⟩ :=
  .ordered (.ordered (.right (Split.allRight I).flip) (.right .nil)) .pass
    (Split.allRight E) (Cover.allRight I)

/-- Route both directions in one traversal of each binding witness. The
returned function retains the bound addresses while awaiting the outer
imports. No caller address is needed to publish the surviving binders. -/
def route (w : Comp A B C) (l : All F A.exp) (r : All F B.exp) :
    All F C.exp × (All F C.imp → All F A.imp × All F B.imp) :=
  match w with
  | .mk (.mk t x) (.mk s y) e u =>
    let a := x.split l
    let b := y.split r
    let boundLeft := b.2
    let boundRight := a.2
    (e.merge a.1 b.1, fun i =>
      let p := u.split i
      (s.merge p.1 boundLeft, t.merge p.2 boundRight))

/-- Project surviving binders and interleave them in the public order. -/
def exports (w : Comp A B C) (l : All F A.exp) (r : All F B.exp) : All F C.exp :=
  (w.route l r).1

/-- Send each child the destinations supplied by its sibling and by the caller. -/
def imports (w : Comp A B C) (l : All F A.exp) (r : All F B.exp) (i : All F C.imp) :
    All F A.imp × All F B.imp :=
  (w.route l r).2 i

/-- Every published address satisfies the invariant of the supplied binders. -/
theorem exports_ok (w : Comp A B C) (P : ∀ x, F x → Prop)
    (l : All F A.exp) (r : All F B.exp) (hl : AllHolds P l) (hr : AllHolds P r) :
    AllHolds P (w.exports l r) := by
  match w with
  | .mk (.mk _ x) (.mk _ y) e _ =>
    exact e.merge_ok P _ _ (x.split_ok P l hl).1 (y.split_ok P r hr).1

/-- Every resolved reference satisfies the common invariant, including
references discharged internally and those duplicated by contraction. -/
theorem imports_ok (w : Comp A B C) (P : ∀ x, F x → Prop)
    (l : All F A.exp) (r : All F B.exp) (i : All F C.imp)
    (hl : AllHolds P l) (hr : AllHolds P r) (hi : AllHolds P i) :
    AllHolds P (w.imports l r i).1 ∧ AllHolds P (w.imports l r i).2 := by
  match w with
  | .mk (.mk t x) (.mk s y) _ u =>
    have p := u.split_ok P i hi
    exact ⟨s.merge_ok P _ _ p.1 (y.split_ok P r hr).2,
           t.merge_ok P _ _ p.2 (x.split_ok P l hl).2⟩

/-- Reading the routed environments back through their splits recovers the
exact public and bound occurrences, even when all label types coincide. -/
theorem routes {E₁ E₂ I₁ I₂ X Y : List L}
    (t : BagSplit I₂ X B.imp) (x : BagCover E₁ X A.exp)
    (s : BagSplit I₁ Y A.imp) (y : BagCover E₂ Y B.exp)
    (e : BagSplit E₁ E₂ C.exp) (u : BagCover I₁ I₂ C.imp)
    (l : All F A.exp) (r : All F B.exp) (i : All F C.imp) :
    let w : Comp A B C := .mk (.mk t x) (.mk s y) e u
    let p := w.imports l r i
    e.partition (w.exports l r) = ((x.split l).1, (y.split r).1) ∧
    s.partition p.1 = ((u.split i).1, (y.split r).2) ∧
    t.partition p.2 = ((u.split i).2, (x.split l).2) :=
  ⟨e.partitionMerge _ _, s.partitionMerge _ _, t.partitionMerge _ _⟩

/-- The unit can permute the public interface. Each permutation is
recovered from the corresponding split and cover. -/
def emptyLeftInv (w : Comp ⟨[], []⟩ A B) : A.Eqv B := by
  match w with
  | .mk (.mk t x) (.mk s y) e i =>
    cases x.positive.1
    cases x.positive.2
    cases s.positive.1
    cases s.positive.2
    exact ⟨y.flip.emptyLeftInv.inv.trans e.emptyLeftInv,
      t.flip.emptyLeftInv.inv.trans i.emptyLeftInv⟩

def emptyRightInv (w : Comp A ⟨[], []⟩ B) : A.Eqv B := emptyLeftInv w.flip

/-- Swapping the children together with the witness leaves the public addresses fixed. -/
theorem exportsFlip (w : Comp A B C) (l : All F A.exp) (r : All F B.exp) :
    w.flip.exports r l = w.exports l r := by
  match w with
  | .mk (.mk _ x) (.mk _ y) e _ => exact e.mergeFlip (x.split l).1 (y.split r).1

/-- Swapping both children and the witness merely exchanges their resolved addresses. -/
theorem importsFlip (w : Comp A B C) (l : All F A.exp) (r : All F B.exp) (i : All F C.imp) :
    w.flip.imports r l i = ((w.imports l r i).2, (w.imports l r i).1) := by
  match w with
  | .mk (.mk t x) (.mk s y) _ u =>
    exact congrArg (fun p : _ × _ =>
      (t.merge p.1 (x.split l).2, s.merge p.2 (y.split r).2)) (u.splitFlip i)


private theorem unitCover : {X Y : List L} → (s : Cover [] X Y) → (y : All F Y) →
    Eq.rec (motive := fun R _ => All F R) (s.split y).2 s.emptyLeftInv = y
  | _, _, .nil, _ => rfl
  | _, _, .right s, y => by
    cases s.emptyLeftInv
    have h : (s.split y.2).2 = y.2 := unitCover s y.2
    exact congrArg (y.1, ·) h

private theorem unitCoverApply (s : BagCover [] X Y) (y : All F Y) :
    s.emptyLeftInv.apply (s.split y).2 = y := by
  cases s with
  | mk p q r w =>
    cases p.empty rfl
    cases w.emptyLeftInv
    have e : (w.split (r.applyInv y)).2 = r.applyInv y := unitCover w _
    change (q.inv.trans r).apply (q.apply (w.split (r.applyInv y)).2) = _
    rw [Perm.apply_trans, Perm.apply_inv_left, e, Perm.applyInv_right]

private theorem unitSplitApply (s : BagSplit [] X Y) (y : All F Y) :
    s.emptyLeftInv.apply (s.partition y).2 = y := by
  cases s with
  | mk p q r w =>
    cases p.empty rfl
    cases Split.emptyLeftInv w
    have e : (w.partition (r.applyInv y)).2 = r.applyInv y := Split.partitionEmptyLeft w _
    change (q.inv.trans r).apply (q.apply (w.partition (r.applyInv y)).2) = _
    rw [Perm.apply_trans, Perm.apply_inv_left, e, Perm.applyInv_right]

private theorem unitMerge (s : BagSplit [] X Y) (x : All F X) :
    s.emptyLeftInv.apply x = s.merge ⟨⟩ x := by
  have h := unitSplitApply s (s.merge ⟨⟩ x)
  rw [s.partitionMerge] at h
  exact h

/-- The equivalence extracted at the unit computes the actual public
ordering, including permutations of identical label types. -/
theorem emptyLeftRoutes (w : Comp ⟨[], []⟩ A B) (a : All F A.exp) (b : All F B.imp) :
    w.emptyLeftInv.1.apply a = w.exports ⟨⟩ a ∧
    w.emptyLeftInv.2.apply (w.imports ⟨⟩ a b).2 = b := by
  match w with
  | .mk (.mk t x) (.mk s y) e i =>
    cases x.positive.1
    cases x.positive.2
    cases s.positive.1
    cases s.positive.2
    constructor
    · have h := unitCoverApply y.flip a
      rw [BagCover.splitFlip] at h
      change (y.flip.emptyLeftInv.inv.trans e.emptyLeftInv).apply a =
        e.merge ⟨⟩ (y.split a).1
      rw [Perm.apply_trans]
      have r := congrArg y.flip.emptyLeftInv.inv.apply h
      rw [Perm.apply_inv_left] at r
      rw [← r, unitMerge]
    · change (t.flip.emptyLeftInv.inv.trans i.emptyLeftInv).apply (t.merge (i.split b).2 ⟨⟩) = b
      rw [Perm.apply_trans]
      have h := unitMerge t.flip (i.split b).2
      rw [BagSplit.mergeFlip] at h
      rw [← h, Perm.apply_inv_left, unitCoverApply]


variable {A' B' C' : LabelIntf L}

/-- Change only the orders of the six public lists. Internal binding
occurrences keep their original names and order. -/
def resp (a : A.Eqv A') (b : B.Eqv B') (c : C.Eqv C') : Comp A B C → Comp A' B' C'
  | .mk (.mk t x) (.mk s y) e i =>
    .mk (.mk (t.resp (.refl _) (.refl _) b.2) (x.resp (.refl _) (.refl _) a.1))
        (.mk (s.resp (.refl _) (.refl _) a.2) (y.resp (.refl _) (.refl _) b.1))
        (e.resp (.refl _) (.refl _) c.1) (i.resp (.refl _) (.refl _) c.2)

private theorem mergeOf (s : BagSplit X Y Z) {x : All F X} {y : All F Y} {z : All F Z}
    (h : s.Matches x y z) : s.merge x y = z := by
  have eq := s.mergePartition z
  unfold BagSplit.Matches at h
  rw [h] at eq
  exact eq

private theorem splitResp {W : List L} (p : Perm Z W) (s : BagCover X Y Z) (z : All F Z) :
    BagCover.split (s.resp (.refl _) (.refl _) p) (p.apply z) = s.split z := by
  have h := s.resp_matches (.refl _) (.refl _) p
    (show s.Matches (s.split z).1 (s.split z).2 z from rfl)
  rw [Perm.apply_refl, Perm.apply_refl] at h
  exact h

private theorem mergeResp {W : List L} (p : Perm Z W) (s : BagSplit X Y Z)
    (x : All F X) (y : All F Y) :
    BagSplit.merge (s.resp (.refl _) (.refl _) p) x y = p.apply (s.merge x y) := by
  have h := s.resp_matches (.refl _) (.refl _) p
    (show s.Matches x y (s.merge x y) from s.partitionMerge x y)
  rw [Perm.apply_refl, Perm.apply_refl] at h
  exact mergeOf _ h

theorem exportsResp (a : A.Eqv A') (b : B.Eqv B') (c : C.Eqv C') (w : Comp A B C)
    (l : All F A.exp) (r : All F B.exp) :
    (w.resp a b c).exports (a.1.apply l) (b.1.apply r) = c.1.apply (w.exports l r) := by
  match w with
  | .mk (.mk t x) (.mk s y) e i =>
    dsimp only [resp, exports, route]
    rw [splitResp, splitResp, mergeResp]

theorem importsResp (a : A.Eqv A') (b : B.Eqv B') (c : C.Eqv C') (w : Comp A B C)
    (l : All F A.exp) (r : All F B.exp) (i : All F C.imp) :
    (w.resp a b c).imports (a.1.apply l) (b.1.apply r) (c.2.apply i) =
      (a.2.apply (w.imports l r i).1, b.2.apply (w.imports l r i).2) := by
  match w with
  | .mk (.mk t x) (.mk s y) e u =>
    dsimp only [resp, imports, route]
    rw [splitResp, splitResp, splitResp, mergeResp, mergeResp]

variable {AB D : LabelIntf L}

/-- Regroup (A • B) • C into A • (B • C). The two grids separate
the contributions of A and B to the bindings with C. The bottom rows
of the export diagram supply the columns of the import diagram, and
conversely. The inverse cross-splits form the interface of B • C. -/
def assoc (w : Comp A B AB) (t : Comp AB C D) :
    (bc : LabelIntf L) × Comp A bc D × Comp B C bc :=
  match w, t with
  | .mk (.mk ib ea) (.mk ia eb) e i, .mk (.mk ic eu) (.mk iu ec) f j =>
    let ex := crossSplit eu e
    let im := crossSplit i iu
    -- Group residual public ports and the bindings at each leaf.
    let pubE := ex.top.assoc f
    let pubI := im.left.assoc j
    let aE := ex.left.assoc ea
    let aI := im.top.assoc ia
    let bE := ex.right.flip.assoc eb
    let bI := im.bottom.flip.assoc ib
    let cE := im.right.flip.assoc ec.flip
    let cI := ex.bottom.flip.assoc ic.flip
    -- E(BC) partitions into its two producers. I(BC) allows shared uses.
    let out := crossSplitInv ⟨_, _, _, _, pubE.2.2, aI.2.2.flip, bE.2.2, cE.2.2.flip⟩
    let inp := crossSplitInv ⟨_, _, _, _, bI.2.2, cI.2.2.flip, pubI.2.2, aE.2.2.flip⟩
    ⟨⟨out.1, inp.1⟩,
      .mk (.mk inp.2.2 aE.2.1) (.mk aI.2.1 out.2.1) pubE.2.1 pubI.2.1,
      .mk (.mk cI.2.1.flip bE.2.1.flip) (.mk bI.2.1.flip cE.2.1.flip) out.2.2 inp.2.1⟩

private theorem projected (w : BagCover X Y Z) (z : All F Z) :
    w.Matches (w.split z).1 (w.split z).2 z := rfl

private theorem merged (w : BagSplit X Y Z) (x : All F X) (y : All F Y) :
    w.Matches x y (w.merge x y) := w.partitionMerge x y

/-- The public binders and the three import environments agree pointwise.
The export equation holds even when the outer imports have no inhabitant. -/
private theorem assocRouting (w : Comp A B AB) (t : Comp AB C D)
    (a : All F A.exp) (b : All F B.exp) (c : All F C.exp) :
    let p := w.assoc t
    t.exports (w.exports a b) c = p.2.1.exports a (p.2.2.exports b c) ∧
    ∀ d : All F D.imp,
      let l := t.imports (w.exports a b) c d
      let ab := w.imports a b l.1
      let r := p.2.1.imports a (p.2.2.exports b c) d
      let bc := p.2.2.imports b c r.2
      (ab.1, ab.2, l.2) = (r.1, bc.1, bc.2) := by
  match w, t with
  | .mk (.mk ib ea) (.mk ia eb) e i, .mk (.mk ic eu) (.mk iu ec) f j =>
    let ex := crossSplit eu e
    let im := crossSplit i iu
    let u := e.merge (ea.split a).1 (eb.split b).1
    obtain ⟨a₀, b₀, ac, bc, ht, hd, hl, hr⟩ :=
      crossSplit_matches eu e (projected eu u) (merged e _ _)
    obtain ⟨exported, hp, he⟩ := ex.top.assoc_matches f ht
      (merged f (eu.split u).1 (ec.split c).1)
    obtain ⟨abound, va, ha⟩ := ex.left.assoc_matches ea hl (projected ea a)
    obtain ⟨be, vb, hb⟩ := ex.right.flip.assoc_matches eb (ex.right.flip_matches hr)
      (projected eb b)
    have hC := projected im.right (ec.split c).2
    obtain ⟨ce, vc, hc⟩ := im.right.flip.assoc_matches ec.flip (im.right.flip_matches hC)
      (ec.flip_matches (projected ec c))
    let aRefs := (im.top.assoc ia).2.2
    let ca := (im.right.split (ec.split c).2).1
    let cb := (im.right.split (ec.split c).2).2
    let out : Grid _ _ _ _ := ⟨_, _, _, _, (ex.top.assoc f).2.2, aRefs.flip,
      (ex.right.flip.assoc eb).2.2, (im.right.flip.assoc ec.flip).2.2.flip⟩
    obtain ⟨exportsBC, ho, hmerge⟩ := crossSplitInv_matches out he
      (aRefs.flip_matches (merged aRefs ca (eb.split b).2)) hb
      (BagCover.flip_matches _ hc)
    have vb' := BagCover.flip_matches _ vb
    have vc' := BagCover.flip_matches _ vc
    unfold BagCover.Matches at va vb' vc' ho
    have exportBC := mergeOf _ hmerge
    constructor
    · dsimp only [assoc, exports, route]
      rw [va, vb', vc', exportBC, ho]
      exact (mergeOf _ hp).symm
    intro d
    let ports := j.split d
    let refs := iu.merge ports.1 (ec.split c).2
    obtain ⟨ai, ca', bi, cb', mt, md, ml, mr⟩ :=
      crossSplit_matches i iu (projected i refs) (merged iu _ _)
    -- The same C binders supply the input and output diagrams.
    have same : (ca, cb) = (ca', cb') := mr
    cases same
    obtain ⟨remaining, ip, ii⟩ := im.left.assoc_matches j ml (projected j d)
    obtain ⟨bound', ma, na⟩ := im.top.assoc_matches ia mt
      (merged ia (i.split refs).1 (eb.split b).2)
    obtain ⟨ibc, mb, nb⟩ := im.bottom.flip.assoc_matches ib (im.bottom.flip_matches md)
      (merged ib (i.split refs).2 (ea.split a).2)
    obtain ⟨icc, mc, nc⟩ := ex.bottom.flip.assoc_matches ic.flip (ex.bottom.flip_matches hd)
      (ic.flip_matches (merged ic ports.2 (eu.split u).2))
    let inp : Grid _ _ _ _ := ⟨_, _, _, _, (im.bottom.flip.assoc ib).2.2,
      (ex.bottom.flip.assoc ic.flip).2.2.flip, (im.left.assoc j).2.2, (ex.left.assoc ea).2.2.flip⟩
    obtain ⟨importsBC, mi, ni⟩ := crossSplitInv_matches inp nb
      (BagSplit.flip_matches _ nc) ii (BagCover.flip_matches _ ha)
    unfold BagCover.Matches at ip mi
    dsimp only [assoc, exports, imports, route]
    rw [va, vb', vc', exportBC, ho, ip, mergeOf _ ni, mi]
    have am := mergeOf _ na
    rw [am, mergeOf _ ma, mergeOf _ (BagSplit.flip_matches _ mb),
      mergeOf _ (BagSplit.flip_matches _ mc)]

theorem exportsAssoc (w : Comp A B AB) (t : Comp AB C D)
    (a : All F A.exp) (b : All F B.exp) (c : All F C.exp) :
    let p := w.assoc t
    t.exports (w.exports a b) c = p.2.1.exports a (p.2.2.exports b c) :=
  (assocRouting w t a b c).1

theorem importsAssoc (w : Comp A B AB) (t : Comp AB C D)
    (a : All F A.exp) (b : All F B.exp) (c : All F C.exp) (d : All F D.imp) :
    let p := w.assoc t
    let l := t.imports (w.exports a b) c d
    let ab := w.imports a b l.1
    let r := p.2.1.imports a (p.2.2.exports b c) d
    let bc := p.2.2.imports b c r.2
    (ab.1, ab.2, l.2) = (r.1, bc.1, bc.2) :=
  (assocRouting w t a b c).2 d

end Comp

instance LabelIntf.prsa {L : Type u} : PRSA (LabelIntf L) where
  Eqv := LabelIntf.Eqv
  eqvRefl a := (.refl a.exp, .refl a.imp)
  eqvSymm p := (p.1.inv, p.2.inv)
  eqvTrans p q := (p.1.trans q.1, p.2.trans q.2)
  Sep := Comp
  unit := ⟨[], []⟩
  idLeft _ := .emptyLeft
  idLeftInv := Comp.emptyLeftInv
  comm := Comp.flip
  assocMid w t := ((w ()).assoc (t ())).1
  assocOuter w t := ((w ()).assoc (t ())).2.1
  assocInner w t := ((w ()).assoc (t ())).2.2
  assoc := Comp.assoc
  resp := Comp.resp

end Sonatina.Binding
