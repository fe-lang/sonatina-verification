import Sonatina.Resources.StateSeparation

/-!
# The machine of a heap

A heap `Heap K V` maps owned keys to values. Its interface has a read and a write
(`Heap.container`). An unowned access stops with a unit error (`Heap.machine`).
The commutation results use exactly this observation of failure. They do not model
a successful halt that exposes the final heap or the events preceding an error.

- The machine is local (`Heap.machineLocal`).
- A successful run on the sent heap excludes accesses to retained keys
  along the actual execution on the whole heap (`Heap.avoids`, `Heap.protects`).
- `Heap.PointsTo k v` is the condition of a heap that owns the key `k` only, with the value
  `v`. The specification `Heap.spec` has a small footprint: a call needs the heap with the key
  of the call only. The machine has its evidence (`Heap.evidence`), and the frame rule gives
  the evidence with each frame (`Heap.framed`).
- The read and the write of a key under a frame (`Heap.loadUnder`, `Heap.storeUnder`) are the
  frame rule at one call: the response has each condition that the key with the frame gives.
- A heap that is a composition of `i ↦ v₁` and `j ↦ v₂` refutes the identity of `i` and `j`
  (`Heap.pointsToStarNe`).
- A key with no cell in a part, before and after a call, has one cell in the two wholes with
  one frame (`Heap.keptCell`), and a conjunction has no cell at a key where its two conditions
  have no cell (`Heap.starFree`).
- A write at `i` and a read at `j` commute in the congruence of the machine, for a refutation
  of the identity of `i` and `j` (`Heap.storeLoadCommute`). The separation of the two keys
  gives the refutation (`Heap.commuteOfStar`).

The small axioms of the read and the write are of Reynolds, "Separation Logic: A Logic for
Shared Mutable Data Structures", LICS 2002.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v w z

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-- The calls of a heap: a read and a write of a key. -/
inductive Heap.Op (K : Type u) (V : Type v) : Type (max u v) where
  | load (k : K)
  | store (k : K) (v : V)

namespace Heap

variable {K : Type u} {V : Type v}

/-- The interface of a heap. -/
abbrev container (K : Type u) (V : Type v) : Container.{max u v, v} where
  Shape := Op K V
  Pos
    | .load _ => V
    | .store _ _ => PUnit.{v + 1}

/-- The response of a read, from the cell. -/
def loadOut (c : Option V) (p : Heap K V) : Unit ⊕ (V × Heap K V) :=
  match c with
  | some v => .inr (v, p)
  | none => .inl ()

/-- The response of a write, from the cell. -/
def storeOut (c : Option V) (p' : Heap K V) : Unit ⊕ (PUnit.{v + 1} × Heap K V) :=
  match c with
  | some _ => .inr (⟨⟩, p')
  | none => .inl ()

/-- A cell of a heap after a write at a key, from the decision of the equality of the two
keys. -/
abbrev setCell {i j : K} (d : Decidable (j = i)) (v : V) (c : Option V) : Option V :=
  PMap.setCell (A := fun _ : K => V) d v c

/-- The machine of a heap: a call at a key that the heap does not own stops. -/
def machine [DecidableEq K] : Container.Machine (container K V) (Heap K V) Unit
  | (.load k, p) => loadOut (p k) p
  | (.store k v, p) => storeOut (p k) (PMap.set p k v)

/-! ### Locality -/

/-- The read is local. -/
def loadLocal {p₁ p₂ p : Heap K V} (σ : PRSA.Sep p₁ p₂ p) :
    (c₁ c₂ c : Option V) → PRSA.Join c₁ c₂ c →
      LocalAt (fun _ : Unit => Unit) p₂ (loadOut c₁ p₁) (loadOut c p)
  | none, _, _, _ => .inl ()
  | some v, none, _, h =>
      ⟨p, σ, ⟨Identity.transport (fun c => loadOut c p ≡ .inr (v, p)) h .refl⟩⟩
  | some _, some _, _, h => h.elim

/-- The write is local. -/
def storeLocal [DecidableEq K] {p₁ p₂ p : Heap K V} (σ : PRSA.Sep p₁ p₂ p) (k : K) (v : V) :
    (c₁ c₂ c : Option V) → p₂ k ≡ c₂ → PRSA.Join c₁ c₂ c →
      LocalAt (fun _ : Unit => Unit) p₂ (storeOut c₁ (PMap.set p₁ k v))
        (storeOut c (PMap.set p k v))
  | none, _, _, _, _ => .inl ()
  | some _, none, _, free, h =>
      ⟨PMap.set p k v, PMap.setSep σ k v free,
        ⟨Identity.transport
          (fun c => storeOut c (PMap.set p k v) ≡ .inr (⟨⟩, PMap.set p k v)) h .refl⟩⟩
  | some _, some _, _, _, h => h.elim

/-- The machine of a heap is local: a stop on a part has no condition on the whole. -/
def machineLocal [DecidableEq K] : (machine (K := K) (V := V)).Local (fun _ => Unit) :=
  fun {p₁ p₂ p} σ a =>
    match a with
    | .load k => loadLocal σ (p₁ k) (p₂ k) (p k) (σ k)
    | .store k v => storeLocal σ k v (p₁ k) (p₂ k) (p k) .refl (σ k)

/-! ### The specification with a small footprint -/

section Spec

variable [DecidableEq K]

/-- `k ↦ v`: the heap owns the key `k` only, with the value `v`. -/
def PointsTo (k : K) (v : V) : Heap K V → Type (max u v) :=
  fun p => PRSA.Eqv p (PMap.single k v)

/-- The singleton heap `PMap.single k v` satisfies `k ↦ v`. -/
def PointsTo.single (k : K) (v : V) : PointsTo k v (PMap.single k v) :=
  PRSA.eqvRefl _

/-- `PointsTo k v` respects carrier equivalence `PRSA.Eqv`. -/
def PointsTo.resp {k : K} {v : V} : PRSA.RespectsEqv (PointsTo k v) :=
  fun e h j => PRSA.eqvTrans (PRSA.eqvSymm (e j)) (h j)

/-- The condition at the response of a read. -/
def LoadPost (k : K) (v : V) : Unit ⊕ (V × Heap K V) → Type (max u v)
  | .inl _ => PEmpty.{max u v + 1}
  | .inr y => ULift.{u} (y.1 ≡ v) × PointsTo k v y.2

/-- The condition at the response of a write. -/
def StorePost (k : K) (v : V) : Unit ⊕ (PUnit.{v + 1} × Heap K V) → Type (max u v)
  | .inl _ => PEmpty.{max u v + 1}
  | .inr y => PointsTo k v y.2

/-- The specification of the heap with one owned key at each call. -/
def spec : DepPoly ((container K V).runtime (Heap K V) Unit) where
  Pre
    | (.load k, p) => (v : V) × PointsTo k v p
    | (.store k _, p) => (w : V) × PointsTo k w p
  Post
    | (.load k, _), pre => LoadPost k pre.1
    | (.store k v, _), _ => StorePost k v

/-- A heap with one key has no cell at another key. -/
def PointsTo.free {k x : K} {v : V} {r : Heap K V} (h : PointsTo x v r)
    (differ : Refute (k ≡ x)) : r k ≡ none :=
  (h k).trans (PMap.single_other (A := fun _ : K => V) differ v)

/-- The cell of the key of a heap with one key. -/
def PointsTo.cell {k : K} {v : V} {r : Heap K V} (h : PointsTo k v r) : r k ≡ some v :=
  (h k).trans (PMap.single_same (A := fun _ : K => V) k v)

omit [DecidableEq K] in
/-- A cell after a write at the key of a heap with one key, from the decision. -/
def setSingleCell {j k : K} (w v : V) {c : Option V} :
    (d : Decidable (j = k)) → c ≡ setCell d w none → setCell d v c ≡ setCell d v none
  | isTrue _, _ => .refl
  | isFalse _, e => e

/-- A write at the key of a heap with one key gives the heap with the new value. -/
def PointsTo.set {p : Heap K V} {k : K} {w : V} (h : PointsTo k w p) (v : V) :
    PointsTo k v (PMap.set p k v) :=
  fun j => setSingleCell w v _ (h j)

/-- The machine has the evidence of the specification. -/
def evidence : Evidence (spec (K := K) (V := V)) machine
  | (.load k, p), ⟨v, h⟩ =>
      Identity.transport (fun c => LoadPost k v (loadOut c p)) h.cell.symm (⟨.refl⟩, h)
  | (.store k v, p), ⟨_, h⟩ =>
      Identity.transport (fun c => StorePost k v (storeOut c (PMap.set p k v))) h.cell.symm
        (h.set v)

/-- No postcondition of the specification holds at a stop. -/
def safe : (a : ((container K V).runtime (Heap K V) Unit).Shape) → (pre : spec.Pre a) →
    (stopped : Unit) → spec.Post a pre (.inl stopped) → Unit → Empty
  | (.load _, _), _, _, post, _ => post.elim
  | (.store _ _, _), _, _, post, _ => post.elim

/-- The frame rule of the heap: the evidence of the specification with each frame. -/
def framed (F : Heap K V → Type w) : Evidence (spec.frame F) (machine (K := K)) :=
  Evidence.frame F machineLocal safe evidence

/-- `i ↦ v₁ ∗ j ↦ v₂` refutes the identity of `i` and `j`. -/
def pointsToStarNe {i j : K} {v₁ v₂ : V} {p : Heap K V}
    (h : PRSA.Star (PointsTo i v₁) (PointsTo j v₂) p) : Refute (i ≡ j) :=
  fun same =>
    let right : h.right i ≡ some v₂ :=
      Identity.transport (fun k => PointsTo k v₂ h.right) same.symm h.qx |>.cell
    Identity.transport (fun c => PRSA.Join c (h.right i) (p i) → Empty) h.px.cell.symm
      (Identity.transport (fun c => PRSA.Join (some v₁) c (p i) → Empty) right.symm
        (fun e => e.elim))
      (h.sep i)

/-! ### The read and the write of a key under a frame -/

/-- The condition at the response of a read: the value, and a condition of the heap. -/
def LoadOk (w : V) (H : Heap K V → Type w) : Unit ⊕ (V × Heap K V) → Type (max v w)
  | .inl _ => PEmpty.{max v w + 1}
  | .inr y => ULift.{w} (y.1 ≡ w) × ULift.{v} (H y.2)

/-- The condition at the response of a write: a condition of the heap. -/
def StoreOk (H : Heap K V → Type w) : Unit ⊕ (PUnit.{v + 1} × Heap K V) → Type w
  | .inl _ => PEmpty.{w + 1}
  | .inr y => H y.2

section Under

variable {k : K} {w : V} {F : Heap K V → Type w} {H : Heap K V → Type z}

/-- The condition of the heap after a read, from the composition with the frame. -/
def loadBack {fr : Heap K V} (fq : F fr)
    (back : {q : Heap K V} → PRSA.Star (PointsTo k w) F q → H q) :
    (out : Unit ⊕ (V × Heap K V)) → Framed (LoadPost k w) fr out → LoadOk w H out
  | .inl _, e => e.down.elim
  | .inr _, ⟨_, σ', same, pt⟩ => (⟨same.down⟩, ⟨back { px := pt, sep := σ', qx := fq }⟩)

/-- A read of a key with a value, under a frame: the response has the value, and each condition
that `k ↦ w` with the frame gives. -/
def loadUnder {p : Heap K V} (h : PRSA.Star (PointsTo k w) F p)
    (back : {q : Heap K V} → PRSA.Star (PointsTo k w) F q → H q) :
    LoadOk w H (machine (.load k, p)) :=
  loadBack h.qx back (machine (.load k, p))
    (framed F (.load k, p) { px := ⟨w, h.px⟩, sep := h.sep, qx := h.qx })

/-- The condition of the heap after a write, from the composition with the frame. -/
def storeBack {v : V} {fr : Heap K V} (fq : F fr)
    (back : {q : Heap K V} → PRSA.Star (PointsTo k v) F q → H q) :
    (out : Unit ⊕ (PUnit.{v + 1} × Heap K V)) → Framed (StorePost k v) fr out → StoreOk H out
  | .inl _, e => e.down.elim
  | .inr _, ⟨_, σ', pt⟩ => back { px := pt, sep := σ', qx := fq }

/-- A write of a key with a value, under a frame: the response has each condition that `k ↦ v`
with the frame gives. -/
def storeUnder (v : V) {p : Heap K V} (h : PRSA.Star (PointsTo k w) F p)
    (back : {q : Heap K V} → PRSA.Star (PointsTo k v) F q → H q) :
    StoreOk H (machine (.store k v, p)) :=
  storeBack h.qx back (machine (.store k v, p))
    (framed F (.store k v, p) { px := ⟨w, h.px⟩, sep := h.sep, qx := h.qx })

/-- Unpack `LoadOk w H out` cleanly without matching on an open `machine` term. -/
def LoadOk.elim : {out : Unit ⊕ (V × Heap K V)} → LoadOk w H out →
    (res : V × Heap K V) × (out ≡ .inr res) × ULift.{v} (res.1 ≡ w) × ULift.{v} (H res.2)
  | .inl _, e => PEmpty.elim e
  | .inr y, p => ⟨y, .refl, ⟨p.1.down⟩, ⟨p.2.down⟩⟩

/-- Unpack `StoreOk H out` cleanly without matching on an open `machine` term. -/
def StoreOk.elim : {out : Unit ⊕ (PUnit.{v + 1} × Heap K V)} → StoreOk H out →
    (res : PUnit.{v + 1} × Heap K V) × (out ≡ .inr res) × H res.2
  | .inl _, e => PEmpty.elim e
  | .inr y, h => ⟨y, .refl, h⟩

/-- A heap separating `k ↦ w` with any frame evaluates `.load k` to `.inr (w, p)`, even for
open keys `k` and open heaps `p`. -/
def machine_load_of_star {p : Heap K V} (h : PRSA.Star (PointsTo k w) F p) :
    machine (.load k, p) ≡ .inr (w, p) :=
  let freeR : h.right k ≡ none :=
    PMap.frameFree (h.sep k) (fun e => (Identity.noneNotSome (e ▸ h.px.cell)).elim)
  let cellP : some w ≡ p k :=
    Identity.transport (fun x => PRSA.Join x none (p k)) h.px.cell
      (Identity.transport (fun y => PRSA.Join (h.left k) y (p k)) freeR (h.sep k))
  Identity.transport (fun c => loadOut c p ≡ .inr (w, p)) cellP .refl

/-- A heap separating `k ↦ w` with any frame evaluates `.store k v` to `.inr (⟨⟩, PMap.set p k v)`,
even for open keys `k` and open heaps `p`. -/
def machine_store_of_star (v : V) {p : Heap K V} (h : PRSA.Star (PointsTo k w) F p) :
    machine (.store k v, p) ≡ .inr (⟨⟩, PMap.set p k v) :=
  let freeR : h.right k ≡ none :=
    PMap.frameFree (h.sep k) (fun e => (Identity.noneNotSome (e ▸ h.px.cell)).elim)
  let cellP : some w ≡ p k :=
    Identity.transport (fun x => PRSA.Join x none (p k)) h.px.cell
      (Identity.transport (fun y => PRSA.Join (h.left k) y (p k)) freeR (h.sep k))
  Identity.transport (fun c => storeOut c (PMap.set p k v) ≡ .inr (⟨⟩, PMap.set p k v)) cellP .refl

/-- Open-term read elimination under a frame returning `H p` directly. -/
def loadUnder_eq {p : Heap K V} (h : PRSA.Star (PointsTo k w) F p)
    (back : {q : Heap K V} → PRSA.Star (PointsTo k w) F q → H q) : H p :=
  (Identity.transport (fun out => LoadOk w H out) (machine_load_of_star h) (loadUnder h back)).2.down

/-- Open-term write elimination under a frame returning `H (PMap.set p k v)` directly. -/
def storeUnder_eq (v : V) {p : Heap K V} (h : PRSA.Star (PointsTo k w) F p)
    (back : {q : Heap K V} → PRSA.Star (PointsTo k v) F q → H q) : H (PMap.set p k v) :=
  Identity.transport (fun out => StoreOk H out) (machine_store_of_star v h) (storeUnder v h back)

end Under

end Spec

/-! ### Keys with no cell -/

/-- In a composition of a part and a frame, a key that the part does not own has the cell of the
frame. -/
def frameCell {p₁ rest whole : Heap K V} (σ : PRSA.Sep p₁ rest whole) {k : K}
    (free : p₁ k ≡ none) : whole k ≡ rest k :=
  (Identity.transport (fun c => PRSA.Join c (rest k) (whole k)) free (σ k)).symm

/-- A key that the part does not own, before and after, has one cell in the two wholes with
one frame. -/
def keptCell {p₁ p₁' rest whole whole' : Heap K V} (σ : PRSA.Sep p₁ rest whole)
    (σ' : PRSA.Sep p₁' rest whole') {k : K} (free : p₁ k ≡ none) (free' : p₁' k ≡ none) :
    whole' k ≡ whole k :=
  (frameCell σ' free').trans (frameCell σ free).symm

/-- A conjunction has the cell of its right part at a key where its left condition has no
cell. -/
def starCell {A : Heap K V → Type w} {B : Heap K V → Type z} {p : Heap K V} (k : K)
    (fa : {r : Heap K V} → A r → r k ≡ none) (h : PRSA.Star A B p) : p k ≡ h.right k :=
  frameCell h.sep (fa h.px)

/-- A conjunction has no cell at a key where its two conditions have no cell. -/
def starFree {A : Heap K V → Type w} {B : Heap K V → Type z} {p : Heap K V} (k : K)
    (fa : {r : Heap K V} → A r → r k ≡ none) (fb : {r : Heap K V} → B r → r k ≡ none)
    (h : PRSA.Star A B p) : p k ≡ none :=
  (starCell k fa h).trans (fb h.qx)

/-! ### A write and a read at two keys commute -/

section Commute

variable [DecidableEq K] {α : Type w}

/-- The rest of a run after a read, from the cell of the read. -/
abbrev afterLoad (k : V → Free (container K V) α) (c : Option V) (p : Heap K V) :
    Unit ⊕ (α × Heap K V) :=
  (Free.resume (E := Unit) k (loadOut c p)).run machine

/-- The rest of a run after a write, from the cell of the write. -/
abbrev afterStore (k : PUnit.{v + 1} → Free (container K V) α) (c : Option V) (p' : Heap K V) :
    Unit ⊕ (α × Heap K V) :=
  (Free.resume (E := Unit) k (storeOut c p')).run machine

/-- The two orders of two reads have one run, by the two cells. -/
def loadLoadAt (i j : K) (k : V → V → Free (container K V) α) (s : Heap K V) :
    (ci cj : Option V) → s i ≡ ci → s j ≡ cj →
      afterLoad (fun x => .request (.load j) fun u => k x u) ci s ≡
        afterLoad (fun u => .request (.load i) fun x => k x u) cj s
  | none, none, _, _ => .refl
  | none, some _, ei, _ =>
      Identity.transport
        (fun c => (Sum.inl () : Unit ⊕ (α × Heap K V)) ≡ afterLoad (fun u => k u _) c s)
        ei.symm .refl
  | some _, none, _, ej =>
      Identity.transport
        (fun c => afterLoad (fun u => k _ u) c s ≡ (Sum.inl () : Unit ⊕ (α × Heap K V)))
        ej.symm .refl
  | some vi, some vj, ei, ej =>
      (Identity.transport
        (fun c => afterLoad (fun u => k vi u) c s ≡ machine.run (k vi vj) s)
        ej.symm .refl).trans
        (Identity.transport
          (fun c => machine.run (k vi vj) s ≡ afterLoad (fun x => k x vj) c s)
          ei.symm .refl)

/-- Any two reads commute unconditionally in the congruence of the machine. -/
def loadLoadCommute (i j : K) :
    (machine (K := K) (V := V)).congruence (α := α) |>.Commute (.load i) (.load j) :=
  fun k s => loadLoadAt i j k s (s i) (s j) .refl .refl

/-- The two orders of a write at `i` and a read at `j` have one run, by the two cells. -/
def storeLoadAt (i j : K) (v : V) (ne : Refute (i ≡ j))
    (k : PUnit.{v + 1} → V → Free (container K V) α) (s : Heap K V) :
    (ci cj : Option V) → s i ≡ ci → s j ≡ cj →
      afterStore (fun x => .request (.load j) fun u => k x u) ci (PMap.set s i v) ≡
        afterLoad (fun u => .request (.store i v) fun x => k x u) cj s
  | none, none, _, _ => .refl
  | none, some u, ei, _ =>
      Identity.transport
        (fun c => (Sum.inl () : Unit ⊕ (α × Heap K V)) ≡
          afterStore (fun x => k x u) c (PMap.set s i v))
        ei.symm .refl
  | some _, none, _, ej =>
      Identity.transport
        (fun c => afterLoad (fun u => k ⟨⟩ u) c (PMap.set s i v) ≡
          (Sum.inl () : Unit ⊕ (α × Heap K V)))
        ((PMap.set_other s (fun e => ne e.symm) v).trans ej).symm .refl
  | some _, some u, ei, ej =>
      (Identity.transport
        (fun c => afterLoad (fun u => k ⟨⟩ u) c (PMap.set s i v) ≡
          machine.run (k ⟨⟩ u) (PMap.set s i v))
        ((PMap.set_other s (fun e => ne e.symm) v).trans ej).symm .refl).trans
        (Identity.transport
          (fun c => machine.run (k ⟨⟩ u) (PMap.set s i v) ≡
            afterStore (fun x => k x u) c (PMap.set s i v))
          ei.symm .refl)

/-- A write at `i` and a read at `j` commute in the congruence of the machine, for a refutation
of the identity of `i` and `j`. -/
def storeLoadCommute (i j : K) (v : V) (ne : Refute (i ≡ j)) :
    (machine (K := K) (V := V)).congruence (α := α) |>.Commute (.store i v) (.load j) :=
  fun k s => storeLoadAt i j v ne k s (s i) (s j) .refl .refl

/-- The guard from a separation: a heap that is a composition of `i ↦ v₁` and `j ↦ v₂` has the
commutation of each write at `i` with the read at `j`. -/
def commuteOfStar {i j : K} {v₁ v₂ : V} {p : Heap K V}
    (h : PRSA.Star (PointsTo i v₁) (PointsTo j v₂) p) (v : V) :
    (machine (K := K) (V := V)).congruence (α := α) |>.Commute (.store i v) (.load j) :=
  storeLoadCommute i j v (pointsToStarNe h)

end Commute

/-! ### Access to retained keys -/

section Access

variable {A : Type w} [DecidableEq K]

private def key : Op K V → K
  | .load i | .store i _ => i

/-- The selected key is outside the retained heap. Follow only the machine's actual reply. -/
def outside (frame : Heap K V) : DepPoly ((container K V).runtime (Heap K V) Unit) where
  Pre q := frame (key q.1) ≡ none
  Post q _ d := machine q ≡ d

private def freeKey {p f w : Heap K V} (σ : PRSA.Sep p f w)
    (op : Op K V) {r : (container K V).Pos op × Heap K V}
    (success : machine (op, p) ≡ .inr r) : f (key op) ≡ none :=
  PMap.frameFree (σ (key op)) fun missing => by
    cases op with
    | load i =>
      change p i = none at missing
      change loadOut (p i) p ≡ .inr r at success
      rw [missing] at success
      exact (Identity.inlNotInr success).elim
    | store i x =>
      change p i = none at missing
      change storeOut (p i) (p.set i x) ≡ .inr r at success
      rw [missing] at success
      exact (Identity.inlNotInr success).elim

/-- Successful execution on the sent heap excludes access to the retained keys
at every load and store along the actual whole-heap execution. -/
def avoids : (x : Free (container K V) A) → {p f w : Heap K V} → PRSA.Sep p f w →
    {out : A × Heap K V} → machine.run x p ≡ .inr out →
    FreeDep (outside f) (fun _ => Unit) (x.thread w)
  | .pure _, _, _, _, _, _, _ => .pure ()
  | .request op next, p, f, w, σ, _, ok =>
    let rest := Free.resume (R := Heap K V) (E := Unit) next
    Sum.casesOn (motive := fun r => machine (op, p) ≡ r →
        FreeDep (outside f) (fun _ => Unit) (.request (op, w) rest)) (machine (op, p))
      (fun _ h => (Identity.inlNotInr
        ((Identity.cong (fun r => (rest r).run machine) h.symm).trans ok)).elim)
      (fun r h =>
        let succ := (Identity.cong (fun r => (rest r).run machine) h.symm).trans ok
        let ext := Identity.transport
            (fun v => LocalAt (fun _ : Unit => Unit) f v (machine (op, w))) h
            (machineLocal σ op)
        .request (freeKey σ op h) fun _ reply =>
          Identity.transport (fun d => FreeDep (outside f) (fun _ => Unit) (rest d))
            (ext.2.2.down.symm.trans reply) (avoids (next r.1) ext.2.1 succ)) .refl

/-- A protected part of the retained heap is also outside every primitive access. -/
def protects {P : PRSA.Poly (Heap K V)} {t f : Heap K V} (s : P.Issue t)
    (keep : (r : Heap K V) × PRSA.Sep r f s.frame)
    (x : Free (container K V) A)
    {out : A × Heap K V} (ok : machine.run x s.sent ≡ .inr out) :
    FreeDep (outside f) (fun _ => Unit) (x.thread t) :=
  let restrict : (outside s.frame).Map (outside f) := fun q h =>
    let i := key q.1
    let j := Identity.transport (PRSA.Join (keep.1 i) (f i)) h (keep.2 i)
    ⟨(PRSA.Join.empty j).2, fun _ same => same⟩
  FreeDep.mapSpec restrict _ (avoids x s.split ok)

end Access

end Heap

end Sonatina
