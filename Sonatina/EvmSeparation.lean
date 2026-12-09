import Sonatina.EvmLowerSound
import Sonatina.HeapMachine
import Sonatina.IteratedSeparation

/-!
# The separation of the EVM state

**The tokens.** Each write of an EVM operation is at one of its tokens (`evmWritesWithin`), so
the machine of the EVM operations on partial states is local (`evmPartialLocal`) and has the
frame rule (`OpSem.partialFramed`).

**The storage.** The storage is a heap from keys to words. The storage of a layout at a state
of the tokens is a separating conjunction (`Layout.Holds`): `k ↦ s (.slot k)` for each slot,
and `base + j ↦ s (.array base len) j` for each index `j` of each array. The conjunction has
the separation of the keys of the layout as data.

- A cell of a layout is a slot or an index of an array (`Layout.Access`). The read of a cell
  keeps the conjunction and gives the word of the token (`Layout.Access.load`). The write of a
  cell gives the conjunction at the state with the write of the token (`Layout.Access.store`).
  The two are the read and the write of one key under the frame of the rest of the layout.
- `Layout.spec` is the specification of the heap machine on the cells of a layout, with the
  state of the tokens in the precondition. The machine has its evidence (`Layout.evidence`),
  and the frame rule gives the evidence with each frame of the rest of the storage
  (`Layout.framed`).
- A key that the layout does not own (`Layout.Unowned`) has no cell in the storage of the
  layout (`Layout.holdsFree`), and keeps its cell in the whole storage at a write of a cell of
  the layout (`Layout.storeKeeps`).

The frame rule is of O'Hearn, Reynolds, Yang, "Local Reasoning about Programs that Alter Data
Structures", CSL 2001. The iterated separating conjunction of an array is of Reynolds,
"Separation Logic: A Logic for Shared Mutable Data Structures", LICS 2002.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-! ### The tokens -/

/-- The token of each element of a list is in the list of the tokens. -/
theorem mem_map_fst {ι : Type} {A : ι → Type} {x : (i : ι) × A i} :
    ∀ {fp : List ((i : ι) × A i)}, x ∈ fp → x.1 ∈ fp.map Sigma.fst
  | _ :: _, .head _ => .head _
  | _ :: _, .tail _ h => .tail _ (mem_map_fst h)

/-- Each write of an EVM operation is at one of its tokens. -/
theorem evmWritesWithin (cv : Nat) : (evmOpSem cv).WritesWithin :=
  fun _ _ _ _ _ h _ hp => (evmOpSem_eval h).2 ▸ mem_map_fst hp

/-- The machine of the EVM operations on partial states is local. -/
def evmPartialLocal (cv : Nat) : (evmOpSem cv).partialMachine.Local Halt.IsFault :=
  (evmOpSem cv).partialLocal (evmWritesWithin cv)

/-! ### A write of a token at the token and at another token -/

section Tokens

variable {Eff : Type} {Part : Eff → Type}

/-- The part of a token after a write of it, from the decision. -/
def State.setSame {e : Eff} (v x : Part e) :
    (d : Decidable (e = e)) → v ≡ @dite _ (e = e) d (fun h => h ▸ v) (fun _ => x)
  | isTrue _ => .refl
  | isFalse h => (h rfl).elim

/-- The part of a token after a write of another token, from the decision. -/
def State.setOther {e e' : Eff} (v : Part e) (x : Part e') (differ : e' = e → Empty) :
    (d : Decidable (e' = e)) → x ≡ @dite _ (e' = e) d (fun h => h ▸ v) (fun _ => x)
  | isTrue h => (differ h).elim
  | isFalse _ => .refl

end Tokens

/-- The word at the written index of an array, from the decision. -/
def setIndexSame (v x : Nat) {i : Nat} : (d : Decidable (i = i)) → v ≡ @ite _ (i = i) d v x
  | isTrue _ => .refl
  | isFalse h => (h rfl).elim

/-- The word at another index of an array, from the decision. -/
def setIndexOther (v x : Nat) {i j : Nat} (differ : j = i → Empty) :
    (d : Decidable (j = i)) → x ≡ @ite _ (j = i) d v x
  | isTrue h => (differ h).elim
  | isFalse _ => .refl

/-- The base and the length of the token of an array. -/
def EvmEff.arrayKey : EvmEff → Nat × Nat
  | .slot _ => (0, 0)
  | .array b l => (b, l)
  | .exit => (0, 0)

/-- A conjunction over a list has no cell at a key where no condition has a cell. -/
def Heap.starsFree {K V X : Type} {P : X → Heap K V → Type} {U : X → Type} {k : K}
    (f : (x : X) → U x → {r : Heap K V} → P x r → r k ≡ none) :
    (xs : List X) → All U xs → {r : Heap K V} → Stars P xs r → r k ≡ none
  | [], _, _, h => h k
  | x :: xs, u, _, h =>
      Heap.starFree k (fun a => f x u.head a) (fun rest => Heap.starsFree f xs u.tail rest) h

/-! ### The storage of a layout as a separating conjunction -/

namespace Layout

/-- The numbers below a bound. -/
def indices : Nat → List Nat
  | 0 => []
  | n + 1 => n :: indices n

/-- The key of a slot has the word of its token. -/
def SlotAt (s : State EvmPart) (k : Nat) : Heap Nat Nat → Type :=
  Heap.PointsTo k (s (.slot k))

/-- The key of an index of an array has the word at the index. -/
def CellAt (base : Nat) (m : Nat → Nat) (j : Nat) : Heap Nat Nat → Type :=
  Heap.PointsTo (base + j) (m j)

/-- The keys of an array have the words of its token. -/
def ArrayAt (s : State EvmPart) (bl : Nat × Nat) : Heap Nat Nat → Type :=
  Stars (CellAt bl.1 (s (.array bl.1 bl.2))) (indices bl.2)

/-- The storage of a layout at a state: the key of each slot, and the keys of each array, with
the words of the tokens. -/
def Holds (L : Layout) (s : State EvmPart) : Heap Nat Nat → Type :=
  PRSA.Star (Stars (SlotAt s) L.slots) (Stars (ArrayAt s) L.arrays)

/-! ### The operations of a slot -/

section Slot

variable {L : Layout} {k : Nat} (i : Elem k L.slots)

/-- The rest of the layout at the key of a slot. -/
abbrev SlotRest (L : Layout) {k : Nat} (i : Elem k L.slots) (s : State EvmPart) :
    Heap Nat Nat → Type :=
  PRSA.Star (Others (SlotAt s) L.slots i) (Stars (ArrayAt s) L.arrays)

/-- The key of a slot, and the rest of the layout. -/
def slotFocus {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p) :
    PRSA.Star (Heap.PointsTo k (s (.slot k))) (SlotRest L i s) p :=
  PRSA.Star.assoc
    (PRSA.Star.map (fun x => Stars.focus (SlotAt s) L.slots i x) (fun x => x) h)

/-- The layout, from the key of a slot and the rest. -/
def slotUnfocus {s : State EvmPart} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k (s (.slot k))) (SlotRest L i s) p) : Holds L s p :=
  PRSA.Star.map (fun x => Stars.unfocus (SlotAt s) L.slots i x) (fun x => x)
    (starAssocLeft h)

/-- The read of a slot keeps the layout and gives the word of the token. -/
def slotLoad {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p) :
    Heap.LoadOk (s (.slot k)) (Holds L s) (Heap.machine (.load k, p)) :=
  Heap.loadUnder (slotFocus i h) (fun x => slotUnfocus i x)

/-- The key of another slot keeps its condition at a write of the slot `k`. -/
def slotKeep (s : State EvmPart) (v : Nat) {l : Heap Nat Nat} (pt : Heap.PointsTo k v l)
    (x : Nat) {r ab : Heap Nat Nat} (σ : PRSA.Sep l r ab) (h : SlotAt s x r) :
    SlotAt (s.set (.slot k) v) x r :=
  Identity.transport (fun w => Heap.PointsTo x w r)
    (State.setOther (e := EvmEff.slot k) (e' := EvmEff.slot x) v (s (.slot x))
      (fun same =>
        Heap.pointsToStarNe (i := k) (j := x) { px := pt, sep := σ, qx := h }
          (Identity.ofEq (EvmEff.slot.inj same).symm)) _)
    h

/-- The write of a slot gives the layout at the state with the write of the token. -/
def slotStore (v : Nat) {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p) :
    Heap.StoreOk (Holds L (s.set (.slot k) v)) (Heap.machine (.store k v, p)) :=
  Heap.storeUnder v (slotFocus i h) fun {_} x =>
    slotUnfocus i (s := s.set (.slot k) v)
      { px := Identity.transport (fun w => Heap.PointsTo k w x.left)
          (State.setSame (e := EvmEff.slot k) v (s (.slot k)) _) x.px,
        sep := x.sep,
        qx := starMapWith x.sep
          (fun τ rest => Others.mapWith (slotKeep s v x.px) L.slots i τ rest)
          (fun _ arrays => arrays) x.qx }

end Slot

/-! ### The operations of an index of an array -/

section Index

variable {L : Layout} {base len : Nat} (a : Elem (base, len) L.arrays) {j : Nat}
  (e : Elem j (indices len))

/-- The rest of the layout at the key of an index of an array: the other indices of the array,
the other arrays, and the slots. -/
abbrev IndexRest (L : Layout) {base len : Nat} (a : Elem (base, len) L.arrays) {j : Nat}
    (e : Elem j (indices len)) (m : Nat → Nat) (s : State EvmPart) : Heap Nat Nat → Type :=
  PRSA.Star (Others (CellAt base m) (indices len) e)
    (PRSA.Star (Others (ArrayAt s) L.arrays a) (Stars (SlotAt s) L.slots))

/-- The key of an index of an array, and the rest of the layout. -/
def indexFocus {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p) :
    PRSA.Star (Heap.PointsTo (base + j) (s (.array base len) j))
      (IndexRest L a e (s (.array base len)) s) p :=
  PRSA.Star.assoc (PRSA.Star.assoc (PRSA.Star.map
    (fun x =>
      PRSA.Star.map
        (fun y => Stars.focus (CellAt base (s (.array base len))) (indices len) e y)
        (fun y => y) (Stars.focus (ArrayAt s) L.arrays a x))
    (fun x => x) h.comm))

/-- The layout, from the key of an index of an array and the rest. -/
def indexUnfocus {s : State EvmPart} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo (base + j) (s (.array base len) j))
      (IndexRest L a e (s (.array base len)) s) p) : Holds L s p :=
  (PRSA.Star.map
    (fun x =>
      Stars.unfocus (ArrayAt s) L.arrays a
        (PRSA.Star.map
          (fun y => Stars.unfocus (CellAt base (s (.array base len))) (indices len) e y)
          (fun y => y) x))
    (fun x => x) (starAssocLeft (starAssocLeft h))).comm

/-- The read of an index of an array keeps the layout and gives the word of the token. -/
def indexLoad {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p) :
    Heap.LoadOk (s (.array base len) j) (Holds L s) (Heap.machine (.load (base + j), p)) :=
  Heap.loadUnder (indexFocus a e h) (fun x => indexUnfocus a e x)

/-- The key of another index keeps its condition at a write of the index `j`. -/
def cellKeep (m : Nat → Nat) (v : Nat) {l : Heap Nat Nat}
    (pt : Heap.PointsTo (base + j) v l) (x : Nat) {r ab : Heap Nat Nat}
    (σ : PRSA.Sep l r ab) (h : CellAt base m x r) : CellAt base (setIndex m j v) x r :=
  Identity.transport (fun w => Heap.PointsTo (base + x) w r)
    (setIndexOther v (m x)
      (fun same =>
        Heap.pointsToStarNe (i := base + j) (j := base + x) { px := pt, sep := σ, qx := h }
          (Identity.ofEq (congrArg (base + ·) same.symm))) _)
    h

/-- Another array keeps its condition at a write of an index of the array. -/
def arrayKeep (s : State EvmPart) (m' : Nat → Nat) (v : Nat) {l : Heap Nat Nat}
    (pt : Heap.PointsTo (base + j) v l) (bl : Nat × Nat) {r ab : Heap Nat Nat}
    (σ : PRSA.Sep l r ab) (h : ArrayAt s bl r) : ArrayAt (s.set (.array base len) m') bl r :=
  Identity.transport (fun m => Stars (CellAt bl.1 m) (indices bl.2) r)
    (State.setOther (e := EvmEff.array base len) (e' := EvmEff.array bl.1 bl.2) m'
      (s (.array bl.1 bl.2))
      (fun same =>
        let same' : (bl.1, bl.2) = (base, len) := congrArg EvmEff.arrayKey same
        let cells : Stars (CellAt base (s (.array base len))) (indices len) r :=
          Eq.rec
            (motive := fun (q : Nat × Nat) _ =>
              Stars (CellAt q.1 (s (.array q.1 q.2))) (indices q.2) r)
            (h : Stars (CellAt bl.1 (s (.array bl.1 bl.2))) (indices bl.2) r) same'
        let cell := Stars.focus (CellAt base (s (.array base len))) (indices len) e cells
        Heap.pointsToStarNe (i := base + j) (j := base + j)
          { px := pt, sep := (PRSA.assocLeft σ cell.sep).2.1, qx := cell.px } .refl) _)
    h

/-- The write of an index of an array gives the layout at the state with the write of the
token. -/
def indexStore (v : Nat) {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p) :
    Heap.StoreOk
      (Holds L (s.set (.array base len) (setIndex (s (.array base len)) j v)))
      (Heap.machine (.store (base + j) v, p)) :=
  let m := s (.array base len)
  let m' := setIndex m j v
  let s' := s.set (.array base len) m'
  Heap.storeUnder v (indexFocus a e h) fun {q} x =>
    let rest : IndexRest L a e m' s' x.right :=
      starMapWith x.sep
        (fun τ cells => Others.mapWith (cellKeep m v x.px) (indices len) e τ cells)
        (fun τ others =>
          starMapWith τ
            (fun υ arrays => Others.mapWith (arrayKeep e s m' v x.px) L.arrays a υ arrays)
            (fun _ slots => slots) others)
        x.qx
    let cell : Heap.PointsTo (base + j) (m' j) x.left :=
      Identity.transport (fun w => Heap.PointsTo (base + j) w x.left)
        (setIndexSame v (m j) _) x.px
    let whole : PRSA.Star (Heap.PointsTo (base + j) (m' j)) (IndexRest L a e m' s') q :=
      { px := cell, sep := x.sep, qx := rest }
    indexUnfocus a e (s := s')
      (Identity.transport
        (fun mm => PRSA.Star (Heap.PointsTo (base + j) (mm j)) (IndexRest L a e mm s') q)
        (State.setSame (e := EvmEff.array base len) m' m _) whole)

end Index

/-! ### The specification of the storage of a layout, and its frame -/

/-- A cell of a layout: a slot, or an index of an array. -/
inductive Access (L : Layout) : Type where
  | slot (k : Nat) (i : Elem k L.slots)
  | index (base len : Nat) (a : Elem (base, len) L.arrays) (j : Nat)
      (e : Elem j (indices len))

namespace Access

variable {L : Layout}

/-- The key of the cell. -/
def key : Access L → Nat
  | .slot k _ => k
  | .index base _ _ j _ => base + j

/-- The word of the cell at a state. -/
def word (s : State EvmPart) : Access L → Nat
  | .slot k _ => s (.slot k)
  | .index base len _ j _ => s (.array base len) j

/-- The state with a write of the cell. -/
def write (s : State EvmPart) (v : Nat) : Access L → State EvmPart
  | .slot k _ => s.set (.slot k) v
  | .index base len _ j _ => s.set (.array base len) (setIndex (s (.array base len)) j v)

/-- The read of a cell keeps the layout and gives the word of the cell. -/
def load : (c : Access L) → {s : State EvmPart} → {p : Heap Nat Nat} → Holds L s p →
    Heap.LoadOk (c.word s) (Holds L s) (Heap.machine (.load c.key, p))
  | .slot _ i, _, _, h => slotLoad i h
  | .index _ _ a _ e, _, _, h => indexLoad a e h

/-- The write of a cell gives the layout at the state with the write of the cell. -/
def store : (c : Access L) → (v : Nat) → {s : State EvmPart} → {p : Heap Nat Nat} →
    Holds L s p → Heap.StoreOk (Holds L (c.write s v)) (Heap.machine (.store c.key v, p))
  | .slot _ i, v, _, _, h => slotStore i v h
  | .index _ _ a _ e, v, _, _, h => indexStore a e v h

end Access

/-- The specification of the storage of a layout: a read or a write of a cell of the layout, on
a heap with the storage of the layout at a state. The read gives the word of the token, and the
write gives the storage of the layout at the state with the write of the token. -/
def spec (L : Layout) : DepPoly ((Heap.container Nat Nat).runtime (Heap Nat Nat) Unit) where
  Pre
    | (.load k, p) => (s : State EvmPart) × (c : Access L) × (c.key ≡ k) × Holds L s p
    | (.store k _, p) => (s : State EvmPart) × (c : Access L) × (c.key ≡ k) × Holds L s p
  Post
    | (.load _, _), pre => Heap.LoadOk (pre.2.1.word pre.1) (Holds L pre.1)
    | (.store _ v, _), pre => Heap.StoreOk (Holds L (pre.2.1.write pre.1 v))

/-- The heap machine has the evidence of the specification of a layout. -/
def evidence (L : Layout) : Evidence (spec L) Heap.machine
  | (.load _, p), ⟨s, c, same, h⟩ =>
      Identity.transport
        (fun k => Heap.LoadOk (c.word s) (Holds L s) (Heap.machine (.load k, p))) same
        (c.load h)
  | (.store _ v, p), ⟨s, c, same, h⟩ =>
      Identity.transport
        (fun k => Heap.StoreOk (Holds L (c.write s v)) (Heap.machine (.store k v, p))) same
        (c.store v h)

/-- No postcondition of the specification of a layout holds at a stop. -/
def safe (L : Layout) : (a : ((Heap.container Nat Nat).runtime (Heap Nat Nat) Unit).Shape) →
    (pre : (spec L).Pre a) → (stopped : Unit) → (spec L).Post a pre (.inl stopped) → Unit →
      Empty
  | (.load _, _), _, _, post, _ => post
  | (.store _ _, _), _, _, post, _ => post

/-- The frame rule of the storage of a layout: the evidence of the specification with each
frame of the rest of the storage. -/
def framed (L : Layout) (F : Heap Nat Nat → Type) : Evidence ((spec L).frame F) Heap.machine :=
  Evidence.frame F Heap.machineLocal (safe L) (evidence L)

/-! ### A key that the layout does not own keeps its cell -/

/-- The layout does not own a key: the key differs from the key of each slot and from each key
of each array. -/
def Unowned (L : Layout) (k : Nat) : Type :=
  All (fun x => Refute (k ≡ x)) L.slots ×
    All (fun bl : Nat × Nat => All (fun j => Refute (k ≡ bl.1 + j)) (indices bl.2)) L.arrays

/-- The storage of a layout has no cell at a key that the layout does not own. -/
def holdsFree {L : Layout} {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p) {k : Nat}
    (u : Unowned L k) : p k ≡ none :=
  Heap.starFree k
    (fun slots =>
      Heap.starsFree (P := SlotAt s) (fun _ differ {_} pt => pt.free differ) L.slots u.1 slots)
    (fun arrays =>
      Heap.starsFree (P := ArrayAt s)
        (fun bl cellsFree {_} cells =>
          Heap.starsFree (P := CellAt bl.1 (s (.array bl.1 bl.2)))
            (fun _ differ {_} pt => pt.free differ) (indices bl.2) cellsFree cells)
        L.arrays u.2 arrays)
    h

/-- The condition at the response of a write on the whole storage: the cell of a key is the
cell before the write. -/
def KeptAt (k : Nat) (whole : Heap Nat Nat) : Unit ⊕ (PUnit × Heap Nat Nat) → Type
  | .inl _ => Empty
  | .inr y => y.2 k ≡ whole k

/-- The cell of a key after a write, from the composition of the storage of the layout with the
rest. -/
def keptBack {L : Layout} {s' : State EvmPart} {p₁ rest whole : Heap Nat Nat} {k : Nat}
    (σ : PRSA.Sep p₁ rest whole) (free : p₁ k ≡ none) (u : Unowned L k) :
    (out : Unit ⊕ (PUnit × Heap Nat Nat)) → Framed (Heap.StoreOk (Holds L s')) rest out →
      KeptAt k whole out
  | .inl _, e => e
  | .inr _, ⟨_, σ', h'⟩ => Heap.keptCell σ σ' free (holdsFree h' u)

/-- The storage frame of a write of a cell of a layout: on each storage that is a composition
of the storage of the layout and a rest, a key that the layout does not own keeps its cell. -/
def storeKeeps {L : Layout} (c : Access L) (v : Nat) {s : State EvmPart}
    {p₁ rest whole : Heap Nat Nat} (σ : PRSA.Sep p₁ rest whole) (h : Holds L s p₁) {k : Nat}
    (u : Unowned L k) : KeptAt k whole (Heap.machine (.store c.key v, whole)) :=
  keptBack σ (holdsFree h u) u (Heap.machine (.store c.key v, whole))
    (framed L (fun _ => Unit) (.store c.key v, whole)
      { px := ⟨s, c, .refl, h⟩, sep := σ, qx := () })

end Layout

end Sonatina
