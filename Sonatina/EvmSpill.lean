import Sonatina.EvmPositions
import Sonatina.EvmStructuralSound

/-!
# Constructive spill-slot runs and memory framing

Constructive, zero-axiom `Type`-valued witnesses for boundary-window memory spilling over
`MemCells`:

- `MemCells.loadFramed` and `MemCells.storeFramed`: lift `MemCells.load` and `MemCells.store`
  under an arbitrary right memory frame `MemF`.
- `mloadStep_memCells` and `mstoreStep_memCells`: atomic `MLOAD` and `MSTORE` steps of
  `evmSemantics` on `PRSA.Star (MemCells 0 spill) MemF mh`, preserving `MemF` and storage `sh`.
- `MemCells.ofTotal`, `MemCells.readPrefix`, `MemCells.writePrefix`, and `MemCells.memTotal_read`:
  boundary helpers connecting `MemCells` to total memory heaps (`Heap.total`, `MemTotal`) and
  `EvmState.memReadSlice`.
- `MemStackRun` and `PointsAt.goes_memStackRun`: step-by-step witness for stack and spill-slot
  opcodes (`POP`, `DUP`, `SWAP`, `PUSH0`, `PUSH`, `MLOAD`, `MSTORE`) lifting to `Bytecode.Goes`.
- `MemMatches`, `runMemSymRun`, `spillShuffleRun`, and `PointsAt.goes_spillShuffle`: constructive
  validator turning a passing `spillShuffle K nStk nMem dstStkIdxs dstMemIdxs = some ops` into a
  `MemStackRun` witness and a `Bytecode.Goes` trajectory with exact stack and spill postconditions.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container ListNat
open scoped Prelude

private def spillAddSuccComm (a : Nat) : (b : Nat) → a + (b + 1) ≡ (a + 1) + b
  | 0 => .refl
  | b + 1 => Identity.cong Nat.succ (spillAddSuccComm a b)

private def spillZeroAdd : (n : Nat) → 0 + n ≡ n
  | 0 => .refl
  | n + 1 => Identity.cong Nat.succ (spillZeroAdd n)

/-! ### Framed `MLOAD` / `MSTORE` steps on `MemCells` -/

private def loadUnderLeftStep {w : Nat} {P Q : Heap Nat Nat → Type}
    {r : Heap Nat Nat} (qx : Q r) :
    (small big : Unit ⊕ (Nat × Heap Nat Nat)) →
      Heap.LoadOk w P small → LocalAt (fun _ : Unit => Unit) r small big →
      Heap.LoadOk w (PRSA.Star P Q) big
  | .inl (), _, ok, _ => ok.elim
  | .inr (_, q₁), _, ok, ⟨_, σ', same⟩ =>
      Identity.transport (Heap.LoadOk w (PRSA.Star P Q)) same.symm
        (ok.1, { left := q₁, right := r, px := ok.2, sep := σ', qx := qx })

/-- Load word `j` from a framed `MemCells 0 spill` region. -/
def MemCells.loadFramed {spill : List Nat} {MemF : Heap Nat Nat → Type} {mh : Heap Nat Nat}
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh) (j : Nat) (hj : j < spill.length) :
    Heap.LoadOk (nthD spill j 0) (PRSA.Star (MemCells 0 spill) MemF)
      (Heap.machine (.load j, mh)) :=
  loadUnderLeftStep hMem.qx (Heap.machine (.load j, hMem.left)) (Heap.machine (.load j, mh))
    (Identity.transport (fun k => Heap.LoadOk (nthD spill j 0) (MemCells 0 spill)
      (Heap.machine (.load k, hMem.left))) (spillZeroAdd j)
      (MemCells.load spill j hj hMem.px))
    (Heap.machineLocal hMem.sep (.load j))

private def storeUnderLeftStep {P' Q : Heap Nat Nat → Type}
    {r : Heap Nat Nat} (qx : Q r) :
    (small big : Unit ⊕ (PUnit × Heap Nat Nat)) →
      Heap.StoreOk P' small → LocalAt (fun _ : Unit => Unit) r small big →
      Heap.StoreOk (PRSA.Star P' Q) big
  | .inl (), _, ok, _ => ok.elim
  | .inr (_, q₁), _, ok, ⟨_, σ', same⟩ =>
      Identity.transport (Heap.StoreOk (PRSA.Star P' Q)) same.symm
        { left := q₁, right := r, px := ok, sep := σ', qx := qx }

/-- Store word `v` into slot `j` of a framed `MemCells 0 spill` region. -/
def MemCells.storeFramed {spill : List Nat} {MemF : Heap Nat Nat → Type} {mh : Heap Nat Nat}
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh) (j v : Nat) (hj : j < spill.length) :
    Heap.StoreOk (PRSA.Star (MemCells 0 (spill.set j v)) MemF)
      (Heap.machine (.store j v, mh)) :=
  storeUnderLeftStep hMem.qx (Heap.machine (.store j v, hMem.left)) (Heap.machine (.store j v, mh))
    (Identity.transport (fun k => Heap.StoreOk (MemCells 0 (spill.set j v))
      (Heap.machine (.store k v, hMem.left))) (spillZeroAdd j)
      (MemCells.store spill j v hj hMem.px))
    (Heap.machineLocal hMem.sep (.store j v))

/-- Step of `MLOAD` on a framed `MemCells 0 spill` region. -/
def mloadStep_memCells {cd : CallData} {spill t : List Nat} {MemF : Heap Nat Nat → Type}
    {mh sh : Heap Nat Nat} {a : Nat}
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh)
    (hmod : a % 32 = 0) (hj : a / 32 < spill.length)
    (hb : (nthD spill (a / 32) 0 :: t).length ≤ 1024) :
    (mh₁ : Heap Nat Nat) × PRSA.Star (MemCells 0 spill) MemF mh₁ ×
      ((evmSemantics cd).plain .mload (a :: t, (mh, sh)) ≡
        .inr (none, (nthD spill (a / 32) 0 :: t, (mh₁, sh)))) :=
  EvmState.mloadStepOk
    (M := fun res => (mh₁ : Heap Nat Nat) × PRSA.Star (MemCells 0 spill) MemF mh₁ ×
      (res ≡ .inr (none, (nthD spill (a / 32) 0 :: t, (mh₁, sh)))))
    a t hmod (MemCells.loadFramed hMem (a / 32) hj)
    (fun q hq => ⟨q, hq, Identity.cong (keepResource (q, sh)) (iteTrue _ hb)⟩)

/-- Step of `MSTORE` on a framed `MemCells 0 spill` region. -/
def mstoreStep_memCells {cd : CallData} {spill t : List Nat} {MemF : Heap Nat Nat → Type}
    {mh sh : Heap Nat Nat} {a v : Nat}
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh)
    (hmod : a % 32 = 0) (hj : a / 32 < spill.length) (hb : t.length ≤ 1024) :
    (mh₁ : Heap Nat Nat) × PRSA.Star (MemCells 0 (spill.set (a / 32) v)) MemF mh₁ ×
      ((evmSemantics cd).plain .mstore (a :: v :: t, (mh, sh)) ≡
        .inr (none, (t, (mh₁, sh)))) :=
  EvmState.mstoreStepOk
    (M := fun res => (mh₁ : Heap Nat Nat) ×
      PRSA.Star (MemCells 0 (spill.set (a / 32) v)) MemF mh₁ ×
      (res ≡ .inr (none, (t, (mh₁, sh)))))
    a v t hmod (MemCells.storeFramed hMem (a / 32) v hj)
    (fun q hq => ⟨q, hq, Identity.cong (keepResource (q, sh)) (iteTrue _ hb)⟩)

/-! ### `MemCells` total-heap, prefix-read, and prefix-write helpers -/

namespace MemCells

/-- Evaluate `f` at `start, start + 1, ..., start + n - 1`. -/
def rangeMap (f : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | start, n + 1 => f start :: rangeMap f (start + 1) n

/-- Length of `rangeMap f start n`. -/
theorem length_rangeMap (f : Nat → Nat) : ∀ start n, (rangeMap f start n).length = n
  | _, 0 => rfl
  | start, n + 1 => congrArg Nat.succ (length_rangeMap f (start + 1) n)

/-- Memory heap owning every slot `≥ base` with value `f k`, and nothing below `base`. -/
def tailFromOf (f : Nat → Nat) (base : Nat) : Heap Nat Nat :=
  fun k => if k < base then none else some (f k)

private def iteOptElim {c : Prop} {a b : Option Nat} (N : Option Nat → Type) :
    (d : Decidable c) → (c → N a) → ((c → False) → N b) → N (@ite _ c d a b)
  | isTrue h, t, _ => t h
  | isFalse n, _, e => e n

private def tailOfStepSepAt (f : Nat → Nat) (base k : Nat) :
    PRSA.Join (PMap.single (A := fun _ : Nat => Nat) base (f base) k)
      (tailFromOf f (base + 1) k) (tailFromOf f base k) :=
  match (inferInstance : Decidable (k = base)) with
  | isTrue hEq =>
      Eq.rec (motive := fun x _ =>
        PRSA.Join (PMap.single (A := fun _ : Nat => Nat) base (f base) x)
          (tailFromOf f (base + 1) x) (tailFromOf f base x))
        (iteOptElim
          (fun c => PRSA.Join (PMap.single (A := fun _ : Nat => Nat) base (f base) base) c
            (tailFromOf f base base))
          (inferInstance : Decidable (base < base + 1))
          (fun _ =>
            iteOptElim
              (fun c => PRSA.Join (PMap.single (A := fun _ : Nat => Nat) base (f base) base)
                none c)
              (inferInstance : Decidable (base < base))
              (fun hlt => (Nat.lt_irrefl base hlt).elim)
              (fun _ =>
                Identity.transport (fun c => PRSA.Join c none (some (f base)))
                  (Heap.singleSelf base (f base)).symm .refl))
          (fun hnl => (hnl (Nat.lt_succ_self base)).elim))
        hEq.symm
  | isFalse hNe =>
      have hFree : PMap.single (A := fun _ : Nat => Nat) base (f base) k ≡ none :=
        Heap.singleOther (f base) (fun same => (hNe same.toEq).elim) _
      Identity.transport
        (fun c => PRSA.Join c (tailFromOf f (base + 1) k) (tailFromOf f base k))
        hFree.symm
        (iteOptElim
          (fun c => c ≡ tailFromOf f base k)
          (inferInstance : Decidable (k < base + 1))
          (fun hlt =>
            iteOptElim (fun c => none ≡ c) (inferInstance : Decidable (k < base))
              (fun _ => .refl)
              (fun hnl =>
                (hNe (Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_not_lt hnl))).elim))
          (fun hnl =>
            iteOptElim (fun c => some (f k) ≡ c) (inferInstance : Decidable (k < base))
              (fun hlt => (hnl (Nat.lt_trans hlt (Nat.lt_succ_self base))).elim)
              (fun _ => .refl)))

/-- Split `tailFromOf f base` into `MemCells base (rangeMap f base n) ∗ (· ≡ tailFromOf f (base + n))`. -/
def splitTailFromOf (f : Nat → Nat) : (base n : Nat) →
    PRSA.Star (MemCells base (rangeMap f base n)) (fun h => h ≡ tailFromOf f (base + n))
      (tailFromOf f base)
  | base, 0 =>
      { left := PRSA.unit
        right := tailFromOf f base
        px := PRSA.eqvRefl _
        sep := PRSA.idLeft _
        qx := .refl }
  | base, n + 1 =>
      let rest := splitTailFromOf f (base + 1) n
      let topSep : PRSA.Sep (PMap.single base (f base)) (tailFromOf f (base + 1))
          (tailFromOf f base) :=
        fun k => tailOfStepSepAt f base k
      let assocd := PRSA.assocLeft topSep rest.sep
      { left := assocd.1
        right := rest.right
        px :=
          { left := PMap.single base (f base)
            right := rest.left
            px := PRSA.eqvRefl _
            sep := assocd.2.1
            qx := rest.px }
        sep := assocd.2.2
        qx := Identity.transport (fun b => rest.right ≡ tailFromOf f b)
          (spillAddSuccComm base n).symm rest.qx }

private def tailFromOfZeroEqv (f : Nat → Nat) : PRSA.Eqv (tailFromOf f 0) (Heap.total f) :=
  fun k =>
    iteOptElim (fun c => c ≡ some (f k)) (inferInstance : Decidable (k < 0))
      (fun h => (Nat.not_lt_zero k h).elim)
      (fun _ => .refl)

/-- Split any total heap `Heap.total f` into `MemCells 0 (rangeMap f 0 n) ∗ (· ≡ tailFromOf f n)`. -/
def ofTotal (f : Nat → Nat) (n : Nat) :
    PRSA.Star (MemCells 0 (rangeMap f 0 n)) (fun h => h ≡ tailFromOf f n) (Heap.total f) :=
  starResp (tailFromOfZeroEqv f)
    (Identity.transport
      (fun b => PRSA.Star (MemCells 0 (rangeMap f 0 n)) (fun h => h ≡ tailFromOf f b)
        (tailFromOf f 0))
      (spillZeroAdd n)
      (splitTailFromOf f 0 n))

private def takeAppendDrop : (m : Nat) → (xs : List Nat) → xs.take m ++ xs.drop m ≡ xs
  | 0, _ => .refl
  | _ + 1, [] => .refl
  | m + 1, x :: xs => Identity.cong (x :: ·) (takeAppendDrop m xs)

private theorem length_take_of_le : ∀ {m : Nat} {xs : List Nat},
    m ≤ xs.length → (xs.take m).length = m
  | 0, _, _ => rfl
  | _ + 1, [], h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, _ :: _, h => congrArg Nat.succ (length_take_of_le (Nat.le_of_succ_le_succ h))

/-- Read the prefix `[0, m)` from a framed `MemCells 0 spill` region via `EvmState.memReadSlice`. -/
def readPrefix {spill : List Nat} {MemF : Heap Nat Nat → Type} {mh : Heap Nat Nat}
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh) (m : Nat) (hm : m ≤ spill.length) :
    EvmState.memReadSlice mh 0 m ≡ some (spill.take m) :=
  let hCells : MemCells 0 (spill.take m ++ spill.drop m) hMem.left :=
    Identity.transport (fun l => MemCells 0 l hMem.left) (takeAppendDrop m spill).symm hMem.px
  let sp := MemCells.split (spill.take m) (spill.drop m) hCells
  let hLeft : EvmState.memReadSlice hMem.left 0 (spill.take m).length ≡ some (spill.take m) :=
    EvmState.memReadSliceLocal sp.sep 0 (spill.take m).length (spill.take m)
      (MemCells.readSlice (spill.take m) sp.px)
  let hFull : EvmState.memReadSlice mh 0 (spill.take m).length ≡ some (spill.take m) :=
    EvmState.memReadSliceLocal hMem.sep 0 (spill.take m).length (spill.take m) hLeft
  Identity.transport (fun k => EvmState.memReadSlice mh 0 k ≡ some (spill.take m))
    (Identity.ofEq (length_take_of_le hm)) hFull

/-- Write a list of words `ws` starting at slot `base` into a memory heap `mh`. -/
def writeFrom (mh : Heap Nat Nat) : Nat → List Nat → Heap Nat Nat
  | _, [] => mh
  | base, w :: ws => writeFrom (PMap.set mh base w) (base + 1) ws

/-- Update a list `spill` by overwriting slots `base .. base + ws.length - 1` with `ws`. -/
def setFrom (spill : List Nat) : Nat → List Nat → List Nat
  | _, [] => spill
  | base, w :: ws => setFrom (spill.set base w) (base + 1) ws

private theorem length_set_eq_local : ∀ (xs : List Nat) (k v : Nat),
    (xs.set k v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, v => congrArg Nat.succ (length_set_eq_local xs k v)

/-- Length preservation of `setFrom`. -/
theorem length_setFrom : ∀ (spill : List Nat) (base : Nat) (ws : List Nat),
    (setFrom spill base ws).length = spill.length
  | _, _, [] => rfl
  | spill, base, w :: ws =>
      (length_setFrom (spill.set base w) (base + 1) ws).trans (length_set_eq_local spill base w)

private def nthD_set_lt : (xs : List Nat) → (b j v : Nat) → b < j →
    nthD (xs.set j v) b 0 ≡ nthD xs b 0
  | [], _, _, _, _ => .refl
  | _ :: _, 0, 0, _, h => False.elim (Nat.lt_irrefl 0 h)
  | _ :: _, 0, _ + 1, _, _ => .refl
  | _ :: _, _ + 1, 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: xs, b + 1, j + 1, v, h => nthD_set_lt xs b j v (Nat.lt_of_succ_lt_succ h)

private def nthD_set_eq : (xs : List Nat) → (j v : Nat) → j < xs.length →
    nthD (xs.set j v) j 0 ≡ v
  | [], _, _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _, _ => .refl
  | _ :: xs, j + 1, v, h => nthD_set_eq xs j v (Nat.lt_of_succ_lt_succ h)

private def nthD_setFrom_lt : (ws spill : List Nat) → (base b : Nat) → b < base →
    nthD (setFrom spill base ws) b 0 ≡ nthD spill b 0
  | [], _, _, _, _ => .refl
  | w :: ws, spill, base, b, h =>
      (nthD_setFrom_lt ws (spill.set base w) (base + 1) b
        (Nat.lt_trans h (Nat.lt_succ_self base))).trans (nthD_set_lt spill b base w h)

private def drop_cons_local : (xs : List Nat) → (k : Nat) → k < xs.length →
    xs.drop k ≡ nthD xs k 0 :: xs.drop (k + 1)
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _ => .refl
  | _ :: xs, k + 1, h => drop_cons_local xs k (Nat.lt_of_succ_lt_succ h)

/-- Overwriting slots `base .. base + ws.length - 1` sets that slice of `setFrom` to `ws`. -/
def setFrom_slice : (ws spill : List Nat) → (base : Nat) → base + ws.length ≤ spill.length →
    ((setFrom spill base ws).drop base).take ws.length ≡ ws
  | [], _, _, _ => .refl
  | w :: ws, spill, base, h =>
      have hlt : base < spill.length :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self base)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le ws.length)) base)) h
      have hlt' : base < (setFrom (spill.set base w) (base + 1) ws).length :=
        (length_setFrom (spill.set base w) (base + 1) ws).symm ▸
          (length_set_eq_local spill base w).symm ▸ hlt
      have hnext : (base + 1) + ws.length ≤ (spill.set base w).length := by
        rw [length_set_eq_local, Nat.succ_add]; exact h
      let hdrop := drop_cons_local (setFrom (spill.set base w) (base + 1) ws) base hlt'
      let hhead : nthD (setFrom (spill.set base w) (base + 1) ws) base 0 ≡ w :=
        (nthD_setFrom_lt ws (spill.set base w) (base + 1) base (Nat.lt_succ_self base)).trans
          (nthD_set_eq spill base w hlt)
      let ih := setFrom_slice ws (spill.set base w) (base + 1) hnext
      (Identity.cong (List.take (ws.length + 1)) hdrop).trans
        (Identity.cong₂ List.cons hhead ih)

/-- Overwriting slots `0 .. ws.length - 1` sets the prefix of `setFrom` to `ws`. -/
def setFrom_take_zero (ws spill : List Nat) (h : ws.length ≤ spill.length) :
    (setFrom spill 0 ws).take ws.length ≡ ws :=
  setFrom_slice ws spill 0 (by rw [Nat.zero_add]; exact h)

private def extractStoreOk {P : Heap Nat Nat → Type} {k v : Nat} {mh : Heap Nat Nat} :
    (c : Option Nat) → Heap.StoreOk P (Heap.storeOut c (PMap.set mh k v)) → P (PMap.set mh k v)
  | none, ok => ok.elim
  | some _, ok => ok

/-- Write `ws` into slots `base .. base + ws.length - 1` of a framed `MemCells 0 spill` region. -/
def writePrefix {MemF : Heap Nat Nat → Type} :
    (ws : List Nat) → (base : Nat) → {spill : List Nat} → {mh : Heap Nat Nat} →
    base + ws.length ≤ spill.length →
    PRSA.Star (MemCells 0 spill) MemF mh →
    PRSA.Star (MemCells 0 (setFrom spill base ws)) MemF (writeFrom mh base ws)
  | [], _, _, _, _, hMem => hMem
  | w :: ws, base, spill, mh, h, hMem =>
      have hlt : base < spill.length :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self base)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le ws.length)) base)) h
      have hnext : (base + 1) + ws.length ≤ (spill.set base w).length := by
        rw [length_set_eq_local, Nat.succ_add]; exact h
      let h1 : PRSA.Star (MemCells 0 (spill.set base w)) MemF (PMap.set mh base w) :=
        extractStoreOk (mh base) (MemCells.storeFramed hMem base w hlt)
      writePrefix ws (base + 1) hnext h1

/-- Reading a slot of `MemTotal` agrees with its value in a framed `MemCells 0 spill` region. -/
theorem memTotal_read {spill : List Nat} {MemF : Heap Nat Nat → Type}
    {mh : Heap Nat Nat} {mem : List Nat}
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh) (hM : MemTotal mh mem)
    {j : Nat} (hj : j < spill.length) :
    memRead mem j = nthD spill j 0 := by
  have hok : Heap.LoadOk (nthD spill j 0) (PRSA.Star (MemCells 0 spill) MemF)
      (Heap.loadOut (mh j) mh) := MemCells.loadFramed hMem j hj
  rw [hM j] at hok
  exact hok.1.toEq

end MemCells

/-! ### `MemStackRun` and lifting to `Bytecode.Goes` -/

/-- A step-by-step witness for a sequence of stack and spill-slot opcodes (`POP`, `DUP`, `SWAP`,
`PUSH0`, `PUSH`, `MLOAD`, `MSTORE`) operating on a stack `st` and a `K`-slot spill buffer
`spill`. -/
inductive MemStackRun (cd : CallData) :
    List Opcode → List Nat → List Nat → List Nat → List Nat → Type
  | nil (st spill : List Nat) :
      MemStackRun cd [] st spill st spill
  | consPure {o : Opcode} {c : List Opcode} {st st' st'' spill spill'' : List Nat} :
      o.kind ≡ .other →
      EvmState.pureStep cd o st ≡ .inr (.inr (none, st')) →
      MemStackRun cd c st' spill st'' spill'' →
      MemStackRun cd (o :: c) st spill st'' spill''
  | consMload {c : List Opcode} {a : Nat} {t st'' spill spill'' : List Nat} :
      a % 32 = 0 →
      a / 32 < spill.length →
      (nthD spill (a / 32) 0 :: t).length ≤ 1024 →
      MemStackRun cd c (nthD spill (a / 32) 0 :: t) spill st'' spill'' →
      MemStackRun cd (.mload :: c) (a :: t) spill st'' spill''
  | consMstore {c : List Opcode} {a v : Nat} {t st'' spill spill'' : List Nat} :
      a % 32 = 0 →
      a / 32 < spill.length →
      t.length ≤ 1024 →
      MemStackRun cd c t (spill.set (a / 32) v) st'' spill'' →
      MemStackRun cd (.mstore :: c) (a :: v :: t) spill st'' spill''

namespace MemStackRun

variable {cd : CallData}

/-- Number of opcodes executed by a `MemStackRun`. -/
def length {c : List Opcode} {st spill st' spill' : List Nat} :
    MemStackRun cd c st spill st' spill' → Nat
  | .nil _ _ => 0
  | .consPure _ _ r => r.length + 1
  | .consMload _ _ _ r => r.length + 1
  | .consMstore _ _ _ r => r.length + 1

/-- Sequential composition of two `MemStackRun` witnesses. -/
def append {c c' : List Opcode} {st spill st' spill' st'' spill'' : List Nat}
    (h : MemStackRun cd c st spill st' spill')
    (h' : MemStackRun cd c' st' spill' st'' spill'') :
    MemStackRun cd (c ++ c') st spill st'' spill'' :=
  match h, h' with
  | .nil _ _, h' => h'
  | .consPure hk hs r, h' => .consPure hk hs (r.append h')
  | .consMload hm hj hb r, h' => .consMload hm hj hb (r.append h')
  | .consMstore hm hj hb r, h' => .consMstore hm hj hb (r.append h')

end MemStackRun

/-- Lifting `MemStackRun` to a `Bytecode.Goes` over any memory frame `MemF` and storage `sh`. -/
def PointsAt.goes_memStackRun {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
    {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {addr : EvmLabel → Nat} {cd : CallData}
    {MemF : Heap Nat Nat → Type} {sh : Heap Nat Nat}
    {before f : List (Point evmTarget EvmLabel)} {c : List Opcode}
    {st spill st' spill' : List Nat} {mh : Heap Nat Nat}
    (hP : PointsAt b.listing before (EvmLower.plainPoints c ++ f))
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh)
    (hrun : MemStackRun cd c st spill st' spill') :
    (mh' : Heap Nat Nat) × PRSA.Star (MemCells 0 spill') MemF mh' ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (st, (mh, sh)))
        (Chain.start b (before.length + c.length) (st', (mh', sh))) :=
  match c, st, hP, hMem, hrun with
  | [], _, _, hMem, .nil _ _ => ⟨mh, hMem, Bytecode.Goes.refl _⟩
  | o :: c, st, hP, hMem, .consPure hk hs rest =>
      let step := Bytecode.goes_plain (addr := addr) (sem := evmSemantics cd) hP.head
        (evmSemantics_plain_pure hk hs)
      let recRes := hP.tail.goes_memStackRun (addr := addr) (sh := sh) hMem rest
      let hTailLen : (before ++ [Point.plain o]).length ≡ before.length + 1 :=
        lengthAppend before [Point.plain o]
      let gTail := Identity.transport
        (fun k => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b k (_, (mh, sh)))
          (Chain.start b (k + c.length) (st', (recRes.1, sh))))
        hTailLen recRes.2.2
      ⟨recRes.1, recRes.2.1,
        Identity.transport
          (fun n => Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length (st, (mh, sh)))
            (Chain.start b n (st', (recRes.1, sh))))
          (spillAddSuccComm before.length c.length).symm
          (step.trans gTail)⟩
  | .mload :: c, a :: t, hP, hMem, .consMload hmod hj hb rest =>
      let s := mloadStep_memCells (cd := cd) (sh := sh) hMem hmod hj hb
      let step := Bytecode.goes_plain (addr := addr) (sem := evmSemantics cd) hP.head s.2.2
      let recRes := hP.tail.goes_memStackRun (addr := addr) (sh := sh) s.2.1 rest
      let hTailLen : (before ++ [Point.plain Opcode.mload]).length ≡ before.length + 1 :=
        lengthAppend before [Point.plain Opcode.mload]
      let gTail := Identity.transport
        (fun k => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b k (_, (s.1, sh)))
          (Chain.start b (k + c.length) (st', (recRes.1, sh))))
        hTailLen recRes.2.2
      ⟨recRes.1, recRes.2.1,
        Identity.transport
          (fun n => Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length (a :: t, (mh, sh)))
            (Chain.start b n (st', (recRes.1, sh))))
          (spillAddSuccComm before.length c.length).symm
          (step.trans gTail)⟩
  | .mstore :: c, a :: v :: t, hP, hMem, .consMstore hmod hj hb rest =>
      let s := mstoreStep_memCells (cd := cd) (sh := sh) hMem hmod hj hb
      let step := Bytecode.goes_plain (addr := addr) (sem := evmSemantics cd) hP.head s.2.2
      let recRes := hP.tail.goes_memStackRun (addr := addr) (sh := sh) s.2.1 rest
      let hTailLen : (before ++ [Point.plain Opcode.mstore]).length ≡ before.length + 1 :=
        lengthAppend before [Point.plain Opcode.mstore]
      let gTail := Identity.transport
        (fun k => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b k (_, (s.1, sh)))
          (Chain.start b (k + c.length) (st', (recRes.1, sh))))
        hTailLen recRes.2.2
      ⟨recRes.1, recRes.2.1,
        Identity.transport
          (fun n => Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length (a :: v :: t, (mh, sh)))
            (Chain.start b n (st', (recRes.1, sh))))
          (spillAddSuccComm before.length c.length).symm
          (step.trans gTail)⟩

/-! ### Constructive `MemMatches` and `runMemSymRun` validator -/

/-- Pointwise agreement between symbolic spill memory `ms` and concrete spill words `vs`. -/
inductive MemMatches (srcAll : List Nat) : List (Option SymWord) → List Nat → Type
  | nil : MemMatches srcAll [] []
  | consNone {ms : List (Option SymWord)} {v : Nat} {vs : List Nat} :
      MemMatches srcAll ms vs → MemMatches srcAll (none :: ms) (v :: vs)
  | consSome {w : SymWord} {ms : List (Option SymWord)} {v : Nat} {vs : List Nat} :
      v ≡ w.eval srcAll → MemMatches srcAll ms vs →
      MemMatches srcAll (some w :: ms) (v :: vs)

private theorem memMatches_len {srcAll : List Nat} :
    ∀ {ms : List (Option SymWord)} {vs : List Nat}, MemMatches srcAll ms vs → ms.length = vs.length
  | _, _, .nil => rfl
  | _, _, .consNone h => congrArg Nat.succ (memMatches_len h)
  | _, _, .consSome _ h => congrArg Nat.succ (memMatches_len h)

private def memMatches_get {srcAll : List Nat} :
    {ms : List (Option SymWord)} → {vs : List Nat} → MemMatches srcAll ms vs →
    (j : Nat) → {w : SymWord} → nth? ms j = some (some w) →
    (j < vs.length) ×' (nthD vs j 0 ≡ w.eval srcAll)
  | _, _, .nil, _, _, h => False.elim (by cases h)
  | _, _, .consNone _, 0, _, h => False.elim (by cases h)
  | _, _, .consSome hv _, 0, _, h =>
      ⟨Nat.zero_lt_succ _, hv.trans (Identity.cong (SymWord.eval srcAll)
        (Identity.ofEq (Option.some.inj (Option.some.inj h))))⟩
  | _, _, .consNone hm, j + 1, _, h =>
      let r := memMatches_get hm j h
      ⟨Nat.succ_lt_succ r.1, r.2⟩
  | _, _, .consSome _ hm, j + 1, _, h =>
      let r := memMatches_get hm j h
      ⟨Nat.succ_lt_succ r.1, r.2⟩

private def memMatches_set {srcAll : List Nat} (w : SymWord) :
    {ms : List (Option SymWord)} → {vs : List Nat} → MemMatches srcAll ms vs →
    (j : Nat) → j < ms.length →
    MemMatches srcAll (ms.set j (some w)) (vs.set j (w.eval srcAll))
  | _, _, .nil, _, h => False.elim (Nat.not_lt_zero _ h)
  | _, _, .consNone hm, 0, _ => .consSome .refl hm
  | _, _, .consSome _ hm, 0, _ => .consSome .refl hm
  | _, _, .consNone hm, j + 1, h => .consNone (memMatches_set w hm j (Nat.lt_of_succ_lt_succ h))
  | _, _, .consSome hv hm, j + 1, h =>
      .consSome hv (memMatches_set w hm j (Nat.lt_of_succ_lt_succ h))

private def memMatches_take_src {srcAll : List Nat} :
    {ms : List (Option SymWord)} → {vs : List Nat} → MemMatches srcAll ms vs →
    (idxs : List Nat) → ms.take idxs.length = idxs.map (fun i => some (.src i)) →
    vs.take idxs.length ≡ gather srcAll idxs
  | _, _, _, [], _ => .refl
  | _, _, .nil, _ :: _, h => False.elim (by cases h)
  | _, _, .consNone _, _ :: _, h => False.elim (by cases h)
  | _, _, .consSome hv hm, i :: idxs, h =>
      have hw : _ = SymWord.src i := Option.some.inj (List.cons.inj h).1
      have htail := (List.cons.inj h).2
      Identity.cong₂ List.cons
        (hv.trans (Identity.cong (SymWord.eval srcAll) (Identity.ofEq hw)))
        (memMatches_take_src hm idxs htail)

private theorem length_initSymMem : ∀ K nStk nMem, (initSymMem K nStk nMem).length = K
  | 0, _, _ => rfl
  | K + 1, nStk, 0 => congrArg Nat.succ (length_initSymMem K nStk 0)
  | K + 1, nStk, nMem + 1 => congrArg Nat.succ (length_initSymMem K (nStk + 1) nMem)

private theorem length_initSymStk : ∀ start n, (initSymStk start n).length = n
  | _, 0 => rfl
  | start, n + 1 => congrArg Nat.succ (length_initSymStk (start + 1) n)

private def eval_initSymStk (srcAll : List Nat) :
    (start n : Nat) → start + n ≤ srcAll.length →
    (initSymStk start n).map (SymWord.eval srcAll) ≡ (srcAll.drop start).take n
  | _, 0, _ => .refl
  | start, n + 1, h =>
      have hlt : start < srcAll.length :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self start)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le n)) start)) h
      have hnext : (start + 1) + n ≤ srcAll.length := by
        rw [Nat.succ_add]; exact h
      let ih := eval_initSymStk srcAll (start + 1) n hnext
      let hd := MemCells.drop_cons_local srcAll start hlt
      (Identity.cong (nthD srcAll start 0 :: ·) ih).trans
        (Identity.cong (List.take (n + 1)) hd.symm)

private def eval_src_map (srcAll : List Nat) :
    (idxs : List Nat) → (idxs.map SymWord.src).map (SymWord.eval srcAll) ≡ gather srcAll idxs
  | [] => .refl
  | i :: idxs => Identity.cong (nthD srcAll i 0 :: ·) (eval_src_map srcAll idxs)

private def memMatches_init (srcAll : List Nat) :
    (K nStk nMem : Nat) → (spill : List Nat) →
    spill.length = K → nMem ≤ K → nStk + nMem ≤ srcAll.length →
    spill.take nMem ≡ (srcAll.drop nStk).take nMem →
    MemMatches srcAll (initSymMem K nStk nMem) spill
  | 0, _, _, [], _, _, _, _ => .nil
  | 0, _, _, _ :: _, hlen, _, _, _ => False.elim (by cases hlen)
  | _ + 1, _, _, [], hlen, _, _, _ => False.elim (by cases hlen)
  | K + 1, nStk, 0, _ :: spill, hlen, _, hsrc, _ =>
      .consNone (memMatches_init srcAll K nStk 0 spill (Nat.succ.inj hlen) (Nat.zero_le _) hsrc .refl)
  | K + 1, nStk, nMem + 1, v :: spill, hlen, hmem, hsrc, htake =>
      have hlt : nStk < srcAll.length :=
        Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self nStk)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le nMem)) nStk)) hsrc
      have hnext : (nStk + 1) + nMem ≤ srcAll.length := by
        rw [Nat.succ_add]; exact hsrc
      let hpair : v :: spill.take nMem ≡ nthD srcAll nStk 0 :: (srcAll.drop (nStk + 1)).take nMem :=
        htake.trans (Identity.cong (List.take (nMem + 1)) (MemCells.drop_cons_local srcAll nStk hlt))
      .consSome (Identity.cong (fun l => nthD l 0 0) hpair)
        (memMatches_init srcAll K (nStk + 1) nMem spill (Nat.succ.inj hlen)
          (Nat.le_of_succ_le_succ hmem) hnext (Identity.cong List.tail hpair))

private theorem spill_maxNat_ge_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue h => rw [if_pos h]; exact h
  | isFalse h => rw [if_neg h]; exact Nat.le_refl a

private theorem spill_maxNat_ge_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue h => rw [if_pos h]; exact Nat.le_refl b
  | isFalse h =>
      rw [if_neg h]
      cases Nat.lt_or_ge b a with
      | inl hlt => exact Nat.le_of_lt hlt
      | inr hge => exact False.elim (h hge)

private theorem spill_length_set_eq {α : Type} : ∀ (xs : List α) (k : Nat) (v : α),
    (xs.set k v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, v => congrArg Nat.succ (spill_length_set_eq xs k v)

private theorem length_exchangeList_eq {α : Type} : ∀ {xs ys : List α} {k : Nat},
    exchangeList xs k = some ys → ys.length = xs.length
  | [], _, _, h => nomatch h
  | a :: t, ys, k, h => by
      dsimp only [exchangeList] at h
      cases hv : nth? t k with
      | none => rw [hv] at h; cases h
      | some v =>
          rw [hv] at h
          cases h
          exact congrArg Nat.succ (spill_length_set_eq t k a)

private theorem set_map_eq {α β : Type} (f : α → β) (a : α) :
    ∀ (xs : List α) (k : Nat), (xs.map f).set k (f a) = (xs.set k a).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => congrArg (_ :: ·) (set_map_eq f a xs k)

private theorem exchange_map_eq (f : SymWord → Nat) :
    ∀ (xs : List SymWord) (k : Nat) (ys : List SymWord),
      exchangeList xs k = some ys → exchange (xs.map f) k = some (ys.map f)
  | [], _, _, h => nomatch h
  | a :: t, k, ys, h => by
      dsimp only [exchangeList] at h
      cases hv : nth? t k with
      | none => rw [hv] at h; cases h
      | some v =>
          rw [hv] at h
          cases h
          show (nth? (t.map f) k).map (fun w => w :: (t.map f).set k (f a)) = _
          rw [nth?_map_eq f t k, hv, set_map_eq f a t k]
          rfl

private theorem stepMemSym_inv {K : Nat} {o : Opcode}
    {stk stk' : List SymWord} {ms ms' : List (Option SymWord)}
    (h : stepMemSym K o (stk, ms) = some (stk', ms')) :
    stk'.length = nextMemDepth o stk.length ∧ ms'.length = ms.length := by
  cases o with
  | pop =>
      cases stk with
      | nil => cases h
      | cons _ _ => cases h; exact ⟨rfl, rfl⟩
  | dup k =>
      dsimp only [stepMemSym] at h
      cases hnth : nth? stk k.val with
      | none => rw [hnth] at h; cases h
      | some _ => rw [hnth] at h; cases h; exact ⟨rfl, rfl⟩
  | swap k =>
      dsimp only [stepMemSym] at h
      cases hex : exchangeList stk k.val with
      | none => rw [hex] at h; cases h
      | some _ => rw [hex] at h; cases h; exact ⟨length_exchangeList_eq hex, rfl⟩
  | push0 => cases h; exact ⟨rfl, rfl⟩
  | push _ _ => cases h; exact ⟨rfl, rfl⟩
  | mload =>
      cases stk with
      | nil => cases h
      | cons hd t =>
          cases hd with
          | src _ => cases h
          | lit a =>
              dsimp only [stepMemSym] at h
              cases (inferInstance : Decidable (a % 32 = 0 ∧ a / 32 < K)) with
              | isFalse hno => rw [if_neg hno] at h; cases h
              | isTrue hok =>
                  rw [if_pos hok] at h
                  cases hnth : nth? ms (a / 32) with
                  | none => rw [hnth] at h; cases h
                  | some opt =>
                      rw [hnth] at h
                      cases opt with
                      | none => cases h
                      | some _ => cases h; exact ⟨rfl, rfl⟩
  | mstore =>
      cases stk with
      | nil => cases h
      | cons hd t =>
          cases hd with
          | src _ => cases h
          | lit a =>
              cases t with
              | nil => cases h
              | cons w t' =>
                  dsimp only [stepMemSym] at h
                  cases (inferInstance : Decidable (a % 32 = 0 ∧ a / 32 < K)) with
                  | isFalse hno => rw [if_neg hno] at h; cases h
                  | isTrue hok =>
                      rw [if_pos hok] at h
                      cases h
                      exact ⟨rfl, spill_length_set_eq ms (a / 32) (some w)⟩
  | stop | add | mul | sub | div | mod | lt | gt | eq | iszero | callvalue | calldataload
  | calldatasize | sload | sstore | jump | jumpi | jumpdest | ret | revert => cases h

private theorem peakMemSym_ge : ∀ (ops : List Opcode) (d : Nat), d ≤ peakMemSym ops d
  | [], _ => Nat.le_refl _
  | _ :: _, _ => spill_maxNat_ge_left _ _

private def stepMemSymRun {cd : CallData} {K : Nat} {srcAll : List Nat}
    (o : Opcode) (stk stk' : List SymWord) (ms ms' : List (Option SymWord))
    (spill : List Nat) (hmsK : ms.length = K) (hm : MemMatches srcAll ms spill)
    (hstep : stepMemSym K o (stk, ms) = some (stk', ms'))
    (hstk' : stk'.length ≤ 1024) :
    (spill' : List Nat) × MemMatches srcAll ms' spill' ×
      MemStackRun cd [o] (stk.map (SymWord.eval srcAll)) spill
        (stk'.map (SymWord.eval srcAll)) spill' :=
  let ev := SymWord.eval srcAll
  match o, hstep with
  | .pop, h =>
      match stk, h with
      | [], h => False.elim (by cases h)
      | a :: t, h =>
          have hpair := Option.some.inj h
          have hS : t = stk' := congrArg Prod.fst hpair
          have hM : ms = ms' := congrArg Prod.snd hpair
          have hb : (t.map ev).length ≤ 1024 := by
            rw [length_map_eq, hS]; exact hstk'
          ⟨spill, Eq.rec (motive := fun m _ => MemMatches srcAll m spill) hm hM,
            Eq.rec (motive := fun s _ =>
              MemStackRun cd [.pop] (ev a :: t.map ev) spill (s.map ev) spill)
              (.consPure .refl (EvmState.pureStep_next (m' := ⟨1, t.map ev, [], 0, fun _ => 0⟩)
                .refl hb) (.nil _ _)) hS⟩
  | .dup k, h =>
      match hnth : nth? stk k.val with
      | none => False.elim (by dsimp only [stepMemSym] at h; rw [hnth] at h; cases h)
      | some w =>
          have hpair : (w :: stk, ms) = (stk', ms') := by
            dsimp only [stepMemSym] at h; rw [hnth] at h; exact Option.some.inj h
          have hS : w :: stk = stk' := congrArg Prod.fst hpair
          have hM : ms = ms' := congrArg Prod.snd hpair
          have hb : (ev w :: stk.map ev).length ≤ 1024 := by
            show (stk.map ev).length + 1 ≤ 1024
            rw [length_map_eq]
            exact Nat.le_trans (Nat.le_of_eq (congrArg List.length hS)) hstk'
          have hnth' : nth? (stk.map ev) k.val = some (ev w) := by
            rw [nth?_map_eq ev stk k.val, hnth]; rfl
          ⟨spill, Eq.rec (motive := fun m _ => MemMatches srcAll m spill) hm hM,
            Eq.rec (motive := fun s _ =>
              MemStackRun cd [.dup k] (stk.map ev) spill (s.map ev) spill)
              (.consPure .refl
                (EvmState.pureStep_next (m' := ⟨1, ev w :: stk.map ev, [], 0, fun _ => 0⟩)
                  (Identity.cong
                    (fun o : Option Nat =>
                      o.map fun x => Machine.advance ⟨0, stk.map ev, [], 0, fun _ => 0⟩ (x :: stk.map ev))
                    (Identity.ofEq hnth'))
                  hb)
                (.nil _ _)) hS⟩
  | .swap k, h =>
      match hex : exchangeList stk k.val with
      | none => False.elim (by dsimp only [stepMemSym] at h; rw [hex] at h; cases h)
      | some s₁ =>
          have hpair : (s₁, ms) = (stk', ms') := by
            dsimp only [stepMemSym] at h; rw [hex] at h; exact Option.some.inj h
          have hS : s₁ = stk' := congrArg Prod.fst hpair
          have hM : ms = ms' := congrArg Prod.snd hpair
          have hex' := exchange_map_eq ev stk k.val s₁ hex
          have hb : (s₁.map ev).length ≤ 1024 := by
            rw [length_map_eq, hS]; exact hstk'
          ⟨spill, Eq.rec (motive := fun m _ => MemMatches srcAll m spill) hm hM,
            Eq.rec (motive := fun s _ =>
              MemStackRun cd [.swap k] (stk.map ev) spill (s.map ev) spill)
              (.consPure .refl
                (EvmState.pureStep_next (m' := ⟨1, s₁.map ev, [], 0, fun _ => 0⟩)
                  (Identity.cong
                    (fun o : Option (List Nat) =>
                      o.map (Machine.advance ⟨0, stk.map ev, [], 0, fun _ => 0⟩))
                    (Identity.ofEq hex'))
                  hb)
                (.nil _ _)) hS⟩
  | .push0, h =>
      have hpair := Option.some.inj h
      have hS : .lit 0 :: stk = stk' := congrArg Prod.fst hpair
      have hM : ms = ms' := congrArg Prod.snd hpair
      have hb : (0 :: stk.map ev).length ≤ 1024 := by
        show (stk.map ev).length + 1 ≤ 1024
        rw [length_map_eq]
        exact Nat.le_trans (Nat.le_of_eq (congrArg List.length hS)) hstk'
      ⟨spill, Eq.rec (motive := fun m _ => MemMatches srcAll m spill) hm hM,
        Eq.rec (motive := fun s _ =>
          MemStackRun cd [.push0] (stk.map ev) spill (s.map ev) spill)
          (.consPure .refl
            (EvmState.pureStep_next (m' := ⟨1, 0 :: stk.map ev, [], 0, fun _ => 0⟩) .refl hb)
            (.nil _ _)) hS⟩
  | .push w v, h =>
      have hpair := Option.some.inj h
      have hS : .lit (v % 256 ^ (w.val + 1)) :: stk = stk' := congrArg Prod.fst hpair
      have hM : ms = ms' := congrArg Prod.snd hpair
      have hb : (v % 256 ^ (w.val + 1) :: stk.map ev).length ≤ 1024 := by
        show (stk.map ev).length + 1 ≤ 1024
        rw [length_map_eq]
        exact Nat.le_trans (Nat.le_of_eq (congrArg List.length hS)) hstk'
      ⟨spill, Eq.rec (motive := fun m _ => MemMatches srcAll m spill) hm hM,
        Eq.rec (motive := fun s _ =>
          MemStackRun cd [.push w v] (stk.map ev) spill (s.map ev) spill)
          (.consPure .refl
            (EvmState.pureStep_next
              (m' := ⟨1, v % 256 ^ (w.val + 1) :: stk.map ev, [], 0, fun _ => 0⟩) .refl hb)
            (.nil _ _)) hS⟩
  | .mload, h =>
      match stk, h with
      | .lit a :: t, h =>
          match (inferInstance : Decidable (a % 32 = 0 ∧ a / 32 < K)) with
          | isFalse hno => False.elim (by dsimp only [stepMemSym] at h; rw [if_neg hno] at h; cases h)
          | isTrue hok =>
              match hnth : nth? ms (a / 32) with
              | none => False.elim (by dsimp only [stepMemSym] at h; rw [if_pos hok, hnth] at h; cases h)
              | some none => False.elim (by dsimp only [stepMemSym] at h; rw [if_pos hok, hnth] at h; cases h)
              | some (some w) =>
                  have hpair : (w :: t, ms) = (stk', ms') := by
                    dsimp only [stepMemSym] at h; rw [if_pos hok, hnth] at h
                    exact Option.some.inj h
                  have hS : w :: t = stk' := congrArg Prod.fst hpair
                  have hM : ms = ms' := congrArg Prod.snd hpair
                  let found := memMatches_get hm (a / 32) hnth
                  have hb : (nthD spill (a / 32) 0 :: t.map ev).length ≤ 1024 := by
                    show (t.map ev).length + 1 ≤ 1024
                    rw [length_map_eq]
                    exact Nat.le_trans (Nat.le_of_eq (congrArg List.length hS)) hstk'
                  let stepRun : MemStackRun cd [.mload] (a :: t.map ev) spill (ev w :: t.map ev) spill :=
                    Identity.transport
                      (fun val => MemStackRun cd [.mload] (a :: t.map ev) spill (val :: t.map ev) spill)
                      found.2
                      (.consMload hok.1 found.1 hb (.nil _ _))
                  ⟨spill, Eq.rec (motive := fun m _ => MemMatches srcAll m spill) hm hM,
                    Eq.rec (motive := fun s _ =>
                      MemStackRun cd [.mload] (a :: t.map ev) spill (s.map ev) spill)
                      stepRun hS⟩
      | [], h => False.elim (by cases h)
      | .src _ :: _, h => False.elim (by cases h)
  | .mstore, h =>
      match stk, h with
      | .lit a :: w :: t, h =>
          match (inferInstance : Decidable (a % 32 = 0 ∧ a / 32 < K)) with
          | isFalse hno => False.elim (by dsimp only [stepMemSym] at h; rw [if_neg hno] at h; cases h)
          | isTrue hok =>
              have hpair : (t, ms.set (a / 32) (some w)) = (stk', ms') := by
                dsimp only [stepMemSym] at h; rw [if_pos hok] at h
                exact Option.some.inj h
              have hS : t = stk' := congrArg Prod.fst hpair
              have hM : ms.set (a / 32) (some w) = ms' := congrArg Prod.snd hpair
              have hjms : a / 32 < ms.length := hmsK.symm ▸ hok.2
              have hjspill : a / 32 < spill.length := (memMatches_len hm).symm ▸ hjms
              have hb : (t.map ev).length ≤ 1024 := by
                rw [length_map_eq, hS]; exact hstk'
              let hm' := memMatches_set w hm (a / 32) hjms
              ⟨spill.set (a / 32) (ev w),
                Eq.rec (motive := fun m _ => MemMatches srcAll m (spill.set (a / 32) (ev w))) hm' hM,
                Eq.rec (motive := fun s _ =>
                  MemStackRun cd [.mstore] (a :: ev w :: t.map ev) spill
                    (s.map ev) (spill.set (a / 32) (ev w)))
                  (.consMstore hok.1 hjspill hb (.nil _ _)) hS⟩
      | [], h => False.elim (by cases h)
      | .src _ :: _, h => False.elim (by cases h)
      | [.lit _], h => False.elim (by cases h)
  | .stop, h => False.elim (by cases h)
  | .add, h => False.elim (by cases h)
  | .mul, h => False.elim (by cases h)
  | .sub, h => False.elim (by cases h)
  | .div, h => False.elim (by cases h)
  | .mod, h => False.elim (by cases h)
  | .lt, h => False.elim (by cases h)
  | .gt, h => False.elim (by cases h)
  | .eq, h => False.elim (by cases h)
  | .iszero, h => False.elim (by cases h)
  | .callvalue, h => False.elim (by cases h)
  | .calldataload, h => False.elim (by cases h)
  | .calldatasize, h => False.elim (by cases h)
  | .sload, h => False.elim (by cases h)
  | .sstore, h => False.elim (by cases h)
  | .jump, h => False.elim (by cases h)
  | .jumpi, h => False.elim (by cases h)
  | .jumpdest, h => False.elim (by cases h)
  | .ret, h => False.elim (by cases h)
  | .revert, h => False.elim (by cases h)

/-- Constructive `MemStackRun` witness for any opcode sequence validated by `runMemSym` within
`peakMemSym ≤ 1024`. -/
def runMemSymRun {cd : CallData} {K : Nat} {srcAll : List Nat} :
    (ops : List Opcode) →
    (stk dstStk : List SymWord) → (ms dstMs : List (Option SymWord)) →
    (spill : List Nat) →
    ms.length = K →
    MemMatches srcAll ms spill →
    runMemSym K ops (stk, ms) = some (dstStk, dstMs) →
    peakMemSym ops stk.length ≤ 1024 →
    (spill' : List Nat) × MemMatches srcAll dstMs spill' ×
      MemStackRun cd ops (stk.map (SymWord.eval srcAll)) spill
        (dstStk.map (SymWord.eval srcAll)) spill'
  | [], stk, dstStk, ms, dstMs, spill, _, hm, h, _ =>
      have hpair := Option.some.inj h
      have hS : stk = dstStk := congrArg Prod.fst hpair
      have hM : ms = dstMs := congrArg Prod.snd hpair
      ⟨spill, Eq.rec (motive := fun m _ => MemMatches srcAll m spill) hm hM,
        Eq.rec (motive := fun s _ =>
          MemStackRun cd [] (stk.map (SymWord.eval srcAll)) spill
            (s.map (SymWord.eval srcAll)) spill)
          (.nil _ _) hS⟩
  | o :: ops, stk, dstStk, ms, dstMs, spill, hmsK, hm, h, hpeak =>
      match hstep : stepMemSym K o (stk, ms) with
      | none => False.elim (by unfold runMemSym at h; rw [hstep] at h; cases h)
      | some (stk₁, ms₁) =>
          have hrest : runMemSym K ops (stk₁, ms₁) = some (dstStk, dstMs) := by
            unfold runMemSym at h; rw [hstep] at h; exact h
          have hinv := stepMemSym_inv hstep
          have hpeak' : peakMemSym ops stk₁.length ≤ 1024 :=
            hinv.1 ▸ Nat.le_trans (spill_maxNat_ge_right stk.length _) hpeak
          have hstk₁ : stk₁.length ≤ 1024 := Nat.le_trans (peakMemSym_ge ops stk₁.length) hpeak'
          let step1 := stepMemSymRun (cd := cd) o stk stk₁ ms ms₁ spill hmsK hm hstep hstk₁
          let rest := runMemSymRun ops stk₁ dstStk ms₁ dstMs step1.1 (hinv.2.trans hmsK)
            step1.2.1 hrest hpeak'
          ⟨rest.1, rest.2.1, step1.2.2.append rest.2.2⟩

private theorem runMemSym_mem_len {K : Nat} :
    ∀ {ops : List Opcode} {stk dstStk : List SymWord} {ms dstMs : List (Option SymWord)},
      runMemSym K ops (stk, ms) = some (dstStk, dstMs) → dstMs.length = ms.length
  | [], _, _, _, _, h => congrArg List.length (congrArg Prod.snd (Option.some.inj h)).symm
  | o :: ops, stk, dstStk, ms, dstMs, h => by
      unfold runMemSym at h
      cases hstep : stepMemSym K o (stk, ms) with
      | none => rw [hstep] at h; cases h
      | some s₁ =>
          rw [hstep] at h
          exact (runMemSym_mem_len h).trans (stepMemSym_inv hstep).2

/-- End-to-end constructive witness for `spillShuffle`: transforms `(srcAll.take nStk, spill)` into
`(gather srcAll dstStkIdxs, spill')` with `spill'.length = K` and
`spill'.take dstMemIdxs.length ≡ gather srcAll dstMemIdxs`. -/
def spillShuffleRun {cd : CallData} {K nStk nMem : Nat}
    {srcAll spill dstStkIdxs dstMemIdxs : List Nat} {ops : List Opcode}
    (h : spillShuffle K nStk nMem dstStkIdxs dstMemIdxs = some ops)
    (hsrc : nStk + nMem ≤ srcAll.length)
    (hspillLen : spill.length = K)
    (hspillTake : spill.take nMem ≡ (srcAll.drop nStk).take nMem) :
    (spill' : List Nat) ×
      (spill'.length = K) ×'
      (spill'.take dstMemIdxs.length ≡ gather srcAll dstMemIdxs) ×
      MemStackRun cd ops (srcAll.take nStk) spill (gather srcAll dstStkIdxs) spill' :=
  match (inferInstance : Decidable (nMem ≤ K ∧ dstMemIdxs.length ≤ K)) with
  | isFalse hno => False.elim (by unfold spillShuffle at h; rw [if_neg hno] at h; cases h)
  | isTrue hbounds =>
      have h1 : (match synthSpillShuffle nStk nMem dstStkIdxs dstMemIdxs with
          | none => none
          | some ops =>
              match runMemSym K ops (initSymStk 0 nStk, initSymMem K nStk nMem) with
              | none => none
              | some (stk₁, mem₁) =>
                  if stk₁ = dstStkIdxs.map .src ∧
                     mem₁.take dstMemIdxs.length = dstMemIdxs.map (fun i => some (.src i)) ∧
                     peakMemSym ops nStk ≤ 1024 then
                    some ops
                  else none) = some ops := by
        unfold spillShuffle at h; rw [if_pos hbounds] at h; exact h
      match hsyn : synthSpillShuffle nStk nMem dstStkIdxs dstMemIdxs with
      | none => False.elim (by rw [hsyn] at h1; cases h1)
      | some c =>
          have h2 : (match runMemSym K c (initSymStk 0 nStk, initSymMem K nStk nMem) with
              | none => none
              | some (stk₁, mem₁) =>
                  if stk₁ = dstStkIdxs.map .src ∧
                     mem₁.take dstMemIdxs.length = dstMemIdxs.map (fun i => some (.src i)) ∧
                     peakMemSym c nStk ≤ 1024 then
                    some c
                  else none) = some ops := by
            rw [hsyn] at h1; exact h1
          match hrun : runMemSym K c (initSymStk 0 nStk, initSymMem K nStk nMem) with
          | none => False.elim (by rw [hrun] at h2; cases h2)
          | some (stk₁, mem₁) =>
              have h3 : (if stk₁ = dstStkIdxs.map .src ∧
                     mem₁.take dstMemIdxs.length = dstMemIdxs.map (fun i => some (.src i)) ∧
                     peakMemSym c nStk ≤ 1024 then
                    some c
                  else none) = some ops := by
                rw [hrun] at h2; exact h2
              match (inferInstance : Decidable (stk₁ = dstStkIdxs.map .src ∧
                  mem₁.take dstMemIdxs.length = dstMemIdxs.map (fun i => some (.src i)) ∧
                  peakMemSym c nStk ≤ 1024)) with
              | isFalse hbad => False.elim (by rw [if_neg hbad] at h3; cases h3)
              | isTrue hok =>
                  have hc : c = ops := by
                    rw [if_pos hok] at h3; exact Option.some.inj h3
                  let hm₀ := memMatches_init srcAll K nStk nMem spill hspillLen hbounds.1 hsrc hspillTake
                  have hpeak : peakMemSym c (initSymStk 0 nStk).length ≤ 1024 :=
                    (length_initSymStk 0 nStk).symm ▸ hok.2.2
                  let res := runMemSymRun (cd := cd) c (initSymStk 0 nStk) stk₁
                    (initSymMem K nStk nMem) mem₁ spill (length_initSymMem K nStk nMem)
                    hm₀ hrun hpeak
                  have hlen' : res.1.length = K :=
                    (memMatches_len res.2.1).symm.trans
                      ((runMemSym_mem_len hrun).trans (length_initSymMem K nStk nMem))
                  have hstk0Le : 0 + nStk ≤ srcAll.length := by
                    rw [Nat.zero_add]
                    exact Nat.le_trans (Nat.le_add_right nStk nMem) hsrc
                  let hInitStk : (initSymStk 0 nStk).map (SymWord.eval srcAll) ≡ srcAll.take nStk :=
                    eval_initSymStk srcAll 0 nStk hstk0Le
                  let hDstStk : stk₁.map (SymWord.eval srcAll) ≡ gather srcAll dstStkIdxs :=
                    (Identity.cong (List.map (SymWord.eval srcAll)) (Identity.ofEq hok.1)).trans
                      (eval_src_map srcAll dstStkIdxs)
                  let run1 : MemStackRun cd c (srcAll.take nStk) spill
                      (gather srcAll dstStkIdxs) res.1 :=
                    Identity.transport
                      (fun st0 => MemStackRun cd c st0 spill (gather srcAll dstStkIdxs) res.1)
                      hInitStk
                      (Identity.transport
                        (fun st1 => MemStackRun cd c
                          ((initSymStk 0 nStk).map (SymWord.eval srcAll)) spill st1 res.1)
                        hDstStk res.2.2)
                  ⟨res.1, hlen', memMatches_take_src res.2.1 dstMemIdxs hok.2.1,
                    Eq.rec (motive := fun xs _ =>
                      MemStackRun cd xs (srcAll.take nStk) spill (gather srcAll dstStkIdxs) res.1)
                      run1 hc⟩

/-- Execute a validated `spillShuffle` inside a typed bytecode over `PRSA.Star (MemCells 0 spill) MemF`. -/
def PointsAt.goes_spillShuffle {ψ₁ ψ₂ : List Entry} {I : Intf EvmLabel}
    {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ I} {addr : EvmLabel → Nat} {cd : CallData}
    {MemF : Heap Nat Nat → Type} {sh : Heap Nat Nat}
    {before f : List (Point evmTarget EvmLabel)} {K nStk nMem : Nat}
    {srcAll spill dstStkIdxs dstMemIdxs : List Nat} {sc : List Opcode} {mh : Heap Nat Nat}
    (hP : PointsAt b.listing before (EvmLower.plainPoints sc ++ f))
    (hsh : spillShuffle K nStk nMem dstStkIdxs dstMemIdxs = some sc)
    (hsrc : nStk + nMem ≤ srcAll.length)
    (hspillLen : spill.length = K)
    (hspillTake : spill.take nMem ≡ (srcAll.drop nStk).take nMem)
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh) :
    (spill' : List Nat) × (mh' : Heap Nat Nat) ×
      (spill'.length = K) ×'
      (spill'.take dstMemIdxs.length ≡ gather srcAll dstMemIdxs) ×
      PRSA.Star (MemCells 0 spill') MemF mh' ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (srcAll.take nStk, (mh, sh)))
        (Chain.start b (before.length + sc.length) (gather srcAll dstStkIdxs, (mh', sh))) :=
  let run := spillShuffleRun (cd := cd) hsh hsrc hspillLen hspillTake
  let g := hP.goes_memStackRun (addr := addr) (sh := sh) hMem run.2.2.2
  ⟨run.1, g.1, run.2.1, run.2.2.1, g.2.1, g.2.2⟩

end Sonatina
