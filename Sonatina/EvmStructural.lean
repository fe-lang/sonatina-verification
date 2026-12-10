import Sonatina.BytecodeFrame
import Sonatina.EvmSeparation
import Sonatina.EvmProgram

/-!
# The structural semantics of the EVM opcodes

`evmSemantics` is the steps of the instructions of `evmTarget` on a state with no program
counter (`EvmState`): the stack and the pair of heaps `EvmRes := Heap Nat Nat × Heap Nat Nat`
(word-addressed memory heap `.1` and storage heap `.2`), equipped with the componentwise
proof-relevant separation algebra (`prodPRSA`). A stop (`EvmStop`) is a revert, a state with no
step, or the end of the run with the returned words and the memory/storage resource.

* `SLOAD` and `SSTORE` call `Heap.machine` on the storage heap (`.2`).
* `MLOAD` and `MSTORE` check 32-byte word alignment and call `Heap.machine` on the memory heap
  (`.1`).
* `RETURN` checks 32-byte word alignment of offset and size and reads the consecutive slice of
  word slots from the memory heap (`memReadSlice`).
* A `JUMP` leaves to the address at the top of the stack.
* Each other opcode has its step of the machine with a program counter (`Machine.exec`), with
  no program and empty memory: these opcodes do not read or write either heap.
* An instruction with a reference has the steps of its machine code: the push of the address
  and the jump, or the push only.

The steps are local at each frame of the product resource (`evmSemanticsLocal`). `MemCells`
represents consecutive owned memory slots `[base, base + vs.length)` with constructive,
zero-axiom read (`MemCells.load`), write (`MemCells.store`), slice read (`MemCells.readSlice`),
and split/join combinators.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-! ### Product proof-relevant separation algebra -/

/-- Componentwise proof-relevant separation algebra on a product of two algebras. -/
instance prodPRSA {A B : Type} [PRSA A] [PRSA B] : PRSA (A × B) where
  Eqv p q := PRSA.Eqv p.1 q.1 × PRSA.Eqv p.2 q.2
  eqvRefl p := (PRSA.eqvRefl p.1, PRSA.eqvRefl p.2)
  eqvSymm h := (PRSA.eqvSymm h.1, PRSA.eqvSymm h.2)
  eqvTrans h k := (PRSA.eqvTrans h.1 k.1, PRSA.eqvTrans h.2 k.2)
  Sep p q r := PRSA.Sep p.1 q.1 r.1 × PRSA.Sep p.2 q.2 r.2
  unit := (PRSA.unit, PRSA.unit)
  idLeft p := (PRSA.idLeft p.1, PRSA.idLeft p.2)
  idLeftInv σ := (PRSA.idLeftInv σ.1, PRSA.idLeftInv σ.2)
  comm σ := (PRSA.comm σ.1, PRSA.comm σ.2)
  assoc σ₁ σ₂ :=
    let a₁ := PRSA.assoc σ₁.1 σ₂.1
    let a₂ := PRSA.assoc σ₁.2 σ₂.2
    ⟨(a₁.1, a₂.1), (a₁.2.1, a₂.2.1), (a₁.2.2, a₂.2.2)⟩
  resp ea eb ec σ := (PRSA.resp ea.1 eb.1 ec.1 σ.1, PRSA.resp ea.2 eb.2 ec.2 σ.2)

/-- Transport a separating conjunction across an equivalence of the whole resource. -/
def starResp {A : Type} [PRSA A] {P Q : A → Type} {a b : A} (eqv : PRSA.Eqv a b)
    (s : PRSA.Star P Q a) : PRSA.Star P Q b :=
  { left := s.left, right := s.right, px := s.px,
    sep := PRSA.resp (PRSA.eqvRefl _) (PRSA.eqvRefl _) eqv s.sep, qx := s.qx }

/-! ### States, stops, and opcode classification -/

/-- The resource of an EVM state: memory word heap (`.1`) and storage heap (`.2`). -/
abbrev EvmRes : Type := Heap Nat Nat × Heap Nat Nat

/-- The state of a run with no program counter: the stack and the memory/storage resource. -/
abbrev EvmState : Type := List Nat × EvmRes

/-- The stops of a run: a revert (`Halt.stop`), a state with no step (`Halt.fault`), or the end
of the run with the returned words and the memory/storage resource. -/
abbrev EvmStop : Type := Halt ⊕ (List Nat × EvmRes)

/-- The use of the state by an opcode. -/
inductive OpcodeKind where
  /-- A read of the storage. -/
  | load
  /-- A write of the storage. -/
  | store
  /-- A read of word-aligned memory. -/
  | mload
  /-- A write of word-aligned memory. -/
  | mstore
  /-- A return of a word-aligned memory slice. -/
  | ret
  /-- A step to an address. -/
  | leave
  /-- A step with no use of memory or storage and no address. -/
  | other

/-- The use of the state by each opcode. -/
def Opcode.kind : Opcode → OpcodeKind
  | .sload => .load
  | .sstore => .store
  | .mload => .mload
  | .mstore => .mstore
  | .ret => .ret
  | .jump => .leave
  | .stop => .other
  | .add => .other
  | .mul => .other
  | .sub => .other
  | .div => .other
  | .mod => .other
  | .lt => .other
  | .gt => .other
  | .eq => .other
  | .iszero => .other
  | .callvalue => .other
  | .calldataload => .other
  | .calldatasize => .other
  | .pop => .other
  | .jumpi => .other
  | .jumpdest => .other
  | .push0 => .other
  | .push _ _ => .other
  | .dup _ => .other
  | .swap _ => .other
  | .revert => .other

namespace EvmState

/-- A step on the stack alone: a stop with no resource, the end of the run with the returned
words, or a next stack with a value. -/
abbrev Pure (B : Type) : Type := Halt ⊕ (List Nat ⊕ (B × List Nat))

/-- The next stack, when the stack has at most 1024 words. -/
def bounded {B : Type} (b : B) (st : List Nat) : Pure B :=
  if st.length ≤ 1024 then .inr (.inr (b, st)) else .inl .fault

/-- The step of an opcode with no use of memory or storage: its step on the machine, with no
program and empty memory. -/
def pureStep (cd : CallData) (o : Opcode) (st : List Nat) : Pure (Option Nat) :=
  match ((⟨0, st, [], 0, fun _ => 0⟩ : Machine).exec cd [] o).bind Machine.bounded with
  | none => .inl .fault
  | some (.next m) => .inr (.inr (none, m.stack))
  | some (.returned d _) => .inr (.inl d)
  | some .reverted => .inl .stop

/-- A `JUMP` leaves to the address at the top of the stack. -/
def leaveStep : List Nat → Pure (Option Nat)
  | [] => .inl .fault
  | a :: t => .inr (.inr (some a, t))

/-- Lift a heap machine response on memory (`.1`) into `EvmRes`, keeping storage `sh`. -/
def liftLeft {β E' : Type} (sh : Heap Nat Nat) :
    E' ⊕ (β × Heap Nat Nat) → E' ⊕ (β × EvmRes)
  | .inl e => .inl e
  | .inr y => .inr (y.1, (y.2, sh))

/-- Lift a heap machine response on storage (`.2`) into `EvmRes`, keeping memory `mh`. -/
def liftRight {β E' : Type} (mh : Heap Nat Nat) :
    E' ⊕ (β × Heap Nat Nat) → E' ⊕ (β × EvmRes)
  | .inl e => .inl e
  | .inr y => .inr (y.1, (mh, y.2))

/-- Cons an optional word onto an optional word slice. -/
def memReadSliceCons : Option Nat → Option (List Nat) → Option (List Nat)
  | none, _ => none
  | some _, none => none
  | some v, some vs => some (v :: vs)

/-- Read `len` consecutive word slots starting at `off` from a memory heap. -/
def memReadSlice (mh : Heap Nat Nat) (off : Nat) : Nat → Option (List Nat)
  | 0 => some []
  | len + 1 => memReadSliceCons (mh off) (memReadSlice mh (off + 1) len)

/-- `SLOAD`: the word of the key at the top of the stack, from the storage heap. -/
def loadStep : List Nat → EvmRes → EvmStop ⊕ (Option Nat × EvmState)
  | [], _ => .inl (.inl .fault)
  | k :: t, r =>
    afterCall (fun _ : Unit => Halt.fault) (fun v : Nat => bounded none (v :: t))
      (liftRight r.1 (Heap.machine (.load k, r.2)))

/-- `SSTORE`: the write of the second word of the stack at the key at the top, in the storage
heap. -/
def storeStep : List Nat → EvmRes → EvmStop ⊕ (Option Nat × EvmState)
  | k :: v :: t, r =>
    afterCall (fun _ : Unit => Halt.fault) (fun _ : PUnit => bounded none t)
      (liftRight r.1 (Heap.machine (.store k v, r.2)))
  | [_], _ => .inl (.inl .fault)
  | [], _ => .inl (.inl .fault)

/-- `MLOAD`: the word at word-aligned byte offset `a` from the memory heap. -/
def mloadStep : List Nat → EvmRes → EvmStop ⊕ (Option Nat × EvmState)
  | [], _ => .inl (.inl .fault)
  | a :: t, r =>
    if a % 32 = 0 then
      afterCall (fun _ : Unit => Halt.fault) (fun v : Nat => bounded none (v :: t))
        (liftLeft r.2 (Heap.machine (.load (a / 32), r.1)))
    else .inl (.inl .fault)

/-- `MSTORE`: the write of `v` at word-aligned byte offset `a` in the memory heap. -/
def mstoreStep : List Nat → EvmRes → EvmStop ⊕ (Option Nat × EvmState)
  | a :: v :: t, r =>
    if a % 32 = 0 then
      afterCall (fun _ : Unit => Halt.fault) (fun _ : PUnit => bounded none t)
        (liftLeft r.2 (Heap.machine (.store (a / 32) v, r.1)))
    else .inl (.inl .fault)
  | [_], _ => .inl (.inl .fault)
  | [], _ => .inl (.inl .fault)

/-- `RETURN`: return `b / 32` words starting at word offset `a / 32` from the memory heap. -/
def retStep : List Nat → EvmRes → EvmStop ⊕ (Option Nat × EvmState)
  | a :: b :: _, r =>
    if a % 32 = 0 then
      if b % 32 = 0 then
        match memReadSlice r.1 (a / 32) (b / 32) with
        | some ws => .inl (.inr (ws, r))
        | none => .inl (.inl .fault)
      else .inl (.inl .fault)
    else .inl (.inl .fault)
  | [_], _ => .inl (.inl .fault)
  | [], _ => .inl (.inl .fault)

/-- The step of an opcode, from its use of the state. -/
def stepOf (cd : CallData) (o : Opcode) : OpcodeKind → EvmState →
    EvmStop ⊕ (Option Nat × EvmState)
  | .load, s => loadStep s.1 s.2
  | .store, s => storeStep s.1 s.2
  | .mload, s => mloadStep s.1 s.2
  | .mstore, s => mstoreStep s.1 s.2
  | .ret, s => retStep s.1 s.2
  | .leave, s => keepResource s.2 (leaveStep s.1)
  | .other, s => keepResource s.2 (pureStep cd o s.1)

/-- The step of an instruction with a reference to the label at the address `a`: a jump is the
push of the address and a `JUMP`, a jump on a flag is the push and a `JUMPI`, and the push of
the address has the address in two bytes. -/
def jumpStep (j : EvmJump) (a : Nat) (st : List Nat) : Pure Bool :=
  match j with
  | .goto => if st.length + 1 ≤ 1024 then .inr (.inr (true, st)) else .inl .fault
  | .iftrue =>
    match st with
    | [] => .inl .fault
    | flag :: t =>
      if t.length + 2 ≤ 1024 then
        if flag = 0 then .inr (.inr (false, t)) else .inr (.inr (true, t))
      else .inl .fault
  | .pushLabel =>
    if st.length + 1 ≤ 1024 then .inr (.inr (false, a % 256 ^ (1 + 1) :: st))
    else .inl .fault

/-! ### The steps of memory and storage, from the conditions of the heap -/

section HeapConditions

variable {H : Heap Nat Nat → Type} {M : EvmStop ⊕ (Option Nat × EvmState) → Type}

private def decElim {c : Prop} {a b : EvmStop ⊕ (Option Nat × EvmState)}
    (N : EvmStop ⊕ (Option Nat × EvmState) → Type) :
    (d : Decidable c) → (c → N a) → ((c → False) → N b) → N (@ite _ c d a b)
  | isTrue h, t, _ => t h
  | isFalse n, _, e => e n

private def liftRightAfterOk {β : Type} (mh : Heap Nat Nat) (next : β → Pure (Option Nat))
    {Q : Unit ⊕ (β × Heap Nat Nat) → Type}
    (noStop : (e : Unit) → Q (.inl e) → Empty)
    (cont : (y : β × Heap Nat Nat) → Q (.inr y) → M (keepResource (mh, y.2) (next y.1))) :
    (out : Unit ⊕ (β × Heap Nat Nat)) → Q out →
      M (afterCall (fun _ : Unit => Halt.fault) next (liftRight mh out))
  | .inl e, q => (noStop e q).elim
  | .inr y, q => cont y q

private def liftLeftAfterOk {β : Type} (sh : Heap Nat Nat) (next : β → Pure (Option Nat))
    {Q : Unit ⊕ (β × Heap Nat Nat) → Type}
    (noStop : (e : Unit) → Q (.inl e) → Empty)
    (cont : (y : β × Heap Nat Nat) → Q (.inr y) → M (keepResource (y.2, sh) (next y.1))) :
    (out : Unit ⊕ (β × Heap Nat Nat)) → Q out →
      M (afterCall (fun _ : Unit => Halt.fault) next (liftLeft sh out))
  | .inl e, q => (noStop e q).elim
  | .inr y, q => cont y q

/-- The condition of the step of `SLOAD` at the key `k`, from the condition of the read of the
storage heap (`Heap.LoadOk`). -/
def loadStepOk {w : Nat} (k : Nat) (t : List Nat) {mh sh : Heap Nat Nat}
    (ok : Heap.LoadOk w H (Heap.machine (.load k, sh)))
    (cont : (q : Heap Nat Nat) → H q → M (keepResource (mh, q) (bounded none (w :: t)))) :
    M (loadStep (k :: t) (mh, sh)) :=
  liftRightAfterOk (M := M) mh (fun v : Nat => bounded none (v :: t)) (Q := Heap.LoadOk w H)
    (fun _ e => e)
    (fun y read =>
      Identity.transport (fun v => M (keepResource (mh, y.2) (bounded none (v :: t))))
        read.1.symm (cont y.2 read.2))
    _ ok

/-- The condition of the step of `SSTORE` of the word `v` at the key `k`, from the condition of
the write of the storage heap (`Heap.StoreOk`). -/
def storeStepOk (k v : Nat) (t : List Nat) {mh sh : Heap Nat Nat}
    (ok : Heap.StoreOk H (Heap.machine (.store k v, sh)))
    (cont : (q : Heap Nat Nat) → H q → M (keepResource (mh, q) (bounded none t))) :
    M (storeStep (k :: v :: t) (mh, sh)) :=
  liftRightAfterOk (M := M) mh (fun _ : PUnit => bounded none t) (Q := Heap.StoreOk H)
    (fun _ e => e) (fun y written => cont y.2 written) _ ok

/-- The condition of the step of `MLOAD` at a word-aligned byte offset `a`, from the condition of
the read of the memory heap (`Heap.LoadOk`). -/
def mloadStepOk {w : Nat} (a : Nat) (t : List Nat) (hmod : a % 32 = 0) {mh sh : Heap Nat Nat}
    (ok : Heap.LoadOk w H (Heap.machine (.load (a / 32), mh)))
    (cont : (q : Heap Nat Nat) → H q → M (keepResource (q, sh) (bounded none (w :: t)))) :
    M (mloadStep (a :: t) (mh, sh)) :=
  decElim M _
    (fun _ =>
      liftLeftAfterOk (M := M) sh (fun v : Nat => bounded none (v :: t)) (Q := Heap.LoadOk w H)
        (fun _ e => e)
        (fun y read =>
          Identity.transport (fun v => M (keepResource (y.2, sh) (bounded none (v :: t))))
            read.1.symm (cont y.2 read.2))
        _ ok)
    (fun hn => (hn hmod).elim)

/-- The condition of the step of `MSTORE` of `v` at a word-aligned byte offset `a`, from the
condition of the write of the memory heap (`Heap.StoreOk`). -/
def mstoreStepOk (a v : Nat) (t : List Nat) (hmod : a % 32 = 0) {mh sh : Heap Nat Nat}
    (ok : Heap.StoreOk H (Heap.machine (.store (a / 32) v, mh)))
    (cont : (q : Heap Nat Nat) → H q → M (keepResource (q, sh) (bounded none t))) :
    M (mstoreStep (a :: v :: t) (mh, sh)) :=
  decElim M _
    (fun _ =>
      liftLeftAfterOk (M := M) sh (fun _ : PUnit => bounded none t) (Q := Heap.StoreOk H)
        (fun _ e => e) (fun y written => cont y.2 written) _ ok)
    (fun hn => (hn hmod).elim)

end HeapConditions

end EvmState

/-- The steps of the instructions of the EVM on a state with no program counter. -/
def evmSemantics (cd : CallData) : evmTarget.Semantics EvmState EvmStop where
  plain o s := EvmState.stepOf cd o o.kind s
  jump j a s := keepResource s.2 (EvmState.jumpStep j a s.1)
  stuck := .inl .fault

/-! ### Locality -/

namespace EvmState

variable {s₂ r₁ r : EvmRes}

/-- Lifting a local memory heap step into `EvmRes` is local. -/
def liftLeftLocal {β E' : Type} {Bad' : E' → Type} (σ : PRSA.Sep r₁ s₂ r) :
    (small big : E' ⊕ (β × Heap Nat Nat)) → LocalAt Bad' s₂.1 small big →
      LocalAt Bad' s₂ (liftLeft r₁.2 small) (liftLeft r.2 big)
  | .inl _, _, .inl b => .inl b
  | .inl _, _, .inr same => .inr (Identity.cong (liftLeft r.2) same)
  | .inr _, _, ⟨m', σm', same⟩ =>
      ⟨(m', r.2), (σm', σ.2), Identity.cong (liftLeft r.2) same⟩

/-- Lifting a local storage heap step into `EvmRes` is local. -/
def liftRightLocal {β E' : Type} {Bad' : E' → Type} (σ : PRSA.Sep r₁ s₂ r) :
    (small big : E' ⊕ (β × Heap Nat Nat)) → LocalAt Bad' s₂.2 small big →
      LocalAt Bad' s₂ (liftRight r₁.1 small) (liftRight r.1 big)
  | .inl _, _, .inl b => .inl b
  | .inl _, _, .inr same => .inr (Identity.cong (liftRight r.1) same)
  | .inr _, _, ⟨sh', σs', same⟩ =>
      ⟨(r.1, sh'), (σ.1, σs'), Identity.cong (liftRight r.1) same⟩

/-- Reading a cell that is owned in the left part returns the same word in the whole heap. -/
private def joinSomeCell {α : Type} {v : α} {c : Option α} :
    (b : Option α) → PRSA.Join (some v) b c → c ≡ some v
  | none, j => j.symm
  | some _, j => j.elim

/-- Helper for `memReadSliceLocal` matching on the head cell and tail result. -/
private def memReadSliceStep {m₁ m₂ m : Heap Nat Nat} {off len : Nat} {ws : List Nat}
    (ih : (ws' : List Nat) → memReadSlice m₁ (off + 1) len ≡ some ws' →
      memReadSlice m (off + 1) len ≡ some ws') :
    (c₁ : Option Nat) → PRSA.Join c₁ (m₂ off) (m off) →
    (o : Option (List Nat)) → memReadSlice m₁ (off + 1) len ≡ o →
    memReadSliceCons c₁ o ≡ some ws →
    memReadSlice m off (len + 1) ≡ some ws
  | none, _, _, _, h => (Identity.noneNotSome h).elim
  | some _, _, none, _, h => (Identity.noneNotSome h).elim
  | some v, j, some vs, ho, h =>
      let hmOff : m off ≡ some v := joinSomeCell (m₂ off) j
      let hmRest : memReadSlice m (off + 1) len ≡ some vs := ih vs ho
      Identity.transport (fun c => memReadSliceCons c (memReadSlice m (off + 1) len) ≡ some ws)
        hmOff.symm
        (Identity.transport (fun r => memReadSliceCons (some v) r ≡ some ws) hmRest.symm h)

/-- `memReadSlice` is monotone under heap composition. -/
def memReadSliceLocal {m₁ m₂ m : Heap Nat Nat} (σ : PRSA.Sep m₁ m₂ m) :
    (off len : Nat) → (ws : List Nat) →
      memReadSlice m₁ off len ≡ some ws → memReadSlice m off len ≡ some ws
  | _, 0, _, h => h
  | off, len + 1, _, h =>
      memReadSliceStep (memReadSliceLocal σ (off + 1) len)
        (m₁ off) (σ off) (memReadSlice m₁ (off + 1) len) .refl h

/-- Helper for `retStepLocal` matching on `memReadSlice` on the small heap. -/
private def retSliceLocal (σ : PRSA.Sep r₁ s₂ r) (off len : Nat)
    (o : Option (List Nat)) (ho : memReadSlice r₁.1 off len ≡ o) :
    LocalAt Halt.IsFault s₂
      (splitResource (match o with
        | some ws => (.inl (.inr (ws, r₁)) : EvmStop ⊕ (Option Nat × EvmState))
        | none => .inl (.inl .fault)))
      (splitResource (match memReadSlice r.1 off len with
        | some ws => (.inl (.inr (ws, r)) : EvmStop ⊕ (Option Nat × EvmState))
        | none => .inl (.inl .fault))) :=
  match o, ho with
  | none, _ => .inl .refl
  | some ws, ho =>
      let hbig := memReadSliceLocal σ.1 off len ws ho
      ⟨r, σ,
        Identity.cong
          (fun opt : Option (List Nat) =>
            splitResource (match opt with
              | some xs => (.inl (.inr (xs, r)) : EvmStop ⊕ (Option Nat × EvmState))
              | none => .inl (.inl .fault)))
          hbig⟩

private def localIte {c : Prop} {a₁ a₂ b₁ b₂ : EvmStop ⊕ (Option Nat × EvmState)} :
    (d : Decidable c) →
    (c → LocalAt Halt.IsFault s₂ (splitResource a₁) (splitResource a₂)) →
    ((c → False) → LocalAt Halt.IsFault s₂ (splitResource b₁) (splitResource b₂)) →
    LocalAt Halt.IsFault s₂ (splitResource (@ite _ c d a₁ b₁)) (splitResource (@ite _ c d a₂ b₂))
  | isTrue h, t, _ => t h
  | isFalse n, _, e => e n

variable (σ : PRSA.Sep r₁ s₂ r)

/-- `SLOAD` is local. -/
def loadStepLocal : (st : List Nat) →
    LocalAt Halt.IsFault s₂ (splitResource (loadStep st r₁)) (splitResource (loadStep st r))
  | [] => .inr .refl
  | k :: t =>
    afterCallLocal (Bad' := fun _ : Unit => Unit) (stop := fun _ : Unit => Halt.fault)
      (fun _ _ => .refl) (fun v : Nat => bounded none (v :: t)) _ _
      (liftRightLocal σ _ _ (Heap.machineLocal σ.2 (.load k)))

/-- `SSTORE` is local. -/
def storeStepLocal : (st : List Nat) →
    LocalAt Halt.IsFault s₂ (splitResource (storeStep st r₁)) (splitResource (storeStep st r))
  | k :: v :: t =>
    afterCallLocal (Bad' := fun _ : Unit => Unit) (stop := fun _ : Unit => Halt.fault)
      (fun _ _ => .refl) (fun _ : PUnit => bounded none t) _ _
      (liftRightLocal σ _ _ (Heap.machineLocal σ.2 (.store k v)))
  | [_] => .inr .refl
  | [] => .inr .refl

/-- `MLOAD` is local. -/
def mloadStepLocal : (st : List Nat) →
    LocalAt Halt.IsFault s₂ (splitResource (mloadStep st r₁)) (splitResource (mloadStep st r))
  | [] => .inr .refl
  | a :: t =>
    localIte (inferInstance : Decidable (a % 32 = 0))
      (fun _ =>
        afterCallLocal (Bad' := fun _ : Unit => Unit) (stop := fun _ : Unit => Halt.fault)
          (fun _ _ => .refl) (fun v : Nat => bounded none (v :: t)) _ _
          (liftLeftLocal σ _ _ (Heap.machineLocal σ.1 (.load (a / 32)))))
      (fun _ => .inr .refl)

/-- `MSTORE` is local. -/
def mstoreStepLocal : (st : List Nat) →
    LocalAt Halt.IsFault s₂ (splitResource (mstoreStep st r₁)) (splitResource (mstoreStep st r))
  | a :: v :: t =>
    localIte (inferInstance : Decidable (a % 32 = 0))
      (fun _ =>
        afterCallLocal (Bad' := fun _ : Unit => Unit) (stop := fun _ : Unit => Halt.fault)
          (fun _ _ => .refl) (fun _ : PUnit => bounded none t) _ _
          (liftLeftLocal σ _ _ (Heap.machineLocal σ.1 (.store (a / 32) v))))
      (fun _ => .inr .refl)
  | [_] => .inr .refl
  | [] => .inr .refl

/-- `RETURN` is local. -/
def retStepLocal : (st : List Nat) →
    LocalAt Halt.IsFault s₂ (splitResource (retStep st r₁)) (splitResource (retStep st r))
  | a :: b :: _ =>
    localIte (inferInstance : Decidable (a % 32 = 0))
      (fun _ =>
        localIte (inferInstance : Decidable (b % 32 = 0))
          (fun _ => retSliceLocal σ (a / 32) (b / 32) (memReadSlice r₁.1 (a / 32) (b / 32)) .refl)
          (fun _ => .inr .refl))
      (fun _ => .inr .refl)
  | [_] => .inr .refl
  | [] => .inr .refl

/-- The step of each opcode is local. -/
def stepOfLocal (cd : CallData) (o : Opcode) (st : List Nat) :
    (u : OpcodeKind) →
      LocalAt Halt.IsFault s₂ (splitResource (stepOf cd o u (st, r₁)))
        (splitResource (stepOf cd o u (st, r)))
  | .load => loadStepLocal σ st
  | .store => storeStepLocal σ st
  | .mload => mloadStepLocal σ st
  | .mstore => mstoreStepLocal σ st
  | .ret => retStepLocal σ st
  | .leave => keepResourceLocal σ (leaveStep st)
  | .other => keepResourceLocal σ (pureStep cd o st)

end EvmState

/-- The steps of the EVM are local at each frame of the memory/storage resource. A state with no
step on a part of the resource has no condition on the whole resource. -/
def evmSemanticsLocal (cd : CallData) (s₂ : EvmRes) :
    (evmSemantics cd).Local Halt.IsFault s₂ where
  plain σ o st := EvmState.stepOfLocal σ cd o st o.kind
  jump σ j a st := keepResourceLocal σ (EvmState.jumpStep j a st)
  stuck := ⟨.fault, .refl⟩

/-! ### Consecutive memory cells -/

/-- Consecutive memory word slots `[base, base + vs.length)` holding values `vs`. -/
def MemCells : Nat → List Nat → Heap Nat Nat → Type
  | _, [], h => PRSA.Emp h
  | base, v :: vs, h => PRSA.Star (Heap.PointsTo base v) (MemCells (base + 1) vs) h

namespace MemCells

private def addSuccComm (a : Nat) : (b : Nat) → a + (b + 1) ≡ (a + 1) + b
  | 0 => .refl
  | b + 1 => Identity.cong Nat.succ (addSuccComm a b)

private def joinSome {α : Type} {v : α} {c : Option α} :
    (b : Option α) → PRSA.Join (some v) b c → c ≡ some v
  | none, j => j.symm
  | some _, j => j.elim

private def pointsToCell {k v : Nat} {F : Heap Nat Nat → Type} {h : Heap Nat Nat}
    (s : PRSA.Star (Heap.PointsTo k v) F h) : h k ≡ some v :=
  joinSome (s.right k)
    (Identity.transport (fun c => PRSA.Join c (s.right k) (h k)) s.px.cell (s.sep k))

private def loadUnderRightStep {w : Nat} {P Q : Heap Nat Nat → Type}
    {l : Heap Nat Nat} (px : P l) :
    (small big : Unit ⊕ (Nat × Heap Nat Nat)) →
      Heap.LoadOk w Q small → LocalAt (fun _ : Unit => Unit) l small big →
      Heap.LoadOk w (PRSA.Star P Q) big
  | .inl (), _, ok, _ => ok.elim
  | .inr (_, q₁), _, ok, ⟨_, σ', same⟩ =>
      Identity.transport (Heap.LoadOk w (PRSA.Star P Q)) same.symm
        (ok.1, { left := l, right := q₁, px := px, sep := PRSA.comm σ', qx := ok.2 })

private def loadUnderRight {k w : Nat} {P Q : Heap Nat Nat → Type} {p : Heap Nat Nat}
    (h : PRSA.Star P Q p) (ok : Heap.LoadOk w Q (Heap.machine (.load k, h.right))) :
    Heap.LoadOk w (PRSA.Star P Q) (Heap.machine (.load k, p)) :=
  loadUnderRightStep h.px (Heap.machine (.load k, h.right)) (Heap.machine (.load k, p))
    ok (Heap.machineLocal (PRSA.comm h.sep) (.load k))

private def storeUnderRightStep {P Q' : Heap Nat Nat → Type}
    {l : Heap Nat Nat} (px : P l) :
    (small big : Unit ⊕ (PUnit × Heap Nat Nat)) →
      Heap.StoreOk Q' small → LocalAt (fun _ : Unit => Unit) l small big →
      Heap.StoreOk (PRSA.Star P Q') big
  | .inl (), _, ok, _ => ok.elim
  | .inr (_, q₁), _, ok, ⟨_, σ', same⟩ =>
      Identity.transport (Heap.StoreOk (PRSA.Star P Q')) same.symm
        { left := l, right := q₁, px := px, sep := PRSA.comm σ', qx := ok }

private def storeUnderRight {k v : Nat} {P Q Q' : Heap Nat Nat → Type} {p : Heap Nat Nat}
    (h : PRSA.Star P Q p) (ok : Heap.StoreOk Q' (Heap.machine (.store k v, h.right))) :
    Heap.StoreOk (PRSA.Star P Q') (Heap.machine (.store k v, p)) :=
  storeUnderRightStep h.px (Heap.machine (.store k v, h.right)) (Heap.machine (.store k v, p))
    ok (Heap.machineLocal (PRSA.comm h.sep) (.store k v))

/-- `MemCells` respects heap equivalence. -/
def resp : {base : Nat} → {vs : List Nat} → {h h' : Heap Nat Nat} →
    PRSA.Eqv h h' → MemCells base vs h → MemCells base vs h'
  | _, [], _, _, eqv, emp => PRSA.eqvTrans (PRSA.eqvSymm eqv) emp
  | _, _ :: _, _, _, eqv, cell => starResp eqv cell

/-- Reading slot `base + i` from `MemCells base vs` returns `nthD vs i 0` and preserves the
cells. -/
def load : {base : Nat} → (vs : List Nat) → (i : Nat) → i < vs.length →
    {h : Heap Nat Nat} → MemCells base vs h →
    Heap.LoadOk (nthD vs i 0) (MemCells base vs) (Heap.machine (.load (base + i), h))
  | _, [], _, hi, _, _ => (Nat.not_lt_zero _ hi).elim
  | _, _ :: _, 0, _, _, cell => Heap.loadUnder cell (fun x => x)
  | base, v :: vs, i + 1, hi, h, cell =>
      Identity.transport
        (fun k => Heap.LoadOk (nthD vs i 0) (MemCells base (v :: vs))
          (Heap.machine (.load k, h)))
        (addSuccComm base i).symm
        (loadUnderRight cell (load vs i (Nat.lt_of_succ_lt_succ hi) cell.qx))

/-- Writing `v` at slot `base + i` in `MemCells base vs` yields `MemCells base (vs.set i v)`. -/
def store : {base : Nat} → (vs : List Nat) → (i v : Nat) → i < vs.length →
    {h : Heap Nat Nat} → MemCells base vs h →
    Heap.StoreOk (MemCells base (vs.set i v)) (Heap.machine (.store (base + i) v, h))
  | _, [], _, _, hi, _, _ => (Nat.not_lt_zero _ hi).elim
  | _, _ :: _, 0, v, _, _, cell => Heap.storeUnder v cell (fun x => x)
  | base, w :: vs, i + 1, v, hi, h, cell =>
      Identity.transport
        (fun k => Heap.StoreOk (MemCells base (w :: vs.set i v))
          (Heap.machine (.store k v, h)))
        (addSuccComm base i).symm
        (storeUnderRight cell (store vs i v (Nat.lt_of_succ_lt_succ hi) cell.qx))

/-- Reading the full slice `[base, base + vs.length)` from `MemCells base vs` yields `some vs`. -/
def readSlice : {base : Nat} → (vs : List Nat) → {h : Heap Nat Nat} →
    MemCells base vs h → EvmState.memReadSlice h base vs.length ≡ some vs
  | _, [], _, _ => .refl
  | base, v :: vs, h, cell =>
      let hHead : h base ≡ some v := pointsToCell cell
      let hTail : EvmState.memReadSlice h (base + 1) vs.length ≡ some vs :=
        EvmState.memReadSliceLocal (PRSA.comm cell.sep) (base + 1) vs.length vs
          (readSlice vs cell.qx)
      Identity.transport
        (fun c => EvmState.memReadSliceCons c (EvmState.memReadSlice h (base + 1) vs.length) ≡
          some (v :: vs))
        hHead.symm
        (Identity.transport
          (fun o => EvmState.memReadSliceCons (some v) o ≡ some (v :: vs))
          hTail.symm .refl)

/-- Split `MemCells base (xs ++ ys)` into `MemCells base xs ∗ MemCells (base + xs.length) ys`. -/
def split : {base : Nat} → (xs ys : List Nat) → {h : Heap Nat Nat} →
    MemCells base (xs ++ ys) h → PRSA.Star (MemCells base xs) (MemCells (base + xs.length) ys) h
  | _, [], _, h, cells =>
      { left := PRSA.unit, right := h, px := PRSA.eqvRefl _, sep := PRSA.idLeft h, qx := cells }
  | base, _ :: xs, ys, _, cell =>
      let recSplit := split xs ys cell.qx
      let assocd := PRSA.assocLeft cell.sep recSplit.sep
      { left := assocd.1
        right := recSplit.right
        px :=
          { left := cell.left
            right := recSplit.left
            px := cell.px
            sep := assocd.2.1
            qx := recSplit.px }
        sep := assocd.2.2
        qx := Identity.transport (fun b => MemCells b ys recSplit.right)
          (addSuccComm base xs.length).symm recSplit.qx }

/-- Join `MemCells base xs ∗ MemCells (base + xs.length) ys` into `MemCells base (xs ++ ys)`. -/
def join : {base : Nat} → (xs ys : List Nat) → {h : Heap Nat Nat} →
    PRSA.Star (MemCells base xs) (MemCells (base + xs.length) ys) h → MemCells base (xs ++ ys) h
  | _, [], _, _, s =>
      let eqv := PRSA.idLeftInv (PRSA.resp s.px (PRSA.eqvRefl _) (PRSA.eqvRefl _) s.sep)
      resp eqv s.qx
  | base, _ :: xs, ys, _, s =>
      let assocd := PRSA.assoc s.px.sep s.sep
      { left := s.px.left
        right := assocd.1
        px := s.px.px
        sep := assocd.2.1
        qx := join xs ys
          { left := s.px.right
            right := s.right
            px := s.px.qx
            sep := assocd.2.2
            qx := Identity.transport (fun b => MemCells b ys s.right)
              (addSuccComm base xs.length) s.qx } }

/-- Memory heap owning every slot `≥ base` with value `0`, and nothing below `base`. -/
def tailFrom (base : Nat) : Heap Nat Nat :=
  fun k => if k < base then none else some 0

private def iteNatElim {c : Prop} {a b : Option Nat} (N : Option Nat → Type) :
    (d : Decidable c) → (c → N a) → ((c → False) → N b) → N (@ite _ c d a b)
  | isTrue h, t, _ => t h
  | isFalse n, _, e => e n

private def tailStepSepAt (base k : Nat) :
    PRSA.Join (PMap.single (A := fun _ : Nat => Nat) base 0 k) (tailFrom (base + 1) k)
      (tailFrom base k) :=
  match (inferInstance : Decidable (k = base)) with
  | isTrue hEq =>
      Eq.rec (motive := fun x _ =>
        PRSA.Join (PMap.single (A := fun _ : Nat => Nat) base 0 x)
          (tailFrom (base + 1) x) (tailFrom base x))
        (iteNatElim
          (fun c => PRSA.Join (PMap.single (A := fun _ : Nat => Nat) base 0 base) c
            (tailFrom base base))
          (inferInstance : Decidable (base < base + 1))
          (fun _ =>
            iteNatElim
              (fun c => PRSA.Join (PMap.single (A := fun _ : Nat => Nat) base 0 base) none c)
              (inferInstance : Decidable (base < base))
              (fun hlt => (Nat.lt_irrefl base hlt).elim)
              (fun _ =>
                Identity.transport (fun c => PRSA.Join c none (some 0))
                  (Heap.singleSelf base 0).symm .refl))
          (fun hnl => (hnl (Nat.lt_succ_self base)).elim))
        hEq.symm
  | isFalse hNe =>
      have hFree : PMap.single (A := fun _ : Nat => Nat) base 0 k ≡ none :=
        Heap.singleOther 0 (fun same => (hNe same.toEq).elim) _
      Identity.transport
        (fun c => PRSA.Join c (tailFrom (base + 1) k) (tailFrom base k))
        hFree.symm
        (iteNatElim
          (fun c => c ≡ tailFrom base k)
          (inferInstance : Decidable (k < base + 1))
          (fun hlt =>
            iteNatElim (fun c => none ≡ c) (inferInstance : Decidable (k < base))
              (fun _ => .refl)
              (fun hnl =>
                (hNe (Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_not_lt hnl))).elim))
          (fun hnl =>
            iteNatElim (fun c => some 0 ≡ c) (inferInstance : Decidable (k < base))
              (fun hlt => (hnl (Nat.lt_trans hlt (Nat.lt_succ_self base))).elim)
              (fun _ => .refl)))

/-- Split `tailFrom base` into `MemCells base (List.replicate n 0) ∗ (· ≡ tailFrom (base + n))`. -/
def splitTailFrom : (base n : Nat) →
    PRSA.Star (MemCells base (List.replicate n 0)) (fun h => h ≡ tailFrom (base + n))
      (tailFrom base)
  | base, 0 =>
      { left := PRSA.unit
        right := tailFrom base
        px := PRSA.eqvRefl _
        sep := PRSA.idLeft _
        qx := .refl }
  | base, n + 1 =>
      let rest := splitTailFrom (base + 1) n
      let topSep : PRSA.Sep (PMap.single base 0) (tailFrom (base + 1)) (tailFrom base) :=
        fun k => tailStepSepAt base k
      let assocd := PRSA.assocLeft topSep rest.sep
      { left := assocd.1
        right := rest.right
        px :=
          { left := PMap.single base 0
            right := rest.left
            px := PRSA.eqvRefl _
            sep := assocd.2.1
            qx := rest.px }
        sep := assocd.2.2
        qx := Identity.transport (fun b => rest.right ≡ tailFrom b)
          (addSuccComm base n).symm rest.qx }

/-- Equivalence between `tailFrom 0` and the all-zero total memory heap `fun _ => some 0`. -/
def tailFromZeroEqv : PRSA.Eqv (tailFrom 0) (fun _ => some 0) :=
  fun k =>
    iteNatElim (fun c => c ≡ some 0) (inferInstance : Decidable (k < 0))
      (fun h => (Nat.not_lt_zero k h).elim)
      (fun _ => .refl)

private def zeroAdd : (n : Nat) → 0 + n ≡ n
  | 0 => .refl
  | n + 1 => Identity.cong Nat.succ (zeroAdd n)

/-- Split the all-zero total memory heap into `MemCells 0 (List.replicate n 0)` and
`tailFrom n`. -/
def ofZeroTotal (n : Nat) :
    PRSA.Star (MemCells 0 (List.replicate n 0)) (fun h => h ≡ tailFrom n) (fun _ => some 0) :=
  starResp tailFromZeroEqv
    (Identity.transport
      (fun b => PRSA.Star (MemCells 0 (List.replicate n 0)) (fun h => h ≡ tailFrom b) (tailFrom 0))
      (zeroAdd n)
      (splitTailFrom 0 n))

end MemCells

end Sonatina
