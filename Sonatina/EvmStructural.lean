import Sonatina.BytecodeFrame
import Sonatina.EvmSeparation
import Sonatina.EvmProgram

/-!
# The structural semantics of the EVM opcodes

`evmSemantics` is the steps of the instructions of `evmTarget` on a state with no program
counter (`EvmState`): the stack and the memory, and the storage as a heap from keys to words.
A stop (`EvmStop`) is a revert, a state with no step, or the end of the run with the returned
words and the storage.

* `SLOAD` and `SSTORE` are a call of the machine of the heap (`Heap.machine`): a key that the
  heap does not own is a state with no step.
* A `JUMP` leaves to the address at the top of the stack.
* Each other opcode has its step of the machine with a program counter (`Machine.exec`), with
  no program: these opcodes do not read the storage and do not write it.
* An instruction with a reference has the steps of its machine code: the push of the address
  and the jump, or the push only.

The steps are local at each frame of the storage (`evmSemanticsLocal`): the calls of the heap by
the locality of its machine, and each other step has no use of the storage.

`EvmState.loadStepOk` and `EvmState.storeStepOk` give the condition of the step of `SLOAD` and
of `SSTORE` from the condition of the read and of the write of the heap (`Heap.LoadOk`,
`Heap.StoreOk`), which the storage of a layout has for each of its cells (`Layout.Access`).
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-- The state of a run with no program counter: the stack and the memory, and the storage as a
heap. -/
abbrev EvmState : Type := (List Nat × List Nat) × Heap Nat Nat

/-- The stops of a run: a revert (`Halt.stop`), a state with no step (`Halt.fault`), or the end
of the run with the returned words and the storage. -/
abbrev EvmStop : Type := Halt ⊕ (List Nat × Heap Nat Nat)

/-- The use of the state by an opcode. -/
inductive OpcodeKind where
  /-- A read of the storage. -/
  | load
  /-- A write of the storage. -/
  | store
  /-- A step to an address. -/
  | leave
  /-- A step with no use of the storage and no address. -/
  | other

/-- The use of the state by each opcode. -/
def Opcode.kind : Opcode → OpcodeKind
  | .sload => .load
  | .sstore => .store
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
  | .mstore => .other
  | .jumpi => .other
  | .jumpdest => .other
  | .push0 => .other
  | .push _ _ => .other
  | .dup _ => .other
  | .swap _ => .other
  | .ret => .other
  | .revert => .other

namespace EvmState

/-- A step on the stack and the memory: a stop with no storage, the end of the run with the
returned words, or a next stack and memory with a value. -/
abbrev Pure (B : Type) : Type := Halt ⊕ (List Nat ⊕ (B × (List Nat × List Nat)))

/-- The next stack and memory, when the stack has at most 1024 words. -/
def bounded {B : Type} (b : B) (st mem : List Nat) : Pure B :=
  if st.length ≤ 1024 then .inr (.inr (b, (st, mem))) else .inl .fault

/-- The step of an opcode with no use of the storage: its step on the machine, with no
program. -/
def pureStep (cd : CallData) (o : Opcode) (x : List Nat × List Nat) : Pure (Option Nat) :=
  match ((⟨0, x.1, x.2, fun _ => 0⟩ : Machine).exec cd [] o).bind Machine.bounded with
  | none => .inl .fault
  | some (.next m) => .inr (.inr (none, (m.stack, m.memory)))
  | some (.returned d _) => .inr (.inl d)
  | some .reverted => .inl .stop

/-- A `JUMP` leaves to the address at the top of the stack. -/
def leaveStep (x : List Nat × List Nat) : Pure (Option Nat) :=
  match x.1 with
  | [] => .inl .fault
  | a :: t => .inr (.inr (some a, (t, x.2)))

/-- `SLOAD`: the word of the key at the top of the stack, from the heap. -/
def loadStep (mem : List Nat) : List Nat → Heap Nat Nat → EvmStop ⊕ (Option Nat × EvmState)
  | [], _ => .inl (.inl .fault)
  | k :: t, h =>
    afterCall (fun _ : Unit => Halt.fault) (fun v : Nat => bounded none (v :: t) mem)
      (Heap.machine (.load k, h))

/-- `SSTORE`: the write of the second word of the stack at the key at the top, in the heap. -/
def storeStep (mem : List Nat) : List Nat → Heap Nat Nat → EvmStop ⊕ (Option Nat × EvmState)
  | k :: v :: t, h =>
    afterCall (fun _ : Unit => Halt.fault) (fun _ : PUnit => bounded none t mem)
      (Heap.machine (.store k v, h))
  | [_], _ => .inl (.inl .fault)
  | [], _ => .inl (.inl .fault)

/-- The step of an opcode, from its use of the state. -/
def stepOf (cd : CallData) (o : Opcode) : OpcodeKind → EvmState →
    EvmStop ⊕ (Option Nat × EvmState)
  | .load, s => loadStep s.1.2 s.1.1 s.2
  | .store, s => storeStep s.1.2 s.1.1 s.2
  | .leave, s => keepResource s.2 (leaveStep s.1)
  | .other, s => keepResource s.2 (pureStep cd o s.1)

/-- The step of an instruction with a reference to the label at the address `a`: a jump is the
push of the address and a `JUMP`, a jump on a flag is the push and a `JUMPI`, and the push of
the address has the address in two bytes. -/
def jumpStep (j : EvmJump) (a : Nat) (x : List Nat × List Nat) : Pure Bool :=
  match j with
  | .goto => if x.1.length + 1 ≤ 1024 then .inr (.inr (true, x)) else .inl .fault
  | .iftrue =>
    match x.1 with
    | [] => .inl .fault
    | flag :: st =>
      if st.length + 2 ≤ 1024 then
        if flag = 0 then .inr (.inr (false, (st, x.2))) else .inr (.inr (true, (st, x.2)))
      else .inl .fault
  | .pushLabel =>
    if x.1.length + 1 ≤ 1024 then .inr (.inr (false, (a % 256 ^ (1 + 1) :: x.1, x.2)))
    else .inl .fault

/-! ### The steps of the storage, from the conditions of the heap -/

section HeapConditions

variable {H : Heap Nat Nat → Type} {M : EvmStop ⊕ (Option Nat × EvmState) → Type}

/-- The condition of the step of `SLOAD` at the key `k`, from the condition of the read of the
heap (`Heap.LoadOk`): the condition at the next state with the word `w` of the read, at each
heap with the condition `H`. -/
def loadStepOk {w : Nat} (mem : List Nat) (k : Nat) (t : List Nat) {p : Heap Nat Nat}
    (ok : Heap.LoadOk w H (Heap.machine (.load k, p)))
    (cont : (q : Heap Nat Nat) → H q → M (keepResource q (bounded none (w :: t) mem))) :
    M (loadStep mem (k :: t) p) :=
  afterCallOk (stop := fun _ : Unit => Halt.fault)
    (next := fun v : Nat => bounded none (v :: t) mem) (Q := Heap.LoadOk w H) (M := M)
    (fun _ e => e)
    (fun y read =>
      Identity.transport (fun v => M (keepResource y.2 (bounded none (v :: t) mem)))
        read.1.symm (cont y.2 read.2))
    _ ok

/-- The condition of the step of `SSTORE` of the word `v` at the key `k`, from the condition of
the write of the heap (`Heap.StoreOk`): the condition at the next state, at each heap with the
condition `H`. -/
def storeStepOk (mem : List Nat) (k v : Nat) (t : List Nat) {p : Heap Nat Nat}
    (ok : Heap.StoreOk H (Heap.machine (.store k v, p)))
    (cont : (q : Heap Nat Nat) → H q → M (keepResource q (bounded none t mem))) :
    M (storeStep mem (k :: v :: t) p) :=
  afterCallOk (stop := fun _ : Unit => Halt.fault)
    (next := fun _ : PUnit => bounded none t mem) (Q := Heap.StoreOk H) (M := M)
    (fun _ e => e) (fun y written => cont y.2 written) _ ok

end HeapConditions

end EvmState

/-- The steps of the instructions of the EVM on a state with no program counter. -/
def evmSemantics (cd : CallData) : evmTarget.Semantics EvmState EvmStop where
  plain o s := EvmState.stepOf cd o o.kind s
  jump j a s := keepResource s.2 (EvmState.jumpStep j a s.1)
  stuck := .inl .fault

/-! ### Locality -/

namespace EvmState

variable {s₂ r₁ r : Heap Nat Nat} (σ : PRSA.Sep r₁ s₂ r)

/-- `SLOAD` is local. -/
def loadStepLocal (mem : List Nat) : (st : List Nat) →
    LocalAt Halt.IsFault s₂ (splitResource (loadStep mem st r₁))
      (splitResource (loadStep mem st r))
  | [] => .inr .refl
  | k :: t =>
    afterCallLocal (Bad' := fun _ : Unit => Unit) (stop := fun _ : Unit => Halt.fault)
      (fun _ _ => .refl) (fun v : Nat => bounded none (v :: t) mem) _ _
      (Heap.machineLocal σ (.load k))

/-- `SSTORE` is local. -/
def storeStepLocal (mem : List Nat) : (st : List Nat) →
    LocalAt Halt.IsFault s₂ (splitResource (storeStep mem st r₁))
      (splitResource (storeStep mem st r))
  | k :: v :: t =>
    afterCallLocal (Bad' := fun _ : Unit => Unit) (stop := fun _ : Unit => Halt.fault)
      (fun _ _ => .refl) (fun _ : PUnit => bounded none t mem) _ _
      (Heap.machineLocal σ (.store k v))
  | [_] => .inr .refl
  | [] => .inr .refl

/-- The step of each opcode is local. -/
def stepOfLocal (cd : CallData) (o : Opcode) (x : List Nat × List Nat) :
    (u : OpcodeKind) →
      LocalAt Halt.IsFault s₂ (splitResource (stepOf cd o u (x, r₁)))
        (splitResource (stepOf cd o u (x, r)))
  | .load => loadStepLocal σ x.2 x.1
  | .store => storeStepLocal σ x.2 x.1
  | .leave => keepResourceLocal σ (leaveStep x)
  | .other => keepResourceLocal σ (pureStep cd o x)

end EvmState

/-- The steps of the EVM are local at each frame of the storage. A state with no step on a part
of the storage has no condition on the whole storage. -/
def evmSemanticsLocal (cd : CallData) (s₂ : Heap Nat Nat) :
    (evmSemantics cd).Local Halt.IsFault s₂ where
  plain σ o x := EvmState.stepOfLocal σ cd o x o.kind
  jump σ j a x := keepResourceLocal σ (EvmState.jumpStep j a x)
  stuck := ⟨.fault, .refl⟩

end Sonatina
