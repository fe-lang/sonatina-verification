import Backend.Evm.EvmMachine

/-!
# Checks of the EVM bytes and of the machine

1. The bytes of programs (`encode`, `codeBytes`), the positions of their opcodes, and the
   targets of their jumps. A byte `0x5b` in the data of a `PUSH` is not a target.
2. Runs of the machine (`Machine.run`) at closed arguments: a sum, a storage write, a revert,
   a loop, and a program with each arithmetic operation.
3. Axiom audit of the executable definitions of `Sonatina.EvmCode` and `Sonatina.EvmMachine`.

The kernel compares the two sides of each equality.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmMachine

private abbrev p1 : Fin 32 := ⟨0, by decide⟩
private abbrev p2 : Fin 32 := ⟨1, by decide⟩
private abbrev p32 : Fin 32 := ⟨31, by decide⟩
private abbrev d1 : Fin 16 := ⟨0, by decide⟩
private abbrev d3 : Fin 16 := ⟨2, by decide⟩
private abbrev s1 : Fin 16 := ⟨0, by decide⟩
private abbrev s2 : Fin 16 := ⟨1, by decide⟩
private abbrev s16 : Fin 16 := ⟨15, by decide⟩

/-! ### Programs -/

/-- `7 + 5`, returned as one word. -/
def sum : List Opcode :=
  [.push p1 7, .push p1 5, .add, .push0, .mstore, .push p1 32, .push0, .ret]

/-- The first argument of the call, added to the storage slot `0`. -/
def increment : List Opcode :=
  [.push p1 4, .calldataload, .push0, .sload, .add, .push0, .sstore, .stop]

/-- A revert. -/
def refuse : List Opcode := [.push0, .push0, .revert]

/-- The sum `n + (n - 1) + … + 1` for the first argument `n` of the call, returned as one word.
A call with a value reverts. The loop has the stack `[n, sum]` at its `JUMPDEST`. -/
def triangle : List Opcode :=
  [ .callvalue, .push p1 33, .jumpi,
    .push0, .push p1 4, .calldataload,
    .jumpdest,
    .dup d1, .iszero, .push p1 25, .jumpi,
    .dup d1, .swap s2, .add, .swap s1,
    .push p1 1, .swap s1, .sub,
    .push p1 8, .jump,
    .jumpdest,
    .pop, .push0, .mstore, .push p1 32, .push0, .ret,
    .jumpdest,
    .push0, .push0, .revert ]

/-- Out-of-order `MSTORE`, `MLOAD` past the written end (expanding `activeWords`), overwrite of a
spill slot, and slice `RETURN` starting at byte offset `64` (`[slot2, slot3]`). -/
def memorySlice : List Opcode :=
  [ .push p1 11, .push p1 64, .mstore,
    .push p1 96, .mload,
    .push p1 22, .push0, .mstore,
    .push0, .mload,
    .add, .push p1 96, .mstore,
    .push p1 64, .push p1 64, .ret ]
/-- Eight words: `17 / 3`, `17 % 3`, `17 / 0`, `17 % 0`, `0 - 1`, `(2 ^ 256 - 1) * 2`, the
size of the data of the call, and `2 < 3`. -/
def arithmetic : List Opcode :=
  [ .push p1 3, .push p1 17, .div, .push0, .mstore,
    .push p1 3, .push p1 17, .mod, .push p1 32, .mstore,
    .push0, .push p1 17, .div, .push p1 64, .mstore,
    .push0, .push p1 17, .mod, .push p1 96, .mstore,
    .push p1 1, .push0, .sub, .push p1 128, .mstore,
    .push p32 (2 ^ 256 - 1), .push p1 2, .mul, .push p1 160, .mstore,
    .calldatasize, .push p1 192, .mstore,
    .push p1 3, .push p1 2, .lt, .push p1 224, .mstore,
    .push p2 256, .push0, .ret ]

/-! ### Bytes, positions, and targets -/

theorem encode_sum :
    encode sum = [0x60, 0x07, 0x60, 0x05, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3] := rfl

theorem encode_increment :
    encode increment = [0x60, 0x04, 0x35, 0x5f, 0x54, 0x01, 0x5f, 0x55, 0x00] := rfl

theorem encode_refuse : encode refuse = [0x5f, 0x5f, 0xfd] := rfl

theorem encode_triangle : encode triangle =
    [ 0x34, 0x60, 0x21, 0x57, 0x5f, 0x60, 0x04, 0x35, 0x5b, 0x80, 0x15, 0x60, 0x19, 0x57, 0x80,
      0x91, 0x01, 0x90, 0x60, 0x01, 0x90, 0x03, 0x60, 0x08, 0x56, 0x5b, 0x50, 0x5f, 0x52, 0x60,
      0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd ] := rfl

theorem encode_push2_jumpdest :
    encode [.push p2 0x1234, .jumpdest, .dup d3, .swap s16, .push p32 1] =
    0x61 :: 0x12 :: 0x34 :: 0x5b :: 0x82 :: 0x9f :: 0x7f :: (List.replicate 31 0x00 ++ [0x01]) :=
  rfl

/-- Yellow Paper H.2 tags for all fixed opcodes. This checks byte assignments
independently of the round trip, which recovers `o.byte`. -/
theorem fixedTags :
    ([.stop, .add, .mul, .sub, .div, .mod, .lt, .gt, .eq, .iszero, .callvalue,
      .calldataload, .calldatasize, .pop, .mload, .mstore, .sload, .sstore, .jump,
      .jumpi, .jumpdest, .push0, .ret, .revert] : List Opcode).map Opcode.byte =
    [0x00, 0x01, 0x02, 0x03, 0x04, 0x06, 0x10, 0x11, 0x14, 0x15, 0x34, 0x35,
      0x36, 0x50, 0x51, 0x52, 0x54, 0x55, 0x56, 0x57, 0x5b, 0x5f, 0xf3, 0xfd] := by
  decide +kernel

theorem indexedTags :
    (∀ w : Fin 32, (Opcode.push w 0).byte.toNat = 0x60 + w.val) ∧
    (∀ n : Fin 16, (Opcode.dup n).byte.toNat = 0x80 + n.val) ∧
    (∀ n : Fin 16, (Opcode.swap n).byte.toNat = 0x90 + n.val) := by
  decide +kernel

/-- PUSH2 truncates the high byte and consumes both low bytes, even if
they look like destinations. The following JUMPDEST remains visible. -/
private def withData : List Opcode := [.push0, .push p2 0x125b5b, .jumpdest]

theorem recoverImmediate :
    decodeAt (encode withData) 1 = some (0x61, 0x5b5b) :=
  decode_encode withData 1 (.push p2 0x125b5b) rfl

theorem skipImmediate :
    scan (encode withData) 0 0 = [4] ∧
    (∀ a, (∃ k, jumpTarget withData a = some k) ↔ a ∈ [4]) := by
  have h : scan (encode withData) 0 0 = [4] := scan_encode withData 0
  exact ⟨h, fun a => h ▸ jumpTarget_iff_scan withData a⟩

theorem codeSize_triangle : codeSize triangle = 37 := rfl
theorem offset_triangle_20 : offset triangle 20 = 25 := rfl

theorem jumpTarget_triangle_8 : jumpTarget triangle 8 = some 6 := rfl
theorem jumpTarget_triangle_25 : jumpTarget triangle 25 = some 20 := rfl
theorem jumpTarget_triangle_33 : jumpTarget triangle 33 = some 27 := rfl
theorem jumpTarget_triangle_7 : jumpTarget triangle 7 = none := rfl
theorem jumpTarget_triangle_2 : jumpTarget triangle 2 = none := rfl

theorem jumpTarget_push_data_1 : jumpTarget [.push p2 0x5b5b, .jumpdest, .add] 1 = none := rfl
theorem jumpTarget_push_data_2 : jumpTarget [.push p2 0x5b5b, .jumpdest, .add] 2 = none := rfl
theorem jumpTarget_push_after_data : jumpTarget [.push p2 0x5b5b, .jumpdest, .add] 3 = some 1 := rfl

/-! ### Runs of the machine -/

/-- A call with the value `cv` and the argument words `args` after four bytes. -/
def call (cv : Nat) (args : List Nat) : CallData where
  callvalue := cv
  size := 4 + 32 * args.length
  word := fun a =>
    if a < 4 then 0 else if (a - 4) % 32 = 0 then (nth? args ((a - 4) / 32)).getD 0 else 0

/-- The run of a program from its first opcode, with the words `slots` in the first storage
slots: the bound of the gas, with the returned words and the first storage slots, or with
`none` for a revert. -/
def machineRun (code : List Opcode) (fuel : Nat) (cd : CallData) (slots : List Nat) :
    Option (Nat × Option (List Nat × List Nat)) :=
  (Machine.run cd code fuel
      { pc := 0, stack := [], memory := [], activeWords := 0,
        storage := fun k => (nth? slots k).getD 0 }).map
    fun p => (p.1, p.2.map fun r => (r.1, (List.range slots.length).map r.2))

theorem run_sum : machineRun sum 8 (call 0 []) [] = some (22, some ([12], [])) := by decide +kernel
theorem run_sum_outOfFuel : machineRun sum 7 (call 0 []) [] = none := by decide +kernel

theorem run_increment : machineRun increment 8 (call 0 [5]) [10] = some (24213, some ([], [15])) := by
  decide +kernel
theorem run_increment_wrap : machineRun increment 8 (call 0 [2]) [2 ^ 256 - 1, 7] =
    some (24213, some ([], [1, 7])) := by decide +kernel

theorem run_refuse : machineRun refuse 3 (call 0 []) [] = some (4, none) := by decide +kernel

theorem run_triangle_0 : machineRun triangle 100 (call 0 [0]) [] = some (59, some ([0], [])) := by
  decide +kernel
theorem run_triangle_3 : machineRun triangle 100 (call 0 [3]) [] = some (215, some ([6], [])) := by
  decide +kernel
theorem run_triangle_nonzero_value :
    machineRun triangle 100 (call 1 [3]) [] = some (20, none) := by decide +kernel

theorem run_arithmetic : machineRun arithmetic 100 (call 0 [3]) [] =
    some (148, some ([5, 2, 0, 0, 2 ^ 256 - 1, 2 ^ 256 - 2, 36, 1], [])) := by decide +kernel

theorem run_memorySlice : machineRun memorySlice 100 (call 0 []) [] = some (55, some ([11, 22], [])) := by
  decide +kernel

/-- Observe the stack immediately after executing a straight-line prefix. -/
private def stackAfter (ops : List Opcode) (s : List Nat := []) : Option (List Nat) :=
  go ops.length ⟨0, s, [], 0, fun _ => wordMod⟩
where
  go : Nat → Machine → Option (List Nat)
    | 0, m => some m.stack
    | n+1, m =>
      match m.step (call 0 []) ops with
      | some (.next next) => go n next
      | some (.returned _ _) | some .reverted | none => none

theorem sloadWord : stackAfter [.push0, .sload] = some [0] := rfl

theorem sloadZero : stackAfter [.push0, .sload, .iszero] = some [1] := rfl

/-- The large key aliases slot 1. The backing map distinguishes the two
natural numbers so a missed normalization changes the loaded result. -/
theorem sloadWrappedKey :
    let st := fun j => if j = 1 then wordMod + 9 else 5
    Machine.step (call 0 []) [.sload] ⟨0, [wordMod + 1], [], 0, st⟩ =
      some (.next ⟨1, [9], [], 0, st⟩) := rfl

theorem sstoreWrappedOperands :
    let st := fun j => wordMod + j
    let start : Machine := ⟨0, [wordMod + 1, wordMod + 7], [], 0, st⟩
    let result := Machine.run (call 0 []) [.sstore, .stop] 2 start
    result.map (fun p => (p.1, p.2.map fun r => (r.2 1, r.2 2, r.2 (wordMod + 1)))) =
      some (22100, some (7, wordMod + 2, st (wordMod + 1))) := rfl

/-- A discarded load touches slot 1 even when its raw operand exceeds
the word modulus. A step budget ending before STOP cannot certify a run. -/
theorem confinedRead :
    let start : Machine := ⟨0, [wordMod + 1], [], 0, fun _ => 0⟩
    let checked := Machine.Confined (call 0 []) [.sload, .pop, .stop]
    checked (· = 1) 3 start ∧ ¬checked (· ≠ 1) 3 start ∧ ¬checked (· = 1) 2 start :=
  ⟨⟨rfl, True.intro⟩, fun h => h.1 rfl, fun h => h.2⟩

theorem oversizedOperands :
    stackAfter [.div] [wordMod+4, wordMod+2] = some [2] ∧
    stackAfter [.mod] [5, wordMod] = some [0] ∧
    stackAfter [.lt] [wordMod, 1] = some [1] ∧
    stackAfter [.gt] [1, wordMod] = some [1] ∧
    stackAfter [.eq] [wordMod, 0] = some [1] ∧
    stackAfter [.iszero] [wordMod] = some [1] := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem check_sub_oversized (st : Nat → Nat) :
    Machine.exec (call 0 []) []
      { pc := 0, stack := [5, wordMod + 1], memory := [], activeWords := 0, storage := st } .sub =
      some (.next { pc := 1, stack := [4], memory := [], activeWords := 0, storage := st }) := rfl

theorem check_ret_zero_unaligned (st : Nat → Nat) (mem : List Nat) :
    Machine.exec (call 0 []) []
      { pc := 0, stack := [1, 0], memory := mem, activeWords := 1, storage := st } .ret =
      some (.returned [] st) := rfl

theorem check_ret_zero_gasBound :
    Opcode.gasBound 5 [1, 0] .ret = 0 := rfl

theorem check_gasBound_edges :
    Opcode.gasBound 0 [16, 16] .ret = 3 ∧
    Opcode.gasBound 0 [1] .mload = 9 ∧
    Opcode.gasBound 0 [1, 999] .mstore = 9 ∧
    Opcode.gasBound 0 [1] .mstore = 0 := by
  decide

theorem check_indexAt_offset :
    indexAt increment (offset increment 3) = some 3 := by
  decide

theorem check_indexAt_offset_open (code : List Opcode) (k : Nat) (o : Opcode)
    (h : nth? code k = some o) : indexAt code (offset code k) = some k :=
  indexAt_offset code k o h

theorem check_wellFormed_step_open (cd : CallData) (code : List Opcode) (m m' : Machine)
    (hwf : m.WellFormed) (hs : m.step cd code = some (.next m')) : m'.WellFormed :=
  hwf.step hs

/-- An arbitrary storage value goes through SLOAD, memory and RETURN.
The stack and memory theorem needs no storage-range assumption. -/
theorem storageReturnWord (cd : CallData) (st : Nat → Nat) : wrap256 (st 0) < wordMod := by
  let code : List Opcode := [.push0, .sload, .push0, .mstore, .push p1 32, .push0, .ret]
  have run : Machine.Ends cd code ⟨0, [], [], 0, st⟩ 2115 (some ([wrap256 (st 0)], st)) :=
    Machine.run_sound 7 _ _ _ (by with_unfolding_all rfl)
  exact Machine.entry_words run _ (.head _)

theorem check_ends_complete_det (cd : CallData) (code : List Opcode) (m : Machine)
    (g₁ g₂ : Nat) (r₁ r₂ : Option (List Nat × (Nat → Nat)))
    (h₁ : Machine.Ends cd code m g₁ r₁) (h₂ : Machine.Ends cd code m g₂ r₂) :
    (∃ n, Machine.run cd code n m = some (g₁, r₁)) ∧ g₁ = g₂ ∧ r₁ = r₂ :=
  ⟨h₁.complete, h₁.det h₂⟩

theorem check_symbolic_add_step (cd : CallData) (a b : Nat) (t mem : List Nat) (aw : Nat)
    (st : Nat → Nat) (hlen : t.length + 2 ≤ 1024) :
    Machine.step cd [.add]
      { pc := 0, stack := a :: b :: t, memory := mem, activeWords := aw, storage := st } =
      some (.next
        { pc := 1, stack := wrap256 (a + b) :: t, memory := mem, activeWords := aw,
          storage := st }) := by
  simp only [Machine.step, nth?, Option.bind_some, Machine.exec, Machine.binary, Machine.advance,
    Machine.bounded, List.length_cons]
  rw [if_pos hlen, if_pos (Nat.le_of_succ_le hlen)]

/-! ### Entry and successor stack bounds -/

theorem run_stop_oversized_entry (cd : CallData) (st : Nat → Nat) :
    Machine.run cd [.stop] 1 ⟨0, List.replicate 1025 0, [], 0, st⟩ = none :=
  Machine.run_oversized_entry _ (by simp only [List.length_replicate]; decide)

/-- A reducing opcode would bring the stack back within bounds if allowed to run. -/
theorem run_pop_oversized_entry (cd : CallData) (st : Nat → Nat) :
    Machine.run cd [.pop, .stop] 2 ⟨0, List.replicate 1025 0, [], 0, st⟩ = none :=
  Machine.run_oversized_entry _ (by simp only [List.length_replicate]; decide)

theorem run_stop_full_stack (cd : CallData) (st : Nat → Nat) :
    Machine.run cd [.stop] 1 ⟨0, List.replicate 1024 0, [], 0, st⟩ =
      some (0, some ([], st)) := by
  simp only [Machine.run, Machine.step, List.length_replicate, if_pos (Nat.le_refl _)]
  rfl

theorem step_push0_full_stack (cd : CallData) (st : Nat → Nat) :
    Machine.step cd [.push0] ⟨0, List.replicate 1024 0, [], 0, st⟩ = none := by
  simp only [Machine.step, nth?, Option.bind_some, Machine.exec, Machine.advance,
    Machine.bounded, List.length_cons, List.length_replicate, if_pos (Nat.le_refl _)]
  rfl

/-! ### Axiom audit -/

/-! #### `Sonatina.EvmCode` -/

/-- info: 'Sonatina.jumpTarget_iff_scan' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.jumpTarget_iff_scan

/-- info: 'Sonatina.scan_encode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.scan_encode

/-- info: 'Sonatina.decode_encode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.decode_encode

/-- info: 'Sonatina.instDecidableEqOpcode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instDecidableEqOpcode

/-- info: 'Sonatina.beBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.beBytes

/-- info: 'Sonatina.beBytesAux' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.beBytesAux

/-- info: 'Sonatina.Opcode.size_pos' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Opcode.size_pos

/-- info: 'Sonatina.indexAt_offset' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.indexAt_offset

/-- info: 'Sonatina.Opcode.byte' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Opcode.byte

/-- info: 'Sonatina.Opcode.width' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Opcode.width

/-- info: 'Sonatina.Opcode.value' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Opcode.value

/-- info: 'Sonatina.Opcode.bytes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Opcode.bytes

/-- info: 'Sonatina.Opcode.size' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Opcode.size

/-- info: 'Sonatina.encode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.encode

/-- info: 'Sonatina.codeSize' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.codeSize

/-- info: 'Sonatina.offset' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.offset

/-- info: 'Sonatina.indexAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.indexAt

/-- info: 'Sonatina.jumpTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.jumpTarget

/-- info: 'Sonatina.codeBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.codeBytes


/-! #### `Sonatina.EvmMachine` -/

/-- info: 'Sonatina.Machine.entry_words' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.entry_words

/-- info: 'Sonatina.maxNat' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.maxNat

/-- info: 'Sonatina.exchange' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.exchange

/-- info: 'Sonatina.memRead' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memRead

/-- info: 'Sonatina.memWrite' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memWrite

/-- info: 'Sonatina.memSlice' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memSlice

/-- info: 'Sonatina.takePadAux' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.takePadAux

/-- info: 'Sonatina.memoryGas' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memoryGas

/-- info: 'Sonatina.Opcode.gasBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Opcode.gasBound

/-- info: 'Sonatina.Machine.advance' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.advance

/-- info: 'Sonatina.Machine.unary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.unary

/-- info: 'Sonatina.Machine.binary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.binary

/-- info: 'Sonatina.Machine.jumpTo' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.jumpTo

/-- info: 'Sonatina.Machine.exec' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.exec

/-- info: 'Sonatina.Machine.bounded' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.bounded

/-- info: 'Sonatina.Machine.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.step

/-- info: 'Sonatina.Machine.gasBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.gasBound

/-- info: 'Sonatina.Machine.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.run

/-! #### `Backend.Evm.Word` -/

/-- info: 'Sonatina.wordMod' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.wordMod

/-- info: 'Sonatina.wrap256' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.wrap256

/-- info: 'Sonatina.Checks.EvmMachine.sum' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmMachine.sum

/-- info: 'Sonatina.Checks.EvmMachine.increment' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmMachine.increment

/-- info: 'Sonatina.Checks.EvmMachine.triangle' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmMachine.triangle

/-- info: 'Sonatina.Checks.EvmMachine.memorySlice' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmMachine.memorySlice

/-- info: 'Sonatina.Checks.EvmMachine.arithmetic' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmMachine.arithmetic

/-- info: 'Sonatina.Machine.WellFormed.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.WellFormed.step

/-- info: 'Sonatina.Machine.WellFormed.reaches' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.WellFormed.reaches

/-- info: 'Sonatina.Machine.Ends.complete' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.Machine.Ends.complete

/-- info: 'Sonatina.Machine.Ends.det' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.Ends.det

end Sonatina.Checks.EvmMachine

/-- info: 'Sonatina.nth?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.nth?
