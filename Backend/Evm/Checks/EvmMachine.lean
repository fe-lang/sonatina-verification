import Backend.Evm.Steps.Message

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

/-- The wire image uses exactly four selector bytes followed by complete ABI words. -/
theorem messageABI :
    Typed.Message.payload (some 0x12345678) [1,2] =
      [0x12,0x34,0x56,0x78] ++ beBytes 32 1 ++ beBytes 32 2 ∧
    Typed.Message.payload none [] = [] := by decide +kernel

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
    ([.stop, .add, .mul, .sub, .div, .mod, .lt, .gt, .eq, .iszero, .keccak256, .plain .caller, .callvalue,
      .calldataload, .calldatasize, .pop, .mload, .mstore, .sload, .sstore, .jump,
      .jumpi, .jumpdest, .push0, .ret, .revert] : List Opcode).map Opcode.byte =
    [0x00, 0x01, 0x02, 0x03, 0x04, 0x06, 0x10, 0x11, 0x14, 0x15, 0x20, 0x33, 0x34, 0x35,
      0x36, 0x50, 0x51, 0x52, 0x54, 0x55, 0x56, 0x57, 0x5b, 0x5f, 0xf3, 0xfd] := by
  decide +kernel

theorem scalarTags :
    ([.plain .sdiv,.plain .smod,.exp,.plain .signextend,.plain .slt,.plain .sgt,
      .plain .and,.plain .or,.plain .xor,.plain .not,.plain .byteAt,
      .plain .shl,.plain .shr,.plain .sar,.plain .address,.plain .origin,
      .codesize,.codecopy,.plain .gasprice,.plain .coinbase,.plain .timestamp,
      .plain .number,.plain .prevrandao,.plain .gaslimit,.plain .chainid,.selfbalance,
      .plain .basefee,.tload,.tstore] : List Opcode).map Opcode.byte =
    [0x05,0x07,0x0a,0x0b,0x12,0x13,0x16,0x17,0x18,0x19,0x1a,0x1b,0x1c,0x1d,
     0x30,0x32,0x38,0x39,0x3a,0x41,0x42,0x43,0x44,0x45,0x46,0x47,0x48,0x5c,0x5d] := by
  decide +kernel

theorem indexedTags :
    (∀ w : Fin 32, (Opcode.push w 0).byte.toNat = 0x60 + w.val) ∧
    (∀ n : Fin 16, (Opcode.dup n).byte.toNat = 0x80 + n.val) ∧
    (∀ n : Fin 16, (Opcode.swap n).byte.toNat = 0x90 + n.val) ∧
    (∀ n : Fin 5, (Opcode.log n).byte.toNat = 0xa0 + n.val) := by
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
def call (cv : Nat) (args : List Nat) : CallData :=
  let cd := CallData.ofWords 0 cv args
  { cd with bytes := [0,0,0,0] ++ cd.bytes }

set_option backward.match.sparseCases false in
/-- Compare raw return bytes and the original slots. The programs below
emit no logs and use empty revert data. -/
def machineRun (code : List Opcode) (fuel : Nat) (cd : CallData) (slots : List Nat) :
    Option (Nat × Option (Bytes × List Nat)) := do
  let (g, out) ← Machine.run cd code fuel ⟨0, [], World.entry (fun k => nthD slots k 0)⟩
  match out with
  | .returned data st [] _ _ => some (g, some (data, (List.range slots.length).map st))
  | .reverted [] => some (g, none)
  | _ => none

theorem run_sum : machineRun sum 8 (call 0 []) [] = some (22, some (beBytes 32 12, [])) := by decide +kernel
theorem run_sum_outOfFuel : machineRun sum 7 (call 0 []) [] = none := by decide +kernel

theorem run_increment : machineRun increment 8 (call 0 [5]) [10] = some (24213, some ([], [15])) := by
  decide +kernel
theorem run_increment_wrap : machineRun increment 8 (call 0 [2]) [2 ^ 256 - 1, 7] =
    some (24213, some ([], [1, 7])) := by decide +kernel

theorem run_refuse : machineRun refuse 3 (call 0 []) [] = some (4, none) := by decide +kernel

theorem run_triangle_0 : machineRun triangle 100 (call 0 [0]) [] = some (59, some (beBytes 32 0, [])) := by
  decide +kernel
theorem run_triangle_3 : machineRun triangle 100 (call 0 [3]) [] = some (215, some (beBytes 32 6, [])) := by
  decide +kernel
theorem run_triangle_nonzero_value :
    machineRun triangle 100 (call 1 [3]) [] = some (20, none) := by decide +kernel

theorem run_arithmetic : machineRun arithmetic 100 (call 0 [3]) [] =
    some (148, some ([5, 2, 0, 0, 2 ^ 256 - 1, 2 ^ 256 - 2, 36, 1].flatMap (beBytes 32), [])) := by decide +kernel

theorem run_memorySlice : machineRun memorySlice 100 (call 0 []) [] = some (55, some (beBytes 32 11 ++ beBytes 32 22, [])) := by
  decide +kernel

/-- Observe the stack immediately after executing a straight-line prefix. -/
private def stackAfter (ops : List Opcode) (s : List Nat := []) : Option (List Nat) :=
  go ops.length ⟨0, s, World.entry (fun _ => wordMod)⟩
where
  go : Nat → Machine → Option (List Nat)
    | 0, m => some m.stack
    | n+1, m =>
      match m.step (call 0 []) ops with
      | some (.next next) => go n next
      | some (.halt _) | none => none

theorem sloadWord : stackAfter [.push0, .sload] = some [0] := rfl

theorem sloadZero : stackAfter [.push0, .sload, .iszero] = some [1] := rfl

/-- The large key aliases slot 1. The backing map distinguishes the two
natural numbers so a missed normalization changes the loaded result. -/
theorem sloadWrappedKey :
    let st := fun j => if j = 1 then wordMod + 9 else 5
    Machine.step (call 0 []) [.sload] ⟨0, [wordMod + 1], World.entry st⟩ =
      some (.next ⟨1, [9], World.entry st⟩) := rfl

set_option backward.match.sparseCases false in
theorem sstoreWrappedOperands :
    let st := fun j => wordMod + j
    let start : Machine := ⟨0, [wordMod + 1, wordMod + 7], World.entry st⟩
    let result := Machine.run (call 0 []) [.sstore, .stop] 2 start
    (result.bind fun
      | (g, .returned [] dst [] _ _) => some (g, dst 1, dst 2, dst (wordMod+1))
      | _ => none) = some (22100, 7, wordMod + 2, st (wordMod + 1)) := rfl

/-- A discarded load touches slot 1 even when its raw operand exceeds
the word modulus. A step budget ending before STOP cannot certify a run. -/
theorem confinedRead :
    let start : Machine := ⟨0, [wordMod + 1], World.entry (fun _ => 0)⟩
    let checked := Machine.Confined (call 0 []) [.sload, .pop, .stop]
    checked (· = .sload 1) 3 start ∧ ¬checked (· ≠ .sload 1) 3 start ∧ ¬checked (· = .sload 1) 2 start :=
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
      { pc := 0, stack := [5, wordMod + 1], world := World.entry st } .sub =
      some (.next { pc := 1, stack := [4], world := World.entry st }) := rfl

theorem check_ret_zero_unaligned (st : Nat → Nat) (mem : Memory) :
    Machine.exec (call 0 []) []
      { pc := 0, stack := [1, 0], world := .basic mem 1 st [] } .ret =
      some (.halt (.returned [] st [])) := rfl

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
theorem storageReturnWord (cd : CallData) (st : Storage) : wrap256 (st 0) < wordMod := by
  let code : List Opcode := [.push0, .sload, .push0, .mstore, .push p1 32, .push0, .ret]
  have run : Machine.Ends cd code ⟨0, [], World.entry st⟩ 2115
      (.returned (memReadBytes (memWriteWord (fun _ => 0) 0 (wrap256 (st 0))) 0 32) st []) :=
    Machine.run_sound 7 _ _ _ (by with_unfolding_all rfl)
  rw [memReadBytes_writeWord] at run
  have range := Machine.entry_words run 0
  change readBE 32 (beBytes 32 (wrap256 (st 0))) < wordMod at range
  rw [readBE_word,wrap256_idempotent] at range
  exact range

theorem check_ends_complete_det (cd : CallData) (code : List Opcode) (m : Machine)
    (g₁ g₂ : Nat) (r₁ r₂ : Outcome)
    (h₁ : Machine.Ends cd code m g₁ r₁) (h₂ : Machine.Ends cd code m g₂ r₂) :
    (∃ n, Machine.run cd code n m = some (g₁, r₁)) ∧ g₁ = g₂ ∧ r₁ = r₂ :=
  ⟨h₁.complete, h₁.det h₂⟩

theorem check_symbolic_add_step (cd : CallData) (a b : Nat) (t : List Nat)
    (w : World) (hlen : t.length + 2 ≤ 1024) :
    Machine.step cd [.plain .add] ⟨0, a :: b :: t, w⟩ =
      some (.next ⟨1, wrap256 (a+b) :: t, w⟩) := by
  rw [Machine.step, if_pos (show (a :: b :: t).length ≤ 1024 from hlen)]
  change Machine.bounded (.next ⟨1, wrap256 (a+b) :: t, w⟩) = _
  rw [Machine.bounded]
  exact if_pos (Nat.le_of_succ_le hlen)

/-! ### Entry and successor stack bounds -/

private theorem height (n : Nat) : (List.replicate n (0 : Nat)).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem run_stop_oversized_entry (cd : CallData) (st : Nat → Nat) :
    Machine.run cd [.stop] 1 ⟨0, List.replicate 1025 0, World.entry st⟩ = none :=
  Machine.run_oversized_entry _ (show 1024 < (List.replicate 1025 (0 : Nat)).length by
    rw [height]; exact Nat.lt_succ_self _)

/-- A reducing opcode would bring the stack back within bounds if allowed to run. -/
theorem run_pop_oversized_entry (cd : CallData) (st : Nat → Nat) :
    Machine.run cd [.pop, .stop] 2 ⟨0, List.replicate 1025 0, World.entry st⟩ = none :=
  Machine.run_oversized_entry _ (show 1024 < (List.replicate 1025 (0 : Nat)).length by
    rw [height]; exact Nat.lt_succ_self _)

theorem run_stop_full_stack (cd : CallData) (st : Nat → Nat) :
    Machine.run cd [.stop] 1 ⟨0, List.replicate 1024 0, World.entry st⟩ =
      some (0, .returned [] st []) := by
  have fits : (List.replicate 1024 (0 : Nat)).length ≤ 1024 := Nat.le_of_eq (height _)
  rw [Machine.run_succ, Machine.step]
  dsimp only
  rw [if_pos fits]
  rfl

theorem step_push0_full_stack (cd : CallData) (st : Nat → Nat) :
    Machine.step cd [.push0] ⟨0, List.replicate 1024 0, World.entry st⟩ = none := by
  have full := height 1024
  generalize List.replicate 1024 (0 : Nat) = s at full ⊢
  rw [Machine.step, if_pos (show s.length ≤ 1024 from Nat.le_of_eq full)]
  change Machine.bounded (.next ⟨1, 0 :: s, World.entry st⟩) = none
  rw [Machine.bounded]
  apply if_neg
  change ¬ s.length + 1 ≤ 1024
  rw [full]
  exact Nat.not_succ_le_self _

/-! ### Byte addressing, execution environment and permissions -/

private def env : CallData := .basic (wordMod + 13) 0 [0xde,0xad,0xbe,0xef]
  (fun bs => if bs = [0xaa,0xbb,0] then wordMod + 19 else 0)

theorem environment :
    env.word 1 = 0xadbeef * 256 ^ 29 ∧ env.word 4 = 0 ∧
    Machine.run env [.plain .caller, .push0, .mstore, .push p1 32, .push0, .ret] 6
      ⟨0, [], World.entry id⟩ = some (15, .returned (beBytes 32 13) id []) := by
  exact ⟨rfl,rfl,rfl⟩

theorem wordABI (n : Nat) :
    (CallData.ofWords 0 0 [5,n]).word 32 = wrap256 n :=
  CallData.ofWords_word 0 0 [5,n] 1

/-- A store at 2 crosses the first word boundary. Reloading at 3 shifts both low bytes. -/
private def twoBytes : World :=
  .basic (memWriteWord (fun _ => 0) 2 0xaabb) 2 id []

theorem overlappingWord :
    Machine.step env [.mstore] ⟨0, [2,0xaabb], World.entry id⟩ = some (.next ⟨1,[],twoBytes⟩) ∧
    Machine.step env [.mload] ⟨0, [3], twoBytes⟩ = some (.next ⟨1,[0xaabb00],twoBytes⟩) ∧
    memReadBytes twoBytes.memory 31 4 = [0,0xaa,0xbb,0] :=
  ⟨rfl,rfl,rfl⟩

theorem terminalSlices :
    Machine.run env [.ret] 1 ⟨0,[31,3],twoBytes⟩ =
      some (0,.returned [0,0xaa,0xbb] id []) ∧
    Machine.run env [.revert] 1 ⟨0,[33,32],twoBytes⟩ =
      some (3,.reverted (0xbb :: List.replicate 31 0)) ∧
    Machine.run env [.revert] 1 ⟨0,[wordMod-1,0],twoBytes⟩ = some (0,.reverted []) :=
  ⟨rfl,rfl,rfl⟩

theorem hashBytes :
    Machine.step env [.keccak256] ⟨0,[32,3],twoBytes⟩ = some (.next ⟨1,[19],twoBytes⟩) ∧
    Opcode.gasBound 0 [1,33] .keccak256 = 48 ∧
    Opcode.gasBound 2 [1,33] .keccak256 = 42 := ⟨rfl,rfl,rfl⟩

private abbrev log3 : Opcode := .log ⟨3, by decide⟩

theorem orderedLog :
    Machine.run env [log3,.stop] 2 ⟨0,[32,3,9,8,7],twoBytes⟩ =
      some (1524,.returned [] id [⟨[9,8,7],[0xaa,0xbb,0]⟩]) ∧
    Machine.run env [log3,.stop] 2 ⟨0,[32,3,9,8],twoBytes⟩ = none ∧
    Machine.run env [log3,.revert] 2 ⟨0,[32,3,9,8,7,32,1],twoBytes⟩ =
      some (1524,.reverted [0xaa]) := ⟨rfl,rfl,rfl⟩

theorem logCosts :
    ∀ n : Fin 5, Opcode.gasBound 0 [31,2] (.log n) = 397 + 375 * n.val := by
  decide +kernel

private def readOnly : Access → Prop
  | .sload _ | .tload _ | .selfbalance => True
  | .sstore _ | .tstore _ | .log | .external _ | .query => False

/-- The same storage key may be read but cannot be written, even when the
write would leave the stored value unchanged. LOG0 still requires permission. -/
theorem staticMode :
    Machine.Confined env [.sload,.stop] readOnly 2 ⟨0,[7],twoBytes⟩ ∧
    ¬ Machine.Confined env [.sstore,.stop] readOnly 2 ⟨0,[7,7],twoBytes⟩ ∧
    ¬ Machine.Confined env [.log ⟨0,by decide⟩,.stop] readOnly 2 ⟨0,[0,0],twoBytes⟩ :=
  ⟨⟨trivial,trivial⟩,fun h => h.1,fun h => h.1⟩

theorem transientStatic :
    Machine.Confined env [.tload,.stop] readOnly 2 ⟨0,[5],twoBytes⟩ ∧
    ¬ Machine.Confined env [.tstore,.stop] readOnly 2 ⟨0,[5,0],twoBytes⟩ :=
  ⟨⟨trivial,trivial⟩,fun h => h.1⟩

theorem transientRoundTrip :
    Machine.run env [.tstore,.tload,.push0,.mstore,.push p1 32,.push0,.ret] 7
      ⟨0,[5,wordMod+7,5],World.entry id⟩ =
      some (213,.returned (beBytes 32 7) id [] (Machine.store (fun _ => 0) 5 (wordMod+7))) := rfl

private def callback (present : Bool) : CallHost where
  invoke _ _ _ _ :=
    { success := true, data := [0x7f], storage := fun _ => 6, transient := fun _ => 7
      balance := 11, present, token := fun i => 20 + i }
  query _ _ _ _ := 0

set_option backward.match.sparseCases false in
private def callbackResult (present : Bool) : Option (Bytes × Nat × Nat × Nat) := do
  let w := { twoBytes with session := some {host := callback present} }
  let some (_, .returned data st [] tr (some token)) :=
    Machine.run { env with present := !present }
      [.call,.pop,.sstore,.tstore,.ret] 5
      ⟨0,[100,1,0,0,0,32,2, 3,15, 3,17, 32,2],w⟩ | none
  return (data,st 3,tr 3,token 9)

/-- The callback's owner status takes precedence in either direction.
A one-byte result leaves the second byte of the output window in place.
Both storage spaces and the opaque account snapshot survive RETURN. -/
theorem callbackCommit :
    callbackResult false = some ([0x7f,0xbb],6,7,29) ∧
    callbackResult true = some ([0x7f,0xbb],15,17,29) := by decide +kernel

/-- RETURNDATACOPY rejects out-of-range slices instead of zero filling.
A valid copy retains both the untouched output suffix and the full reply. -/
theorem returnWindow :
    let w := { twoBytes with session := some {host := callback true}, returnData := [1,2,3] }
    Machine.step env [.returndatacopy] ⟨0,[32,2,2],w⟩ = none ∧
    Machine.step env [.returndatacopy] ⟨0,[32,4,0],w⟩ = none ∧
    Machine.run env [.returndatacopy,.returndatasize,.pop,.ret] 4
      ⟨0,[32,2,1,32,2],w⟩ = some (10,.returned [3,0xbb] id [] w.transient w.snapshot) :=
  ⟨rfl,rfl,rfl⟩

/-- The two tail bytes are visible to the copy, followed by a padded zero. -/
theorem tailReturn :
    Machine.run {env with codeTail := [0x5b,0xab]}
      [.codecopy,.ret] 2 ⟨0,[64,2,3,64,3],World.entry id⟩ =
      some (15,.returned [0x5b,0xab,0] id []) ∧
    Machine.step {env with codeTail := [0x5b,0xab]} [.codesize,.stop]
      ⟨0,[],twoBytes⟩ = some (.next ⟨1,[4],twoBytes⟩) := ⟨rfl,rfl⟩

theorem signedEdges :
    PlainOp.sdiv.eval env [wordMod-7,3] = some [wordMod-2] ∧
    PlainOp.smod.eval env [wordMod-7,3] = some [wordMod-1] ∧
    PlainOp.sdiv.eval env [2^255,wordMod-1] = some [2^255] ∧
    PlainOp.signextend.eval env [0,0x80] = some [wordMod-128] ∧
    PlainOp.sar.eval env [256,wordMod-1] = some [wordMod-1] ∧
    PlainOp.shl.eval env [256,1] = some [0] ∧
    PlainOp.byteAt.eval env [30,0xabcd] = some [0xab] := by decide +kernel

theorem expEdges :
    Opcode.gasBound 0 [2,0] .exp = 10 ∧
    Opcode.gasBound 0 [2,255] .exp = 60 ∧
    Opcode.gasBound 0 [2,256] .exp = 110 ∧
    Opcode.gasBound 0 [2,wordMod-1] .exp = 1610 ∧
    Machine.step env [.exp] ⟨0,[2,256],twoBytes⟩ = some (.next ⟨1,[0],twoBytes⟩) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem staticFrame {cd : CallData} {code : List Opcode} {m n : Machine} {g : Nat}
    (run : Machine.ReachesIn cd code readOnly m g n) :
    (∀ j, n.world.storage j = m.world.storage j) ∧ n.world.logs = m.world.logs :=
  ⟨fun j => run.frame.1 (fun _ h => h) j (fun h => h),run.frame.2 (fun h => h)⟩

theorem cleanAbove {cd : CallData} {code : List Opcode} {m : Machine} {st : Storage} {g : Nat}
    (run : Machine.Reaches cd code ⟨0,[],World.entry st⟩ g m) :
    ∀ i, 32 * m.world.activeWords ≤ i → m.world.memory i = 0 :=
  (Machine.entry_range run).clean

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

/-- info: 'Sonatina.memReadBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memReadBytes

/-- info: 'Sonatina.memWriteBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memWriteBytes

/-- info: 'Sonatina.memReadWord_writeWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memReadWord_writeWord

/-- info: 'Sonatina.memReadWord_disjoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memReadWord_disjoint

/-- info: 'Sonatina.memoryGas' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.memoryGas

/-- info: 'Sonatina.Opcode.gasBound' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Opcode.gasBound

/-- info: 'Sonatina.Machine.advance' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.advance

/-- info: 'Sonatina.Machine.ReachesIn.frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.ReachesIn.frame

/-- info: 'Sonatina.Machine.entry_range' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.entry_range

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

/-- info: 'Sonatina.Machine.Ends.complete' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.Ends.complete

/-- info: 'Sonatina.Machine.Ends.det' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.Ends.det

end Sonatina.Checks.EvmMachine

/-- info: 'Sonatina.nth?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.nth?
