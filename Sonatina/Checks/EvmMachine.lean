import Sonatina.EvmMachine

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

/-! ### Programs -/

/-- `7 + 5`, returned as one word. -/
def sum : List Opcode :=
  [.push 0 7, .push 0 5, .add, .push0, .mstore, .push 0 32, .push0, .ret]

/-- The first argument of the call, added to the storage slot `0`. -/
def increment : List Opcode :=
  [.push 0 4, .calldataload, .push0, .sload, .add, .push0, .sstore, .stop]

/-- A revert. -/
def refuse : List Opcode := [.push0, .push0, .revert]

/-- The sum `n + (n - 1) + … + 1` for the first argument `n` of the call, returned as one word.
A call with a value reverts. The loop has the stack `[n, sum]` at its `JUMPDEST`. -/
def triangle : List Opcode :=
  [ .callvalue, .push 0 33, .jumpi,
    .push0, .push 0 4, .calldataload,
    .jumpdest,
    .dup 0, .iszero, .push 0 25, .jumpi,
    .dup 0, .swap 1, .add, .swap 0,
    .push 0 1, .swap 0, .sub,
    .push 0 8, .jump,
    .jumpdest,
    .pop, .push0, .mstore, .push 0 32, .push0, .ret,
    .jumpdest,
    .push0, .push0, .revert ]

/-- Out-of-order `MSTORE`, `MLOAD` past the written end (expanding `activeWords`), overwrite of a
spill slot, and slice `RETURN` starting at byte offset `64` (`[slot2, slot3]`). -/
def memorySlice : List Opcode :=
  [ .push 0 11, .push 0 64, .mstore,
    .push 0 96, .mload,
    .push 0 22, .push0, .mstore,
    .push0, .mload,
    .add, .push 0 96, .mstore,
    .push 0 64, .push 0 64, .ret ]
/-- Eight words: `17 / 3`, `17 % 3`, `17 / 0`, `17 % 0`, `0 - 1`, `(2 ^ 256 - 1) * 2`, the
size of the data of the call, and `2 < 3`. -/
def arithmetic : List Opcode :=
  [ .push 0 3, .push 0 17, .div, .push0, .mstore,
    .push 0 3, .push 0 17, .mod, .push 0 32, .mstore,
    .push0, .push 0 17, .div, .push 0 64, .mstore,
    .push0, .push 0 17, .mod, .push 0 96, .mstore,
    .push 0 1, .push0, .sub, .push 0 128, .mstore,
    .push 31 (2 ^ 256 - 1), .push 0 2, .mul, .push 0 160, .mstore,
    .calldatasize, .push 0 192, .mstore,
    .push 0 3, .push 0 2, .lt, .push 0 224, .mstore,
    .push 1 256, .push0, .ret ]

/-! ### Bytes, positions, and targets -/

example : encode sum = [0x60, 0x07, 0x60, 0x05, 0x01, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3] := rfl

example : encode increment = [0x60, 0x04, 0x35, 0x5f, 0x54, 0x01, 0x5f, 0x55, 0x00] := rfl

example : encode refuse = [0x5f, 0x5f, 0xfd] := rfl

example : encode triangle =
    [ 0x34, 0x60, 0x21, 0x57, 0x5f, 0x60, 0x04, 0x35, 0x5b, 0x80, 0x15, 0x60, 0x19, 0x57, 0x80,
      0x91, 0x01, 0x90, 0x60, 0x01, 0x90, 0x03, 0x60, 0x08, 0x56, 0x5b, 0x50, 0x5f, 0x52, 0x60,
      0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd ] := rfl

example : encode [.push 1 0x1234, .jumpdest, .dup 2, .swap 15, .push 31 1] =
    0x61 :: 0x12 :: 0x34 :: 0x5b :: 0x82 :: 0x9f :: 0x7f :: (List.replicate 31 0x00 ++ [0x01]) :=
  rfl

example : codeSize triangle = 37 := rfl
example : offset triangle 20 = 25 := rfl

example : jumpTarget triangle 8 = some 6 := rfl
example : jumpTarget triangle 25 = some 20 := rfl
example : jumpTarget triangle 33 = some 27 := rfl
example : jumpTarget triangle 7 = none := rfl
example : jumpTarget triangle 2 = none := rfl

example : jumpTarget [.push 1 0x5b5b, .jumpdest, .add] 1 = none := rfl
example : jumpTarget [.push 1 0x5b5b, .jumpdest, .add] 2 = none := rfl
example : jumpTarget [.push 1 0x5b5b, .jumpdest, .add] 3 = some 1 := rfl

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

example : machineRun sum 8 (call 0 []) [] = some (22, some ([12], [])) := by decide +kernel
example : machineRun sum 7 (call 0 []) [] = none := by decide +kernel

example : machineRun increment 8 (call 0 [5]) [10] = some (24213, some ([], [15])) := by
  decide +kernel
example : machineRun increment 8 (call 0 [2]) [2 ^ 256 - 1, 7] =
    some (24213, some ([], [1, 7])) := by decide +kernel

example : machineRun refuse 3 (call 0 []) [] = some (4, none) := by decide +kernel

example : machineRun triangle 100 (call 0 [0]) [] = some (59, some ([0], [])) := by
  decide +kernel
example : machineRun triangle 100 (call 0 [3]) [] = some (215, some ([6], [])) := by
  decide +kernel
example : machineRun triangle 100 (call 1 [3]) [] = some (20, none) := by decide +kernel

example : machineRun arithmetic 100 (call 0 [3]) [] =
    some (148, some ([5, 2, 0, 0, 2 ^ 256 - 1, 2 ^ 256 - 2, 36, 1], [])) := by decide +kernel

example : machineRun memorySlice 100 (call 0 []) [] = some (55, some ([11, 22], [])) := by
  decide +kernel

/-! ### Axiom audit -/

/-! #### `Sonatina.EvmCode` -/

/-- info: 'Sonatina.instDecidableEqOpcode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instDecidableEqOpcode

/-- info: 'Sonatina.beBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.beBytes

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

end Sonatina.Checks.EvmMachine
