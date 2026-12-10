import EvmBridge.Transition
import EvmBridge.Checks.Machine
import Frontend.Checks.Agreement

/-!
# Checks of the machine code of the transitions of a Stele contract

The contract is `Frontend.Checks.demo`.

1. Each transition of the fragment has a machine code (`compileTransition`), with the numbers
   of its opcodes and of its bytes. A transition out of the fragment has none.
2. Each check runs one transition three times, from one value of the call, one list of
   arguments, and the words of the first storage slots (`agrees`). The first run is the code
   execution function `Ξ` of EVMLean on the bytes of the machine code (`evmRun`), with the
   arguments as the words of the data of the call after four bytes. The second run is the run
   of the body by the executable semantics of EquiVM (`interpret`), and the third run is the
   run of the MiniStele function (`observe`). The three observations are equal: the returned
   words and the words of the storage slots of the account, or a revert.
3. Runs of `Ξ` from a storage with words at keys that the layout of the contract does not
   own: the words are at these keys at the end.
4. The gas that `Ξ` uses on runs with `SLOAD` and `SSTORE`, and the end with no gas left with
   one unit of gas less.
5. A call with data shorter than the selector and the arguments reverts.
6. The axioms of the three run theorems of `EvmBridge.Transition`.

The checks of the runs are compiled observations.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmBridge

open Frontend.Checks (demo wideContract interpret interpretWide observe observeIn)

/-- The opcodes of the machine code of a transition of the contract. -/
def codeOf (name : String) : Option (List Opcode) :=
  match Frontend.compileTransition demo name with
  | .ok c => some c.code
  | .error _ => none

/-- The numbers of the opcodes and of the bytes of the machine code of a transition. -/
def sizeOf (name : String) : Option (Nat × Nat) :=
  (codeOf name).map fun code => (code.length, (encode code).length)

/-- The run of `Ξ` on the bytes of a transition, with the gas `gas`. -/
def transitionRun (name : String) (gas cv : Nat) (args slots : List Nat) : Option Observation :=
  (codeOf name).map fun code => evmRun code gas cv args slots

/-- The run of `Ξ` on the bytes of a transition, the run of the interpreter of Stele, and the
run of the MiniStele function have one observation. -/
def agrees (name : String) (cv : Nat) (args slots : List Nat) : Bool :=
  match transitionRun name 1000000 cv args slots with
  | some (.returned _ words after) =>
      interpret name 4096 cv args slots == .returned words after
        && observe name 64 cv args slots == .returned words after
  | some (.reverted _) =>
      interpret name 4096 cv args slots == .reverted
        && observe name 64 cv args slots == .reverted
  | some .outOfGas => false
  | some .other => false
  | none => false

/-! ### The machine codes -/

#guard sizeOf "update" = some (60, 69)
#guard sizeOf "larger" = some (59, 71)
#guard sizeOf "sum" = some (86, 104)
#guard sizeOf "guarded" = some (127, 149)
#guard sizeOf "lazy" = some (119, 141)
#guard sizeOf "choose" = some (75, 93)
#guard sizeOf "put" = some (69, 88)
#guard sizeOf "fill" = some (71, 92)
#guard sizeOf "pay" = some (46, 55)
#guard sizeOf "blocks" = some (80, 96)

-- The transitions out of the fragment.
#guard sizeOf "unbounded" = none
#guard sizeOf "shadow" = none
#guard sizeOf "leak" = none

/-! ### The three runs -/

-- Arithmetic under casts, a write of storage, and a read of storage.
#guard agrees "update" 0 [3, 4] [10, 0]
#guard agrees "update" 1 [3, 4] [10, 0]
#guard agrees "update" 0 [1, 2 ^ 256 - 1] [0, 0]
#guard agrees "update" 0 [2 ^ 200, 2 ^ 100] [2 ^ 255, 7]
#guard agrees "update" 0 [5, 0] [1, 0]

-- Conditionals and loops.
#guard agrees "larger" 0 [3, 5] []
#guard agrees "larger" 0 [7, 2] []
#guard agrees "sum" 0 [4] []
#guard agrees "sum" 0 [0] []
#guard agrees "sum" 0 [20] []

-- Reverts of `require` and of a division by zero, and the operands that `&&`, `||`, and a
-- conditional expression do not evaluate.
#guard agrees "guarded" 0 [7, 2] []
#guard agrees "guarded" 0 [7, 0] []
#guard agrees "lazy" 0 [7, 0] []
#guard agrees "lazy" 0 [1, 2] []
#guard agrees "lazy" 0 [9, 2] []
#guard agrees "choose" 0 [0, 0] []
#guard agrees "choose" 0 [1, 0] []
#guard agrees "choose" 0 [1, 1] []

-- Arrays: the slots of the Solidity layout, and the revert at the bound.
#guard agrees "put" 0 [0, 9] [1, 0, 0, 0, 0, 5]
#guard agrees "put" 0 [3, 9] [1, 2, 3, 4, 5, 6]
#guard agrees "put" 0 [4, 9] [1, 0, 0, 0, 0, 5]
#guard agrees "put" 0 [2 ^ 256 - 1, 9] [1, 0, 0, 0, 0, 5]
#guard agrees "fill" 0 [4] [0, 7, 7, 7, 7, 0]
#guard agrees "fill" 0 [5] [0, 7, 7, 7, 7, 0]
#guard agrees "fill" 0 [0] [0, 7, 7, 7, 7, 0]

-- The value of the call, and two returned words.
#guard agrees "pay" 9 [30] [0]
#guard agrees "pay" (2 ^ 256 - 1) [2] [0]
#guard agrees "pay" 0 [13] [4]

-- Declarations in blocks.
#guard agrees "blocks" 0 [0] []
#guard agrees "blocks" 0 [5] []

/-! ### The keys of the storage that the layout does not own

The layout of the contract owns the keys `0` to `5`. A run of `Ξ` from a storage with the words
`77` and `88` at the keys `6` and `7` ends with these words at the two keys, and with the gas,
the returned words, and the words at the keys `0` to `5` of the run from the storage of six
words. -/

-- A write of one slot.
#guard transitionRun "update" 1000000 0 [3, 4] [10, 0, 0, 0, 0, 0, 77, 88] =
  some (.returned 5252 [22] [25, 0, 0, 0, 0, 0, 77, 88])

-- A write of the last index of the array, at the key `4`, and of the slot at the key `5`.
#guard transitionRun "put" 1000000 0 [3, 9] [1, 2, 3, 4, 5, 6] =
  some (.returned 10271 [9] [1, 2, 3, 4, 9, 7])
#guard transitionRun "put" 1000000 0 [3, 9] [1, 2, 3, 4, 5, 6, 77, 88] =
  some (.returned 10271 [9] [1, 2, 3, 4, 9, 7, 77, 88])

-- A write of each index of the array in a loop.
#guard transitionRun "fill" 1000000 0 [4] [0, 7, 7, 7, 7, 0] =
  some (.returned 20458 [] [0, 0, 1, 4, 9, 0])
#guard transitionRun "fill" 1000000 0 [4] [0, 7, 7, 7, 7, 0, 77, 88] =
  some (.returned 20458 [] [0, 0, 1, 4, 9, 0, 77, 88])

/-! ### The gas of `Ξ` -/

-- A read and a write of one slot.
#guard transitionRun "update" 1000000 0 [3, 4] [10, 0] = some (.returned 5252 [22] [25, 0])
#guard transitionRun "update" 5252 0 [3, 4] [10, 0] = some (.returned 5252 [22] [25, 0])
#guard transitionRun "update" 5251 0 [3, 4] [10, 0] = some .outOfGas

-- The value of the call in a slot with the word `0`.
#guard transitionRun "pay" 1000000 9 [30] [0] = some (.returned 22221 [39, 2] [9])
#guard transitionRun "pay" 22220 9 [30] [0] = some .outOfGas

-- A loop of twenty rounds.
#guard transitionRun "sum" 1000000 0 [20] [] = some (.returned 1656 [210] [])
#guard transitionRun "sum" 1655 0 [20] [] = some .outOfGas

-- The revert of the test of the value of the call.
#guard transitionRun "update" 1000000 1 [3, 4] [10, 0] = some (.reverted 74)

/-! ### Calls with short data -/

-- The data of `update` has two argument words, and the data of `sum` has one.
#guard transitionRun "update" 1000000 0 [3] [10, 0] = some (.reverted 26)
#guard transitionRun "update" 1000000 0 [] [10, 0] = some (.reverted 26)
#guard transitionRun "sum" 1000000 0 [] [] = some (.reverted 26)

/-! ### A 20-variable Stele contract (`wideContract.compute`) with boundary-window spilling

`wideContract.compute` has `20` live variables (`6` parameters and `14` locals), exercising
spilled arithmetic, `require`, `if`/`else`, `while`, two storage slots (`total`, `last`), and a
deep return variable (`var 19`) alongside a shallow one (`var 6`). -/

/-- The compiled opcodes of `wideContract.compute`. -/
def wideComputeCode : Option (List Opcode) :=
  match Frontend.compileTransition wideContract "compute" with
  | .ok c => some c.code
  | .error _ => none

/-- The run of `Ξ`, the EquiVM Stele interpreter, and MiniStele agree on compiled `code` of
`wideContract.compute`. -/
def agreesWideCode (code : List Opcode) (cv : Nat) (args slots : List Nat) : Bool :=
  match evmRun code 1000000 cv args slots with
  | .returned _ words after =>
      interpretWide "compute" 4096 cv args slots == .returned words after
        && observeIn wideContract "compute" 64 cv args slots == .returned words after
  | .reverted _ =>
      interpretWide "compute" 4096 cv args slots == .reverted
        && observeIn wideContract "compute" 64 cv args slots == .reverted
  | .outOfGas => false
  | .other => false

-- Compile `wideContract.compute` once and check size, triple agreement (`Ξ`, EquiVM `interpret`,
-- MiniStele `observe`), exact gas / one-unit-less out-of-gas, unowned storage framing, reverts,
-- and short calldata.
#guard match wideComputeCode with
  | none => false
  | some code =>
      code.length == 1897 && (encode code).length == 2957
      && agreesWideCode code 0 [2, 3, 4, 5, 1, 3] [100, 0]
      && agreesWideCode code 0 [2, 3, 4, 5, 0, 2] [10, 99]
      && agreesWideCode code 0 [1, 2, 3, 4, 1, 0] [5, 7]
      && agreesWideCode code 0 [2, 3, 4, 0, 1, 3] [100, 0]
      && agreesWideCode code 1 [2, 3, 4, 5, 1, 3] [100, 0]
      && evmRun code 1000000 0 [2, 3, 4, 5, 1, 3] [100, 0] == .returned 33838 [176, 3] [250, 50]
      && evmRun code 33838 0 [2, 3, 4, 5, 1, 3] [100, 0] == .returned 33838 [176, 3] [250, 50]
      && evmRun code 33837 0 [2, 3, 4, 5, 1, 3] [100, 0] == .outOfGas
      && evmRun code 1000000 0 [2, 3, 4, 5, 0, 2] [10, 99] == .returned 15855 [78, 3] [62, 26]
      && evmRun code 15855 0 [2, 3, 4, 5, 0, 2] [10, 99] == .returned 15855 [78, 3] [62, 26]
      && evmRun code 15854 0 [2, 3, 4, 5, 0, 2] [10, 99] == .outOfGas
      && evmRun code 1000000 0 [1, 2, 3, 4, 1, 0] [5, 7] == .returned 11300 [14, 2] [5, 34]
      && evmRun code 1000000 0 [2, 3, 4, 5, 1, 3] [100, 0, 77, 88] ==
          .returned 33838 [176, 3] [250, 50, 77, 88]
      && evmRun code 1000000 0 [2, 3, 4, 0, 1, 3] [100, 0] == .reverted 240
      && evmRun code 1000000 1 [2, 3, 4, 5, 1, 3] [100, 0] == .reverted 192
      && evmRun code 1000000 0 [2, 3, 4, 5, 1] [100, 0] == .reverted 26

/-! ### Axioms -/

/--
info: 'Frontend.transition_Xi_returns' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Frontend.transition_Xi_returns

/--
info: 'Frontend.transition_Xi_reverts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Frontend.transition_Xi_reverts

/--
info: 'Frontend.transition_Xi_short' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Frontend.transition_Xi_short

end Sonatina.Checks.EvmBridge
