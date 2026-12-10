import Frontend.Compile
import Frontend.Checks.Functions

/-!
# Checks of the machine code of the transitions of a contract

The contract is `demo`.

- Each transition of the fragment has a machine code (`compileTransition`), with the numbers
  of its opcodes and of its bytes (`sizeOf`), and the layout of the storage of the contract.
- A transition out of the fragment has the reason of the translation.
- A function has no code when the layout does not have its storage, when the storage does not
  end below `2 ^ 256`, and when a returned variable is out of range (`compileWith`).
- Functions with more than 16 live variables (`deep`, and the 20-variable `wideContract.compute`)
  compile through boundary-window spilling.

These checks are compiled observations.
-/

set_option autoImplicit false

namespace Frontend.Checks

open Sonatina Sonatina.MiniStele

/-- The numbers of the opcodes and of the bytes of the machine code of a transition. -/
def sizeOf (name : String) : Option (Nat × Nat) :=
  match compileTransition demo name with
  | .ok c => some (c.code.length, (encode c.code).length)
  | .error _ => none

/-- The reason for which there is no machine code. -/
def reasonOf (r : Except CompileError Compiled) : Option CompileError :=
  match r with
  | .ok _ => none
  | .error e => some e

/-- The slots and the arrays of the layout of the machine code of a transition. -/
def layoutOfTransition (name : String) : Option (List Nat × List (Nat × Nat)) :=
  match compileTransition demo name with
  | .ok c => some (c.layout.slots, c.layout.arrays)
  | .error _ => none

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

-- The bytes of a transition are the bytes of its opcodes.
#guard (reasonOf (compileTransition demo "pay")).isNone
#guard match transitionBytes demo "pay" with
  | .ok bytes => bytes.length = 55
  | .error _ => false

-- The storage of the contract: `total` at the slot `0`, `cells` at the four slots from `1`,
-- and `count` at the slot `5`.
#guard layoutOfTransition "put" = some ([0, 5], [(1, 4)])

-- The transitions out of the fragment.
#guard reasonOf (compileTransition demo "unbounded") == some (.rejected .uncast)
#guard reasonOf (compileTransition demo "shadow") == some (.rejected (.declared "x"))
#guard reasonOf (compileTransition demo "leak") == some (.rejected (.unbound "t"))
#guard reasonOf (compileTransition demo "absent") == some (.rejected (.noTransition "absent"))

/-- A write of the slot `0`. -/
def store : SFun :=
  { params := 1, locals := 0, body := .sstore 0 (.var 0), rets := [] }

/-- Seventeen variables, with the last one returned. -/
def deep : SFun :=
  { params := 0, locals := 17, body := .skip, rets := [16] }

/-- Seventeen variables, with an out-of-range return index `17`. -/
def outOfRange : SFun :=
  { params := 0, locals := 17, body := .skip, rets := [17] }

-- A layout with the slot of the function, and a layout without it.
#guard (reasonOf (compileWith store [("total", .slot 0)])).isNone
#guard reasonOf (compileWith store [("total", .slot 1)]) == some .uncovered

-- A storage that ends at the key `2 ^ 256`.
#guard reasonOf (compileWith store [("total", .slot 0), ("cells", .array 1 (2 ^ 256 - 1))])
  == some .storageSize

-- Seventeen variables with a deep return (`x₁₆`) compiles via boundary-window spilling.
#guard (reasonOf (compileWith deep [])).isNone

-- An out-of-range returned variable has no machine code.
#guard reasonOf (compileWith outOfRange []) == some .noCode

-- The 20-variable `wideContract.compute` compiles with boundary-window spilling.
#guard match compileTransition wideContract "compute" with
  | .ok c => (c.code.length, (encode c.code).length) = (1897, 2957)
  | .error _ => false

end Frontend.Checks
