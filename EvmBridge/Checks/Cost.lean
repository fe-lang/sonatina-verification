import EvmBridge.Checks.Machine
import Sonatina.Checks.EvmCost

/-!
# The cost table of the loop realizations and of the arrangements of Lawrence Fig. 5.7

The gas that the code execution function `Ξ` of EVMLean uses on the bytes of the thirteen
programs of `Sonatina.Checks.EvmCost`: the seven loop realizations and the six arrangements of
Fig. 5.7.

For each program and each run of `Sonatina.Checks.EvmCost`:

- `Ξ` with the gas 100000 (`evmRun`) ends with the returned words of the run of the machine, or
  with a revert where the machine reverts, and it uses the gas of the table;
- the run of the machine from the first configuration of the same call (`entryRun`) has the
  same end, and the bound of its gas is this gas;
- `Ξ` with one unit of gas less has no gas left.

These checks are compiled observations.

References: Lawrence, "Optimizing compilation with the Value State Dependence Graph",
University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4, for the loop realizations
and Fig. 5.7. Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Appendix G (the fee schedule) and Appendix H (the instruction set).

## The cost table

A row has the number of the boxes of a diagram, the number of the opcodes and of the bytes of
its program, and the gas that `Ξ` uses at each run. The header of a gas column is the list of
the argument words of the run. The boxes, the opcodes, and the bytes are the fields `boxes`,
`opcodes`, and `bytes` of the row of the diagram in `Sonatina.Checks.EvmCost`.

### `while (pos x) { x := dec x }`, at the arguments `[x]`

| program     | form                                     | boxes | opcodes | bytes | `[3]` | `[0]` |
|-------------|------------------------------------------|-------|---------|-------|-------|-------|
| `rolled`    | one test for entry and repeat (Fig. 5.8) | 3     | 35      | 46    | 221   | 77    |
| `unpeeled`  | the first round outside the loop         | 6     | 48      | 63    | 209   | 76    |
| `unrolled2` | two rounds for a back edge (Fig. 5.9(b)) | 6     | 48      | 63    | 197   | 77    |
| `pipelined` | the body ahead of the test (Fig. 5.9(a)) | 3     | 41      | 52    | 282   | 105   |

- `rolled` has the fewest opcodes and the fewest bytes of the four programs.
- At `[3]`, `unrolled2` uses the least gas, `unpeeled` uses 12 more, and `rolled` uses 24 more.
  The three runs execute two, three, and four `JUMP` opcodes, and five `JUMPI` opcodes each
  (`jumpsRun` of `Sonatina.Checks.EvmCost`).
- At `[0]`, `rolled` and `unrolled2` use the same gas, and `unpeeled` uses 1 less.
- `unpeeled` and `unrolled2` have the same number of opcodes and of bytes; their diagrams
  differ in the route after one box.
- `pipelined` uses the most gas at each of the two runs.

### `while (pos x) { x := step x (inv k) }`, at the arguments `[x, k]`

The forms are those of Fig. 5.10(b), of Fig. 5.10(a), and of §5.4.1. The run at `[7, 1]` ends
with a revert.

| program          | place of `inv`  | boxes | opcodes | bytes | `[8, 1]` | `[0, 1]` | `[7, 1]` |
|------------------|-----------------|-------|---------|-------|----------|----------|----------|
| `invRolled`      | in the loop     | 4     | 49      | 64    | 388      | 88       | 322      |
| `invHoisted`     | before the test | 4     | 53      | 68    | 381      | 105      | 313      |
| `invPeelGuarded` | under the test  | 6     | 63      | 82    | 366      | 87       | 310      |

- `invRolled` has the fewest opcodes and bytes, and `invPeelGuarded` has the most.
- At `[8, 1]` and at `[7, 1]`, `invRolled` uses the most gas and `invPeelGuarded` uses the
  least.
- At `[0, 1]`, `invHoisted` uses the most gas, 17 more than `invRolled`, and `invPeelGuarded`
  uses 1 less than `invRolled`.

### Fig. 5.7, at the arguments `[P1, P2, 5]`

The program of a diagram `w` is `fig57Program w`. The header of a gas column is `[P1, P2]`.

| diagram           | boxes | opcodes | bytes | `[1, 1]` | `[1, 0]` | `[0, 1]` | `[0, 0]` |
|-------------------|-------|---------|-------|----------|----------|----------|----------|
| `fig57aShareX`    | 7     | 61      | 86    | 128      | 128      | 140      | 139      |
| `fig57aShareA`    | 7     | 60      | 85    | 114      | 114      | 139      | 137      |
| `fig57bSpec`      | 6     | 66      | 90    | 136      | 136      | 168      | 174      |
| `fig57cTwoMoves`  | 8     | 65      | 89    | 140      | 140      | 163      | 151      |
| `fig57cOneMove`   | 8     | 64      | 89    | 123      | 123      | 162      | 146      |
| `fig57ParaBypass` | 6     | 75      | 109   | 158      | 158      | 152      | 169      |

- Each program uses the same gas at `[1, 1]` and at `[1, 0]`.
- `fig57aShareA` has the fewest opcodes and bytes, and `fig57ParaBypass` has the most.
- `fig57aShareA` uses the least gas at each run. `fig57ParaBypass` uses the most gas at
  `[1, 1]` and `[1, 0]`, and `fig57bSpec` uses the most gas at `[0, 1]` and `[0, 0]`.
- `fig57ParaBypass` has one box less than `fig57aShareX` and `fig57aShareA`. Its program has 23
  bytes more than the first and 24 bytes more than the second, and it uses more gas than each
  of the two at each run: 30, 30, 12, and 30 more than the first, and 44, 44, 13, and 32 more
  than the second.
- `fig57ParaBypass` uses less gas than `fig57bSpec` at `[0, 1]` and `[0, 0]`, and less gas than
  `fig57cTwoMoves` and `fig57cOneMove` at `[0, 1]`.
- The program of `fig57ParaBypass` has one `JUMP` to an address from the stack, and each other
  program of the three tables has none (the field `dynamicJumps` of the rows).

### The code between the boxes

- The words of a route between two boxes move by one in-place stack shuffle (`shuffle`)
  synthesized from `DUP`, `SWAP`, and `POP` opcodes (with no code when the words are in place,
  and `POP`s when no word is kept).
- A jump to the block that comes next in the program is absent (`fallthrough`): no program of
  the three tables has a `JUMP` to the next opcode (the field `nextJumps` of the rows).

At each run of the three tables the gas that `Ξ` uses is the bound of the gas of the machine.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmBridge

open Sonatina.Checks.EvmCost (rolled unpeeled unrolled2 pipelined invRolled invHoisted
  invPeelGuarded fig57Program)
open Sonatina.Checks.M3 (fig57aShareX fig57aShareA fig57bSpec fig57cTwoMoves fig57cOneMove
  fig57ParaBypass)

/-! ### The realizations of `while (pos x) { x := dec x }` -/

/-! #### `rolled` -/

#guard evmRun rolled 100000 0 [3] [] = .returned 221 [0] []
#guard entryRun rolled 1000 0 [3] [] = .returned 221 [0] []
#guard evmRun rolled 220 0 [3] [] = .outOfGas

#guard evmRun rolled 100000 0 [0] [] = .returned 77 [0] []
#guard entryRun rolled 1000 0 [0] [] = .returned 77 [0] []
#guard evmRun rolled 76 0 [0] [] = .outOfGas

/-! #### `unpeeled` -/

#guard evmRun unpeeled 100000 0 [3] [] = .returned 209 [0] []
#guard entryRun unpeeled 1000 0 [3] [] = .returned 209 [0] []
#guard evmRun unpeeled 208 0 [3] [] = .outOfGas

#guard evmRun unpeeled 100000 0 [0] [] = .returned 76 [0] []
#guard entryRun unpeeled 1000 0 [0] [] = .returned 76 [0] []
#guard evmRun unpeeled 75 0 [0] [] = .outOfGas

/-! #### `unrolled2` -/

#guard evmRun unrolled2 100000 0 [3] [] = .returned 197 [0] []
#guard entryRun unrolled2 1000 0 [3] [] = .returned 197 [0] []
#guard evmRun unrolled2 196 0 [3] [] = .outOfGas

#guard evmRun unrolled2 100000 0 [0] [] = .returned 77 [0] []
#guard entryRun unrolled2 1000 0 [0] [] = .returned 77 [0] []
#guard evmRun unrolled2 76 0 [0] [] = .outOfGas

/-! #### `pipelined` -/

#guard evmRun pipelined 100000 0 [3] [] = .returned 282 [0] []
#guard entryRun pipelined 1000 0 [3] [] = .returned 282 [0] []
#guard evmRun pipelined 281 0 [3] [] = .outOfGas

#guard evmRun pipelined 100000 0 [0] [] = .returned 105 [0] []
#guard entryRun pipelined 1000 0 [0] [] = .returned 105 [0] []
#guard evmRun pipelined 104 0 [0] [] = .outOfGas

/-! ### The realizations of `while (pos x) { x := step x (inv k) }` -/

/-! #### `invRolled` -/

#guard evmRun invRolled 100000 0 [8, 1] [] = .returned 388 [0] []
#guard entryRun invRolled 1000 0 [8, 1] [] = .returned 388 [0] []
#guard evmRun invRolled 387 0 [8, 1] [] = .outOfGas

#guard evmRun invRolled 100000 0 [0, 1] [] = .returned 88 [0] []
#guard entryRun invRolled 1000 0 [0, 1] [] = .returned 88 [0] []
#guard evmRun invRolled 87 0 [0, 1] [] = .outOfGas

#guard evmRun invRolled 100000 0 [7, 1] [] = .reverted 322
#guard entryRun invRolled 1000 0 [7, 1] [] = .reverted 322
#guard evmRun invRolled 321 0 [7, 1] [] = .outOfGas

/-! #### `invHoisted` -/

#guard evmRun invHoisted 100000 0 [8, 1] [] = .returned 381 [0] []
#guard entryRun invHoisted 1000 0 [8, 1] [] = .returned 381 [0] []
#guard evmRun invHoisted 380 0 [8, 1] [] = .outOfGas

#guard evmRun invHoisted 100000 0 [0, 1] [] = .returned 105 [0] []
#guard entryRun invHoisted 1000 0 [0, 1] [] = .returned 105 [0] []
#guard evmRun invHoisted 104 0 [0, 1] [] = .outOfGas

#guard evmRun invHoisted 100000 0 [7, 1] [] = .reverted 313
#guard entryRun invHoisted 1000 0 [7, 1] [] = .reverted 313
#guard evmRun invHoisted 312 0 [7, 1] [] = .outOfGas

/-! #### `invPeelGuarded` -/

#guard evmRun invPeelGuarded 100000 0 [8, 1] [] = .returned 366 [0] []
#guard entryRun invPeelGuarded 1000 0 [8, 1] [] = .returned 366 [0] []
#guard evmRun invPeelGuarded 365 0 [8, 1] [] = .outOfGas

#guard evmRun invPeelGuarded 100000 0 [0, 1] [] = .returned 87 [0] []
#guard entryRun invPeelGuarded 1000 0 [0, 1] [] = .returned 87 [0] []
#guard evmRun invPeelGuarded 86 0 [0, 1] [] = .outOfGas

#guard evmRun invPeelGuarded 100000 0 [7, 1] [] = .reverted 310
#guard entryRun invPeelGuarded 1000 0 [7, 1] [] = .reverted 310
#guard evmRun invPeelGuarded 309 0 [7, 1] [] = .outOfGas

/-! ### The arrangements of Fig. 5.7 -/

/-! #### `fig57aShareX` -/

#guard evmRun (fig57Program fig57aShareX) 100000 0 [1, 1, 5] [] = .returned 128 [6, 15] []
#guard entryRun (fig57Program fig57aShareX) 1000 0 [1, 1, 5] [] = .returned 128 [6, 15] []
#guard evmRun (fig57Program fig57aShareX) 127 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareX) 100000 0 [1, 0, 5] [] = .returned 128 [6, 15] []
#guard entryRun (fig57Program fig57aShareX) 1000 0 [1, 0, 5] [] = .returned 128 [6, 15] []
#guard evmRun (fig57Program fig57aShareX) 127 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareX) 100000 0 [0, 1, 5] [] = .returned 140 [7, 15] []
#guard entryRun (fig57Program fig57aShareX) 1000 0 [0, 1, 5] [] = .returned 140 [7, 15] []
#guard evmRun (fig57Program fig57aShareX) 139 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareX) 100000 0 [0, 0, 5] [] = .returned 139 [6, 25] []
#guard entryRun (fig57Program fig57aShareX) 1000 0 [0, 0, 5] [] = .returned 139 [6, 25] []
#guard evmRun (fig57Program fig57aShareX) 138 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57aShareA` -/

#guard evmRun (fig57Program fig57aShareA) 100000 0 [1, 1, 5] [] = .returned 114 [6, 15] []
#guard entryRun (fig57Program fig57aShareA) 1000 0 [1, 1, 5] [] = .returned 114 [6, 15] []
#guard evmRun (fig57Program fig57aShareA) 113 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareA) 100000 0 [1, 0, 5] [] = .returned 114 [6, 15] []
#guard entryRun (fig57Program fig57aShareA) 1000 0 [1, 0, 5] [] = .returned 114 [6, 15] []
#guard evmRun (fig57Program fig57aShareA) 113 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareA) 100000 0 [0, 1, 5] [] = .returned 139 [7, 15] []
#guard entryRun (fig57Program fig57aShareA) 1000 0 [0, 1, 5] [] = .returned 139 [7, 15] []
#guard evmRun (fig57Program fig57aShareA) 138 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareA) 100000 0 [0, 0, 5] [] = .returned 137 [6, 25] []
#guard entryRun (fig57Program fig57aShareA) 1000 0 [0, 0, 5] [] = .returned 137 [6, 25] []
#guard evmRun (fig57Program fig57aShareA) 136 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57bSpec` -/

#guard evmRun (fig57Program fig57bSpec) 100000 0 [1, 1, 5] [] = .returned 136 [6, 15] []
#guard entryRun (fig57Program fig57bSpec) 1000 0 [1, 1, 5] [] = .returned 136 [6, 15] []
#guard evmRun (fig57Program fig57bSpec) 135 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57bSpec) 100000 0 [1, 0, 5] [] = .returned 136 [6, 15] []
#guard entryRun (fig57Program fig57bSpec) 1000 0 [1, 0, 5] [] = .returned 136 [6, 15] []
#guard evmRun (fig57Program fig57bSpec) 135 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57bSpec) 100000 0 [0, 1, 5] [] = .returned 168 [7, 15] []
#guard entryRun (fig57Program fig57bSpec) 1000 0 [0, 1, 5] [] = .returned 168 [7, 15] []
#guard evmRun (fig57Program fig57bSpec) 167 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57bSpec) 100000 0 [0, 0, 5] [] = .returned 174 [6, 25] []
#guard entryRun (fig57Program fig57bSpec) 1000 0 [0, 0, 5] [] = .returned 174 [6, 25] []
#guard evmRun (fig57Program fig57bSpec) 173 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57cTwoMoves` -/

#guard evmRun (fig57Program fig57cTwoMoves) 100000 0 [1, 1, 5] [] = .returned 140 [6, 15] []
#guard entryRun (fig57Program fig57cTwoMoves) 1000 0 [1, 1, 5] [] = .returned 140 [6, 15] []
#guard evmRun (fig57Program fig57cTwoMoves) 139 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cTwoMoves) 100000 0 [1, 0, 5] [] = .returned 140 [6, 15] []
#guard entryRun (fig57Program fig57cTwoMoves) 1000 0 [1, 0, 5] [] = .returned 140 [6, 15] []
#guard evmRun (fig57Program fig57cTwoMoves) 139 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cTwoMoves) 100000 0 [0, 1, 5] [] = .returned 163 [7, 15] []
#guard entryRun (fig57Program fig57cTwoMoves) 1000 0 [0, 1, 5] [] = .returned 163 [7, 15] []
#guard evmRun (fig57Program fig57cTwoMoves) 162 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cTwoMoves) 100000 0 [0, 0, 5] [] = .returned 151 [6, 25] []
#guard entryRun (fig57Program fig57cTwoMoves) 1000 0 [0, 0, 5] [] = .returned 151 [6, 25] []
#guard evmRun (fig57Program fig57cTwoMoves) 150 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57cOneMove` -/

#guard evmRun (fig57Program fig57cOneMove) 100000 0 [1, 1, 5] [] = .returned 123 [6, 15] []
#guard entryRun (fig57Program fig57cOneMove) 1000 0 [1, 1, 5] [] = .returned 123 [6, 15] []
#guard evmRun (fig57Program fig57cOneMove) 122 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cOneMove) 100000 0 [1, 0, 5] [] = .returned 123 [6, 15] []
#guard entryRun (fig57Program fig57cOneMove) 1000 0 [1, 0, 5] [] = .returned 123 [6, 15] []
#guard evmRun (fig57Program fig57cOneMove) 122 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cOneMove) 100000 0 [0, 1, 5] [] = .returned 162 [7, 15] []
#guard entryRun (fig57Program fig57cOneMove) 1000 0 [0, 1, 5] [] = .returned 162 [7, 15] []
#guard evmRun (fig57Program fig57cOneMove) 161 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cOneMove) 100000 0 [0, 0, 5] [] = .returned 146 [6, 25] []
#guard entryRun (fig57Program fig57cOneMove) 1000 0 [0, 0, 5] [] = .returned 146 [6, 25] []
#guard evmRun (fig57Program fig57cOneMove) 145 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57ParaBypass` -/

#guard evmRun (fig57Program fig57ParaBypass) 100000 0 [1, 1, 5] [] = .returned 158 [6, 15] []
#guard entryRun (fig57Program fig57ParaBypass) 1000 0 [1, 1, 5] [] = .returned 158 [6, 15] []
#guard evmRun (fig57Program fig57ParaBypass) 157 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57ParaBypass) 100000 0 [1, 0, 5] [] = .returned 158 [6, 15] []
#guard entryRun (fig57Program fig57ParaBypass) 1000 0 [1, 0, 5] [] = .returned 158 [6, 15] []
#guard evmRun (fig57Program fig57ParaBypass) 157 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57ParaBypass) 100000 0 [0, 1, 5] [] = .returned 152 [7, 15] []
#guard entryRun (fig57Program fig57ParaBypass) 1000 0 [0, 1, 5] [] = .returned 152 [7, 15] []
#guard evmRun (fig57Program fig57ParaBypass) 151 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57ParaBypass) 100000 0 [0, 0, 5] [] = .returned 169 [6, 25] []
#guard entryRun (fig57Program fig57ParaBypass) 1000 0 [0, 0, 5] [] = .returned 169 [6, 25] []
#guard evmRun (fig57Program fig57ParaBypass) 168 0 [0, 0, 5] [] = .outOfGas

end Sonatina.Checks.EvmBridge
