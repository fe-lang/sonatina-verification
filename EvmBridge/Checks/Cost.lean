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
| `rolled`    | one test for entry and repeat (Fig. 5.8) | 3     | 41      | 52    | 253   | 85    |
| `unpeeled`  | the first round outside the loop         | 6     | 57      | 72    | 241   | 84    |
| `unrolled2` | two rounds for a back edge (Fig. 5.9(b)) | 6     | 57      | 72    | 229   | 85    |
| `pipelined` | the body ahead of the test (Fig. 5.9(a)) | 3     | 64      | 75    | 467   | 155   |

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
| `invRolled`      | in the loop     | 4     | 78      | 93    | 624      | 112      | 534      |
| `invHoisted`     | before the test | 4     | 87      | 102   | 606      | 150      | 503      |
| `invPeelGuarded` | under the test  | 6     | 106     | 125   | 586      | 111      | 495      |

- `invRolled` has the fewest opcodes and bytes, and `invPeelGuarded` has the most.
- At `[8, 1]` and at `[7, 1]`, `invRolled` uses the most gas and `invPeelGuarded` uses the
  least.
- At `[0, 1]`, `invHoisted` uses the most gas, 38 more than `invRolled`, and `invPeelGuarded`
  uses 1 less than `invRolled`.

### Fig. 5.7, at the arguments `[P1, P2, 5]`

The program of a diagram `w` is `fig57Program w`. The header of a gas column is `[P1, P2]`.

| diagram           | boxes | opcodes | bytes | `[1, 1]` | `[1, 0]` | `[0, 1]` | `[0, 0]` |
|-------------------|-------|---------|-------|----------|----------|----------|----------|
| `fig57aShareX`    | 7     | 96      | 121   | 165      | 165      | 174      | 173      |
| `fig57aShareA`    | 7     | 90      | 115   | 138      | 138      | 173      | 158      |
| `fig57bSpec`      | 6     | 119     | 143   | 233      | 233      | 259      | 275      |
| `fig57cTwoMoves`  | 8     | 122     | 146   | 229      | 229      | 244      | 237      |
| `fig57cOneMove`   | 8     | 112     | 137   | 202      | 202      | 243      | 206      |
| `fig57ParaBypass` | 6     | 110     | 144   | 195      | 195      | 186      | 203      |

- Each program uses the same gas at `[1, 1]` and at `[1, 0]`.
- `fig57aShareA` has the fewest opcodes and bytes, and `fig57cTwoMoves` has the most.
- `fig57aShareA` uses the least gas at each run, and `fig57bSpec` uses the most gas at each
  run.
- `fig57ParaBypass` has one box less than `fig57aShareX` and `fig57aShareA`. Its program has 23
  bytes more than the first and 29 bytes more than the second, and it uses more gas than each
  of the two at each run: 30, 30, 12, and 30 more than the first, and 57, 57, 13, and 45 more
  than the second.
- `fig57ParaBypass` uses less gas at each run than `fig57bSpec`, `fig57cTwoMoves`, and
  `fig57cOneMove`. It has fewer opcodes than each of the three; it has 1 byte more than
  `fig57bSpec`, 7 bytes more than `fig57cOneMove`, and 2 bytes less than `fig57cTwoMoves`.
- The program of `fig57ParaBypass` has one `JUMP` to an address from the stack, and each other
  program of the three tables has none (the field `dynamicJumps` of the rows).

### The code between the boxes

- The words of a route between two boxes move by one shuffle of the stack (`shuffle`): a `DUP`
  for each word of the destination, and then one `SWAP` and one `POP` for each word below
  them; a route whose words are in place has no code.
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

#guard evmRun rolled 100000 0 [3] [] = .returned 253 [0] []
#guard entryRun rolled 1000 0 [3] [] = .returned 253 [0] []
#guard evmRun rolled 252 0 [3] [] = .outOfGas

#guard evmRun rolled 100000 0 [0] [] = .returned 85 [0] []
#guard entryRun rolled 1000 0 [0] [] = .returned 85 [0] []
#guard evmRun rolled 84 0 [0] [] = .outOfGas

/-! #### `unpeeled` -/

#guard evmRun unpeeled 100000 0 [3] [] = .returned 241 [0] []
#guard entryRun unpeeled 1000 0 [3] [] = .returned 241 [0] []
#guard evmRun unpeeled 240 0 [3] [] = .outOfGas

#guard evmRun unpeeled 100000 0 [0] [] = .returned 84 [0] []
#guard entryRun unpeeled 1000 0 [0] [] = .returned 84 [0] []
#guard evmRun unpeeled 83 0 [0] [] = .outOfGas

/-! #### `unrolled2` -/

#guard evmRun unrolled2 100000 0 [3] [] = .returned 229 [0] []
#guard entryRun unrolled2 1000 0 [3] [] = .returned 229 [0] []
#guard evmRun unrolled2 228 0 [3] [] = .outOfGas

#guard evmRun unrolled2 100000 0 [0] [] = .returned 85 [0] []
#guard entryRun unrolled2 1000 0 [0] [] = .returned 85 [0] []
#guard evmRun unrolled2 84 0 [0] [] = .outOfGas

/-! #### `pipelined` -/

#guard evmRun pipelined 100000 0 [3] [] = .returned 467 [0] []
#guard entryRun pipelined 1000 0 [3] [] = .returned 467 [0] []
#guard evmRun pipelined 466 0 [3] [] = .outOfGas

#guard evmRun pipelined 100000 0 [0] [] = .returned 155 [0] []
#guard entryRun pipelined 1000 0 [0] [] = .returned 155 [0] []
#guard evmRun pipelined 154 0 [0] [] = .outOfGas

/-! ### The realizations of `while (pos x) { x := step x (inv k) }` -/

/-! #### `invRolled` -/

#guard evmRun invRolled 100000 0 [8, 1] [] = .returned 624 [0] []
#guard entryRun invRolled 1000 0 [8, 1] [] = .returned 624 [0] []
#guard evmRun invRolled 623 0 [8, 1] [] = .outOfGas

#guard evmRun invRolled 100000 0 [0, 1] [] = .returned 112 [0] []
#guard entryRun invRolled 1000 0 [0, 1] [] = .returned 112 [0] []
#guard evmRun invRolled 111 0 [0, 1] [] = .outOfGas

#guard evmRun invRolled 100000 0 [7, 1] [] = .reverted 534
#guard entryRun invRolled 1000 0 [7, 1] [] = .reverted 534
#guard evmRun invRolled 533 0 [7, 1] [] = .outOfGas

/-! #### `invHoisted` -/

#guard evmRun invHoisted 100000 0 [8, 1] [] = .returned 606 [0] []
#guard entryRun invHoisted 1000 0 [8, 1] [] = .returned 606 [0] []
#guard evmRun invHoisted 605 0 [8, 1] [] = .outOfGas

#guard evmRun invHoisted 100000 0 [0, 1] [] = .returned 150 [0] []
#guard entryRun invHoisted 1000 0 [0, 1] [] = .returned 150 [0] []
#guard evmRun invHoisted 149 0 [0, 1] [] = .outOfGas

#guard evmRun invHoisted 100000 0 [7, 1] [] = .reverted 503
#guard entryRun invHoisted 1000 0 [7, 1] [] = .reverted 503
#guard evmRun invHoisted 502 0 [7, 1] [] = .outOfGas

/-! #### `invPeelGuarded` -/

#guard evmRun invPeelGuarded 100000 0 [8, 1] [] = .returned 586 [0] []
#guard entryRun invPeelGuarded 1000 0 [8, 1] [] = .returned 586 [0] []
#guard evmRun invPeelGuarded 585 0 [8, 1] [] = .outOfGas

#guard evmRun invPeelGuarded 100000 0 [0, 1] [] = .returned 111 [0] []
#guard entryRun invPeelGuarded 1000 0 [0, 1] [] = .returned 111 [0] []
#guard evmRun invPeelGuarded 110 0 [0, 1] [] = .outOfGas

#guard evmRun invPeelGuarded 100000 0 [7, 1] [] = .reverted 495
#guard entryRun invPeelGuarded 1000 0 [7, 1] [] = .reverted 495
#guard evmRun invPeelGuarded 494 0 [7, 1] [] = .outOfGas

/-! ### The arrangements of Fig. 5.7 -/

/-! #### `fig57aShareX` -/

#guard evmRun (fig57Program fig57aShareX) 100000 0 [1, 1, 5] [] = .returned 165 [6, 15] []
#guard entryRun (fig57Program fig57aShareX) 1000 0 [1, 1, 5] [] = .returned 165 [6, 15] []
#guard evmRun (fig57Program fig57aShareX) 164 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareX) 100000 0 [1, 0, 5] [] = .returned 165 [6, 15] []
#guard entryRun (fig57Program fig57aShareX) 1000 0 [1, 0, 5] [] = .returned 165 [6, 15] []
#guard evmRun (fig57Program fig57aShareX) 164 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareX) 100000 0 [0, 1, 5] [] = .returned 174 [7, 15] []
#guard entryRun (fig57Program fig57aShareX) 1000 0 [0, 1, 5] [] = .returned 174 [7, 15] []
#guard evmRun (fig57Program fig57aShareX) 173 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareX) 100000 0 [0, 0, 5] [] = .returned 173 [6, 25] []
#guard entryRun (fig57Program fig57aShareX) 1000 0 [0, 0, 5] [] = .returned 173 [6, 25] []
#guard evmRun (fig57Program fig57aShareX) 172 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57aShareA` -/

#guard evmRun (fig57Program fig57aShareA) 100000 0 [1, 1, 5] [] = .returned 138 [6, 15] []
#guard entryRun (fig57Program fig57aShareA) 1000 0 [1, 1, 5] [] = .returned 138 [6, 15] []
#guard evmRun (fig57Program fig57aShareA) 137 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareA) 100000 0 [1, 0, 5] [] = .returned 138 [6, 15] []
#guard entryRun (fig57Program fig57aShareA) 1000 0 [1, 0, 5] [] = .returned 138 [6, 15] []
#guard evmRun (fig57Program fig57aShareA) 137 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareA) 100000 0 [0, 1, 5] [] = .returned 173 [7, 15] []
#guard entryRun (fig57Program fig57aShareA) 1000 0 [0, 1, 5] [] = .returned 173 [7, 15] []
#guard evmRun (fig57Program fig57aShareA) 172 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57aShareA) 100000 0 [0, 0, 5] [] = .returned 158 [6, 25] []
#guard entryRun (fig57Program fig57aShareA) 1000 0 [0, 0, 5] [] = .returned 158 [6, 25] []
#guard evmRun (fig57Program fig57aShareA) 157 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57bSpec` -/

#guard evmRun (fig57Program fig57bSpec) 100000 0 [1, 1, 5] [] = .returned 233 [6, 15] []
#guard entryRun (fig57Program fig57bSpec) 1000 0 [1, 1, 5] [] = .returned 233 [6, 15] []
#guard evmRun (fig57Program fig57bSpec) 232 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57bSpec) 100000 0 [1, 0, 5] [] = .returned 233 [6, 15] []
#guard entryRun (fig57Program fig57bSpec) 1000 0 [1, 0, 5] [] = .returned 233 [6, 15] []
#guard evmRun (fig57Program fig57bSpec) 232 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57bSpec) 100000 0 [0, 1, 5] [] = .returned 259 [7, 15] []
#guard entryRun (fig57Program fig57bSpec) 1000 0 [0, 1, 5] [] = .returned 259 [7, 15] []
#guard evmRun (fig57Program fig57bSpec) 258 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57bSpec) 100000 0 [0, 0, 5] [] = .returned 275 [6, 25] []
#guard entryRun (fig57Program fig57bSpec) 1000 0 [0, 0, 5] [] = .returned 275 [6, 25] []
#guard evmRun (fig57Program fig57bSpec) 274 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57cTwoMoves` -/

#guard evmRun (fig57Program fig57cTwoMoves) 100000 0 [1, 1, 5] [] = .returned 229 [6, 15] []
#guard entryRun (fig57Program fig57cTwoMoves) 1000 0 [1, 1, 5] [] = .returned 229 [6, 15] []
#guard evmRun (fig57Program fig57cTwoMoves) 228 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cTwoMoves) 100000 0 [1, 0, 5] [] = .returned 229 [6, 15] []
#guard entryRun (fig57Program fig57cTwoMoves) 1000 0 [1, 0, 5] [] = .returned 229 [6, 15] []
#guard evmRun (fig57Program fig57cTwoMoves) 228 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cTwoMoves) 100000 0 [0, 1, 5] [] = .returned 244 [7, 15] []
#guard entryRun (fig57Program fig57cTwoMoves) 1000 0 [0, 1, 5] [] = .returned 244 [7, 15] []
#guard evmRun (fig57Program fig57cTwoMoves) 243 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cTwoMoves) 100000 0 [0, 0, 5] [] = .returned 237 [6, 25] []
#guard entryRun (fig57Program fig57cTwoMoves) 1000 0 [0, 0, 5] [] = .returned 237 [6, 25] []
#guard evmRun (fig57Program fig57cTwoMoves) 236 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57cOneMove` -/

#guard evmRun (fig57Program fig57cOneMove) 100000 0 [1, 1, 5] [] = .returned 202 [6, 15] []
#guard entryRun (fig57Program fig57cOneMove) 1000 0 [1, 1, 5] [] = .returned 202 [6, 15] []
#guard evmRun (fig57Program fig57cOneMove) 201 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cOneMove) 100000 0 [1, 0, 5] [] = .returned 202 [6, 15] []
#guard entryRun (fig57Program fig57cOneMove) 1000 0 [1, 0, 5] [] = .returned 202 [6, 15] []
#guard evmRun (fig57Program fig57cOneMove) 201 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cOneMove) 100000 0 [0, 1, 5] [] = .returned 243 [7, 15] []
#guard entryRun (fig57Program fig57cOneMove) 1000 0 [0, 1, 5] [] = .returned 243 [7, 15] []
#guard evmRun (fig57Program fig57cOneMove) 242 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57cOneMove) 100000 0 [0, 0, 5] [] = .returned 206 [6, 25] []
#guard entryRun (fig57Program fig57cOneMove) 1000 0 [0, 0, 5] [] = .returned 206 [6, 25] []
#guard evmRun (fig57Program fig57cOneMove) 205 0 [0, 0, 5] [] = .outOfGas

/-! #### `fig57ParaBypass` -/

#guard evmRun (fig57Program fig57ParaBypass) 100000 0 [1, 1, 5] [] = .returned 195 [6, 15] []
#guard entryRun (fig57Program fig57ParaBypass) 1000 0 [1, 1, 5] [] = .returned 195 [6, 15] []
#guard evmRun (fig57Program fig57ParaBypass) 194 0 [1, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57ParaBypass) 100000 0 [1, 0, 5] [] = .returned 195 [6, 15] []
#guard entryRun (fig57Program fig57ParaBypass) 1000 0 [1, 0, 5] [] = .returned 195 [6, 15] []
#guard evmRun (fig57Program fig57ParaBypass) 194 0 [1, 0, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57ParaBypass) 100000 0 [0, 1, 5] [] = .returned 186 [7, 15] []
#guard entryRun (fig57Program fig57ParaBypass) 1000 0 [0, 1, 5] [] = .returned 186 [7, 15] []
#guard evmRun (fig57Program fig57ParaBypass) 185 0 [0, 1, 5] [] = .outOfGas

#guard evmRun (fig57Program fig57ParaBypass) 100000 0 [0, 0, 5] [] = .returned 203 [6, 25] []
#guard entryRun (fig57Program fig57ParaBypass) 1000 0 [0, 0, 5] [] = .returned 203 [6, 25] []
#guard evmRun (fig57Program fig57ParaBypass) 202 0 [0, 0, 5] [] = .outOfGas

end Sonatina.Checks.EvmBridge
