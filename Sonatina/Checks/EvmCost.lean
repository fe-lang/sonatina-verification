import Sonatina.EvmFunction
import Sonatina.Checks.EvmMachine
import Sonatina.Checks.LoopForms
import Sonatina.Checks.M3

/-!
# The EVM programs of the loop realizations and of the arrangements of Lawrence Fig. 5.7

The programs of `compileDiagram` for thirteen diagrams:

- the seven loop realizations of `Sonatina.Checks.LoopForms`, on the signature with the
  operations `dec`, `pos`, `inv`, and `step`;
- the six arrangements of Fig. 5.7 of `Sonatina.Checks.M3`, on the signature with the
  operations `opA`, …, `opF`, and `mov`.

A program has one argument word for each input value of its diagram, and it returns the output
words of the diagram.

1. `loopOpCode` and `fig57OpCode`: the EVM code of each operation of the two signatures. A
   number is one word, and a flag of the second signature is the word `1` or `0`. The code is
   the operation of the semantics of the checks (`LoopForms.opSem`, `M3.opSem`) at each number
   whose results are below `2 ^ 256`; `ADD` and `MUL` give a sum and a product modulo
   `2 ^ 256`.
2. `Row` and `row`: the row of a diagram in the cost table. It has the number of the boxes of
   the diagram, the number of the opcodes and of the bytes of its program, the number of the
   `JUMP` opcodes to an address from the stack, the number of the `JUMP` opcodes to the next
   opcode, and the runs of the machine (`Machine.run`) on the program, from the first
   configuration of a call with the argument words, with the bound of the gas of each run. The
   field `agree` compares each run with the run of the diagram (`WiringDiagram.exec`) at the
   same arguments: the machine returns the output words of the diagram, and it reverts where
   the run of the diagram has no result.
3. The program of the diagram of one box of each operation (`opDiagram`), against the run of
   this diagram.
4. The code between the boxes: the shuffle of the stack of a route (`shuffle`) at two lists of
   indices, and `nextJumps` at two programs of at most three opcodes. A program has the listing
   of its diagram with `fallthrough`, and the field `nextJumps` of each row is `0`: no program
   has a `JUMP` to the next opcode.
5. The rows of the seven realizations at the arguments `[3]` and `[0]` of the first region and
   `[8, 1]`, `[0, 1]`, and `[7, 1]` of the second one, and the numbers of the `JUMP` and of the
   `JUMPI` opcodes that the runs of the three unfoldings of the first region execute at `[3]`
   (`jumpsRun`).
6. The rows of the six arrangements at the four cases of the two flags with `x = 5`.
7. The shared code of `fig57ParaBypass`: the opcodes of its box with two bypass cases, which
   end with a `JUMP` to an address from the stack, and the opcodes of the two routes to it,
   each with the push of the address of the code after the box (`pushLabel`).
8. Axiom audit of the definitions of this module.

The kernel compares the two sides of each equality.

References: Lawrence, "Optimizing compilation with the Value State Dependence Graph",
University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4, for the loop realizations
and Fig. 5.7. Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Appendix G (the fee schedule) and Appendix H (the instruction set).
The box with two bypass cases is the `Para_×` form of Kondyrev, Spivak, "The compact double
category Int(Poly_★) models control flow and data transformations", 2026.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmCost

open Sonatina.Region
open Sonatina.EvmLower (plainPoints)
open Sonatina.Checks.EvmMachine (call)
open Sonatina.Checks.LoopForms (while1 whileInv)
open Sonatina.Checks.M3 (fig57aShareX fig57aShareA fig57bSpec fig57cTwoMoves fig57cOneMove
  fig57ParaBypass)

/-! ### The code of the operations -/

/-- The code of the operations of `LoopForms.sig`, with the first operand on top of the stack:

- `dec`: `n - (0 < n)`, the predecessor with `0` at `0`;
- `pos`: the flag `0 < n`;
- `inv`: `n + 1` modulo `2 ^ 256`;
- `step`: for the operands `n` and `c`, a revert when `n < c`, and `n - c` after the local
  label `0`.

On words this is `LoopForms.opSem`, with the exception of `inv` at `2 ^ 256 - 1`, where the
result `2 ^ 256` is not a word. -/
def loopOpCode : OpCode LoopForms.sig where
  code o rest key :=
    match o with
    | .dec => plainPoints [.dup ⟨0, by decide⟩, .push0, .lt, .swap ⟨0, by decide⟩, .sub]
    | .pos => plainPoints [.push0, .lt]
    | .inv => plainPoints [pushWord 1, .add]
    | .step =>
        plainPoints [.dup ⟨1, by decide⟩, .dup ⟨1, by decide⟩, .lt, .iszero] ++
          [.jump .iftrue (key 0, .word :: .word :: rest), .plain .push0, .plain .push0,
            .plain .revert, .label (key 0, .word :: .word :: rest), .plain .sub]
  extra o :=
    match o with
    | .dec => 2
    | .pos => 1
    | .inv => 1
    | .step => 2

/-- The code of the operations of `M3.sig`: the `PUSH` of each constant of `M3.evalOpNat` with
`ADD` or `MUL`, and no code for `mov`. On a word whose result is below `2 ^ 256` this is
`M3.evalOpNat`; `ADD` and `MUL` give the result modulo `2 ^ 256`. -/
def fig57OpCode : OpCode M3.sig where
  code o _ _ :=
    match o with
    | .opA => plainPoints [pushWord 1, .add]
    | .opB => plainPoints [pushWord 2, .add]
    | .opX => plainPoints [pushWord 10, .add]
    | .opY => plainPoints [pushWord 20, .add]
    | .opZ => plainPoints [pushWord 30, .add]
    | .opShared => plainPoints [pushWord 3, .mul, pushWord 7, .add]
    | .opH => plainPoints [pushWord 100, .add]
    | .opG => plainPoints [pushWord 2, .mul]
    | .opG' => plainPoints [pushWord 5, .mul]
    | .opF => plainPoints [pushWord 1000, .add]
    | .mov => []
  extra o :=
    match o with
    | .opA => 1
    | .opB => 1
    | .opX => 1
    | .opY => 1
    | .opZ => 1
    | .opShared => 1
    | .opH => 1
    | .opG => 1
    | .opG' => 1
    | .opF => 1
    | .mov => 0

/-! ### The program of a diagram and its runs -/

/-- The run of the machine on a program with at most 1000 steps, from the first configuration
of a call with the argument words `args`: the first opcode, no word on the stack, and no word
in the memory. The result is the bound of the gas of the run, with the returned words or with
`none` for a revert. -/
def machineRun (code : List Opcode) (args : List Nat) : Option (Nat × Option (List Nat)) :=
  (Machine.run (call 0 args) code 1000 ⟨0, [], [], fun _ => 0⟩).map fun p =>
    (p.1, p.2.map fun r => r.1)

/-- The number of the steps at the opcode `o` in a run of the machine with at most `n` steps,
and `none` for a run with no end. -/
def stepsAt (o : Opcode) (cd : CallData) (code : List Opcode) : Nat → Machine → Option Nat
  | 0, _ => none
  | n + 1, m =>
      match m.step cd code with
      | some (.next m') =>
          (stepsAt o cd code n m').map fun k => (if nth? code m.pc = some o then 1 else 0) + k
      | some (.returned _ _) => some (if nth? code m.pc = some o then 1 else 0)
      | some .reverted => some (if nth? code m.pc = some o then 1 else 0)
      | none => none

/-- The number of the `JUMP` opcodes and the number of the `JUMPI` opcodes that the run of
`machineRun` executes. -/
def jumpsRun (code : List Opcode) (args : List Nat) : Option (Nat × Nat) :=
  (stepsAt .jump (call 0 args) code 1000 ⟨0, [], [], fun _ => 0⟩).bind fun jumps =>
    (stepsAt .jumpi (call 0 args) code 1000 ⟨0, [], [], fun _ => 0⟩).map fun jumpis =>
      (jumps, jumpis)

/-- The number of the `JUMP` opcodes of a program after an opcode with no value: the jumps
with no `PUSH` of their address before them, which go to an address from the stack. -/
def dynamicJumps : List Opcode → Nat
  | [] => 0
  | o :: code =>
      match code with
      | [] => 0
      | o' :: _ => (if o.width = 0 ∧ o' = .jump then 1 else 0) + dynamicJumps code

/-- The number of the `JUMP` opcodes after the `PUSH2` of the position of the next opcode, in
code whose first opcode is at the position `pos`. -/
def nextJumpsFrom : Nat → List Opcode → Nat
  | _, [] => 0
  | pos, o :: code =>
      match code with
      | [] => 0
      | o' :: _ =>
          (if o = pushAddress (pos + o.size + 1) ∧ o' = .jump then 1 else 0) +
            nextJumpsFrom (pos + o.size) code

/-- The number of the `JUMP` opcodes of a program to the next opcode. -/
def nextJumps (code : List Opcode) : Nat := nextJumpsFrom 0 code

section Diagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- The program of a diagram: `compileDiagram` with one argument word for each input value of
the diagram, no local variable, and each output word of the diagram as a returned word. -/
def compiled (ops : OpCode S) (w : WiringDiagram S) : Option (List Opcode) :=
  compileDiagram ops (w.outerIn.portCount 0) 0 (List.range (w.outerOut.portCount 0)) w

variable [DecidableEq Eff] {Val : Ty → Type} {Part : Eff → Type}

/-- The output words of the run of a diagram with at most 200 boxes, from the values `args` and
the state `s`: the word `enc v` of each output value `v`, and `none` for a run with no
result. -/
def diagramRun (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (enc : Tagged Val → Nat) (s : State Part) (w : WiringDiagram S) (args : List (Tagged Val)) :
    Option (List Nat) :=
  (w.exec sem asBool 200 0 args s).map fun r => r.2.1.map enc

/-! ### The rows of the cost table -/

/-- A row of the cost table: a diagram, its program, and the runs of the program. -/
structure Row where
  /-- The number of the boxes of the diagram. -/
  boxes : Nat
  /-- The number of the opcodes of the program. -/
  opcodes : Nat
  /-- The number of the bytes of the program. -/
  bytes : Nat
  /-- The number of the `JUMP` opcodes of the program to an address from the stack. -/
  dynamicJumps : Nat
  /-- The number of the `JUMP` opcodes of the program to the next opcode. -/
  nextJumps : Nat
  /-- The run of the machine at each list of argument values: the bound of the gas, with the
  returned words or with `none` for a revert. -/
  runs : List (Option (Nat × Option (List Nat)))
  /-- Each run of the machine ends with the output words of the run of the diagram at the same
  values, or with a revert where the run of the diagram has no result. -/
  agree : Bool
  deriving DecidableEq

/-- The row of a diagram at the lists of argument values `argss`, with the word `enc v` for the
value `v`; `none` for a diagram with no program. -/
def row (ops : OpCode S) (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (enc : Tagged Val → Nat) (s : State Part) (w : WiringDiagram S)
    (argss : List (List (Tagged Val))) : Option Row :=
  (compiled ops w).map fun p =>
    { boxes := w.boxes.length
      opcodes := p.length
      bytes := codeSize p
      dynamicJumps := dynamicJumps p
      nextJumps := nextJumps p
      runs := argss.map fun args => machineRun p (args.map enc)
      agree := argss.all fun args =>
        decide ((machineRun p (args.map enc)).map (fun r => r.2) =
          some (diagramRun sem asBool enc s w args)) }

/-! ### The code of one operation -/

/-- The diagram of one box with the operation `o`: its input values are the operands, and its
output values are the results. -/
def opDiagram (o : S.Op) : WiringDiagram S :=
  { outerIn := [S.inVals o]
    outerOut := [S.outVals o]
    boxes := [{ kind := .op o, bypass := [[]] }]
    entry := [some ⟨.box 0 0 0, List.range (S.inVals o).length⟩]
    afterBox := [[some ⟨.exit 0, List.range (S.outVals o).length⟩]] }

/-- The row of the diagram of one box with the operation `o` has `agree` at the lists of
argument values `argss`: the program returns the results of the operation, and it reverts where
the operation has no result. -/
def opAgrees (ops : OpCode S) (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (enc : Tagged Val → Nat) (s : State Part) (o : S.Op) (argss : List (List (Tagged Val))) :
    Bool :=
  match row ops sem asBool enc s (opDiagram o) argss with
  | none => false
  | some r => r.agree

end Diagram

/-- The word of a value of `LoopForms.sig`: its number. -/
def loopWord (v : Tagged LoopForms.Val) : Nat := v.2

/-- `opAgrees` for the operation `o` of `LoopForms.sig` at lists of argument numbers. -/
def loopOpAgrees (o : LoopForms.Op) (argss : List (List Nat)) : Bool :=
  opAgrees loopOpCode LoopForms.opSem LoopForms.asBool loopWord (fun _ => ()) o
    (argss.map fun xs => xs.map LoopForms.mk)

/-- The word of a value of `M3.sig`: a number, and `1` or `0` for a flag. -/
def fig57Word : Tagged M3.Val → Nat
  | ⟨.nat, n⟩ => n
  | ⟨.bool, b⟩ => b.toNat

/-- `dec` at `0`, where its result is `0`, and at three other words. -/
example : loopOpAgrees .dec [[0], [1], [5], [2 ^ 256 - 1]] = true := by decide +kernel

/-- `pos` at `0` and at three other words. -/
example : loopOpAgrees .pos [[0], [1], [5], [2 ^ 256 - 1]] = true := by decide +kernel

/-- `inv` at three words below `2 ^ 256 - 1`. -/
example : loopOpAgrees .inv [[0], [5], [2 ^ 256 - 2]] = true := by decide +kernel

/-- `step` at four pairs with a result, and at three pairs with no result, where the program
reverts. -/
example : loopOpAgrees .step
    [[5, 2], [5, 5], [0, 0], [2 ^ 256 - 1, 1], [2, 5], [1, 2], [1, 2 ^ 256 - 1]] = true := by
  decide +kernel

/-- Each operation of `M3.sig` at three words. -/
example : [M3.Op.opA, .opB, .opX, .opY, .opZ, .opShared, .opH, .opG, .opG', .opF, .mov].all
    (fun o => opAgrees fig57OpCode M3.opSem M3.asBool fig57Word M3.emptyState o
      [[M3.mkNat 0], [M3.mkNat 5], [M3.mkNat (2 ^ 253)]]) = true := by decide +kernel

/-- `inv` at `2 ^ 256 - 1`: the result `2 ^ 256` of the semantics is not a word, and the
program returns the word `0`. -/
example :
    (loopOpAgrees .inv [[2 ^ 256 - 1]],
     (compiled loopOpCode (opDiagram LoopForms.Op.inv)).bind (machineRun · [2 ^ 256 - 1])) =
    (false, some (49, some [0])) := by
  decide +kernel

/-- `opG` at `2 ^ 255`: the result `2 ^ 256` of the semantics is not a word, and the program
returns the word `0`. -/
example :
    (opAgrees fig57OpCode M3.opSem M3.asBool fig57Word M3.emptyState M3.Op.opG
       [[M3.mkNat (2 ^ 255)]],
     (compiled fig57OpCode (opDiagram M3.Op.opG)).bind (machineRun · [2 ^ 255])) =
    (false, some (51, some [0])) := by
  decide +kernel

/-! ### The code between the boxes -/

/-- The shuffle from a stack of three words to the words at the indices `2` and `0`: a `DUP`
for each of the two words, and then a `SWAP2` and a `POP` for each of the three words below
them. The shuffle to the three words in place has no code. -/
example : (shuffle 3 [2, 0], shuffle 3 [0, 1, 2]) =
    (some [.dup ⟨2, by decide⟩, .dup ⟨1, by decide⟩, .swap ⟨1, by decide⟩, .pop,
       .swap ⟨1, by decide⟩, .pop, .swap ⟨1, by decide⟩, .pop],
     some []) := by decide +kernel

/-- `nextJumps` at the code of a jump to the label that the next point binds, and at the code
of the binder only. -/
example : (nextJumps [pushAddress 4, .jump, .jumpdest], nextJumps [.jumpdest]) = (1, 0) := by
  decide +kernel

/-! ### The loop realizations -/

/-- The row of the realization of a region with the motion `m` and the unfolding `c`, at lists
of argument numbers; `none` for a region with no diagram or no program. -/
def loopRow (m : Motion) (c : Unfolding) (r : Region LoopForms.sig) (argss : List (List Nat)) :
    Option Row :=
  (realize () 4 m c r).bind fun w =>
    row loopOpCode LoopForms.opSem LoopForms.asBool loopWord (fun _ => ()) w
      (argss.map fun xs => xs.map LoopForms.mk)

/-- The program of the realization of a region with the motion `m` and the unfolding `c`, and
the empty program for a region with no diagram or no program. -/
def loopProgram (m : Motion) (c : Unfolding) (r : Region LoopForms.sig) : List Opcode :=
  ((realize () 4 m c r).bind (compiled loopOpCode)).getD []

/-- The program of `while1` with one test for the entry and the repeat (Fig. 5.8). -/
def rolled : List Opcode := loopProgram .keep .rolled while1

/-- The program of `while1` with the first round outside the loop. -/
def unpeeled : List Opcode := loopProgram .keep (.unpeeled fun _ => true) while1

/-- The program of `while1` with two rounds for a back edge (Fig. 5.9(b)). -/
def unrolled2 : List Opcode := loopProgram .keep (.unrolled2 fun _ => true) while1

/-- The program of `while1` with the decrement ahead of the test (Fig. 5.9(a)). -/
def pipelined : List Opcode := loopProgram (.pipelined 1) .rolled while1

/-- The program of `whileInv` with `inv` in the loop (Fig. 5.10(b)). -/
def invRolled : List Opcode := loopProgram .keep .rolled whileInv

/-- The program of `whileInv` with `inv` before the test (Fig. 5.10(a)). -/
def invHoisted : List Opcode := loopProgram (.hoisted 0 1) .rolled whileInv

/-- The program of `whileInv` with `inv` under the test (§5.4.1). -/
def invPeelGuarded : List Opcode := loopProgram (.peelGuarded 1) .rolled whileInv

/-- `rolled` at `[3]`, three rounds, and at `[0]`, no round. -/
example : loopRow .keep .rolled while1 [[3], [0]] =
    some { boxes := 3, opcodes := 41, bytes := 52, dynamicJumps := 0, nextJumps := 0,
           runs := [some (253, some [0]), some (85, some [0])], agree := true } := by
  decide +kernel

/-- `unpeeled` at `[3]` and at `[0]`. -/
example : loopRow .keep (.unpeeled fun _ => true) while1 [[3], [0]] =
    some { boxes := 6, opcodes := 57, bytes := 72, dynamicJumps := 0, nextJumps := 0,
           runs := [some (241, some [0]), some (84, some [0])], agree := true } := by
  decide +kernel

/-- `unrolled2` at `[3]` and at `[0]`. -/
example : loopRow .keep (.unrolled2 fun _ => true) while1 [[3], [0]] =
    some { boxes := 6, opcodes := 57, bytes := 72, dynamicJumps := 0, nextJumps := 0,
           runs := [some (229, some [0]), some (85, some [0])], agree := true } := by
  decide +kernel

/-- `pipelined` at `[3]` and at `[0]`. -/
example : loopRow (.pipelined 1) .rolled while1 [[3], [0]] =
    some { boxes := 3, opcodes := 64, bytes := 75, dynamicJumps := 0, nextJumps := 0,
           runs := [some (467, some [0]), some (155, some [0])], agree := true } := by
  decide +kernel

/-- The numbers of the `JUMP` and of the `JUMPI` opcodes that the runs of `rolled`, of
`unpeeled`, and of `unrolled2` execute at `[3]`: four, three, and two `JUMP` opcodes, and five
`JUMPI` opcodes each. -/
example : [rolled, unpeeled, unrolled2].map (jumpsRun · [3]) =
    [some (4, 5), some (3, 5), some (2, 5)] := by decide +kernel

/-- The box of each route of the diagrams of `unpeeled` and of `unrolled2`, `none` for the exit:
the two diagrams differ in the route after box `5`. -/
example :
    ((realize () 4 .keep (.unpeeled fun _ => true) while1).map fun w =>
        w.afterBox.map fun rs => rs.map WiringDiagram.routeBox,
     (realize () 4 .keep (.unrolled2 fun _ => true) while1).map fun w =>
        w.afterBox.map fun rs => rs.map WiringDiagram.routeBox) =
    (some [[some 1], [some 2, none], [some 3], [some 4], [some 5, none], [some 3]],
     some [[some 1], [some 2, none], [some 3], [some 4], [some 5, none], [some 0]]) := by
  decide +kernel

/-- `invRolled` at `[8, 1]`, four rounds, at `[0, 1]`, no round, and at `[7, 1]`, where the run
of the diagram has no result and the machine reverts. -/
example : loopRow .keep .rolled whileInv [[8, 1], [0, 1], [7, 1]] =
    some { boxes := 4, opcodes := 78, bytes := 93, dynamicJumps := 0, nextJumps := 0,
           runs := [some (624, some [0]), some (112, some [0]), some (534, none)],
           agree := true } := by
  decide +kernel

/-- `invHoisted` at `[8, 1]`, at `[0, 1]`, and at `[7, 1]`. -/
example : loopRow (.hoisted 0 1) .rolled whileInv [[8, 1], [0, 1], [7, 1]] =
    some { boxes := 4, opcodes := 87, bytes := 102, dynamicJumps := 0, nextJumps := 0,
           runs := [some (606, some [0]), some (150, some [0]), some (503, none)],
           agree := true } := by
  decide +kernel

/-- `invPeelGuarded` at `[8, 1]`, at `[0, 1]`, and at `[7, 1]`. -/
example : loopRow (.peelGuarded 1) .rolled whileInv [[8, 1], [0, 1], [7, 1]] =
    some { boxes := 6, opcodes := 106, bytes := 125, dynamicJumps := 0, nextJumps := 0,
           runs := [some (586, some [0]), some (111, some [0]), some (495, none)],
           agree := true } := by
  decide +kernel

/-! ### The arrangements of Fig. 5.7 -/

/-- The arguments `[P1, P2, x]` of Fig. 5.7 with `x = 5`, at the four cases of the two flags:
both true, `P1` only, `P2` only, and both false. -/
def fig57Cases : List (List (Tagged M3.Val)) :=
  [[M3.mkBool true, M3.mkBool true, M3.mkNat 5], [M3.mkBool true, M3.mkBool false, M3.mkNat 5],
   [M3.mkBool false, M3.mkBool true, M3.mkNat 5], [M3.mkBool false, M3.mkBool false, M3.mkNat 5]]

/-- The program of an arrangement of Fig. 5.7, and the empty program for a diagram with no
program. -/
def fig57Program (w : WiringDiagram M3.sig) : List Opcode :=
  (compiled fig57OpCode w).getD []

/-- Fig. 5.7(a) with one `X`: the words `(A, X) = (6, 15)` where `P1` is true, `(B, X) = (7, 15)`
where `P2` only is true, and `(A, Y) = (6, 25)` where both are false. -/
example : row fig57OpCode M3.opSem M3.asBool fig57Word M3.emptyState fig57aShareX fig57Cases =
    some { boxes := 7, opcodes := 96, bytes := 121, dynamicJumps := 0, nextJumps := 0,
           runs := [some (165, some [6, 15]), some (165, some [6, 15]),
                    some (174, some [7, 15]), some (173, some [6, 25])],
           agree := true } := by
  decide +kernel

/-- Fig. 5.7(a) with one `A`. -/
example : row fig57OpCode M3.opSem M3.asBool fig57Word M3.emptyState fig57aShareA fig57Cases =
    some { boxes := 7, opcodes := 90, bytes := 115, dynamicJumps := 0, nextJumps := 0,
           runs := [some (138, some [6, 15]), some (138, some [6, 15]),
                    some (173, some [7, 15]), some (158, some [6, 25])],
           agree := true } := by
  decide +kernel

/-- Fig. 5.7(b): `A` and `X` before the tests. -/
example : row fig57OpCode M3.opSem M3.asBool fig57Word M3.emptyState fig57bSpec fig57Cases =
    some { boxes := 6, opcodes := 119, bytes := 143, dynamicJumps := 0, nextJumps := 0,
           runs := [some (233, some [6, 15]), some (233, some [6, 15]),
                    some (259, some [7, 15]), some (275, some [6, 25])],
           agree := true } := by
  decide +kernel

/-- Fig. 5.7(c) with two moves. -/
example : row fig57OpCode M3.opSem M3.asBool fig57Word M3.emptyState fig57cTwoMoves fig57Cases =
    some { boxes := 8, opcodes := 122, bytes := 146, dynamicJumps := 0, nextJumps := 0,
           runs := [some (229, some [6, 15]), some (229, some [6, 15]),
                    some (244, some [7, 15]), some (237, some [6, 25])],
           agree := true } := by
  decide +kernel

/-- Fig. 5.7(c) with one move. -/
example : row fig57OpCode M3.opSem M3.asBool fig57Word M3.emptyState fig57cOneMove fig57Cases =
    some { boxes := 8, opcodes := 112, bytes := 137, dynamicJumps := 0, nextJumps := 0,
           runs := [some (202, some [6, 15]), some (202, some [6, 15]),
                    some (243, some [7, 15]), some (206, some [6, 25])],
           agree := true } := by
  decide +kernel

/-- One `A` in a box with two bypass cases: the program has one `JUMP` to an address from the
stack. -/
example : row fig57OpCode M3.opSem M3.asBool fig57Word M3.emptyState fig57ParaBypass fig57Cases =
    some { boxes := 6, opcodes := 110, bytes := 144, dynamicJumps := 1, nextJumps := 0,
           runs := [some (195, some [6, 15]), some (195, some [6, 15]),
                    some (186, some [7, 15]), some (203, some [6, 25])],
           agree := true } := by
  decide +kernel

/-! ### The shared code of `fig57ParaBypass` -/

/-- The keys of the labels whose address a listing pushes (`pushLabel`), in the order of the
listing. -/
def pushedLabels : List (Point evmTarget EvmLabel) → List BlockKey
  | [] => []
  | .plain _ :: ps => pushedLabels ps
  | .label _ :: ps => pushedLabels ps
  | .jump .goto _ :: ps => pushedLabels ps
  | .jump .iftrue _ :: ps => pushedLabels ps
  | .jump .pushLabel ℓ :: ps => ℓ.1 :: pushedLabels ps
  | .ret _ _ :: ps => pushedLabels ps

/-- The listing of `fig57ParaBypass` pushes the address of the code after box `2` for each of
the two bypass cases of the box. -/
example : (lowerDiagram fig57OpCode fig57ParaBypass).map pushedLabels =
    some [.after 2 0, .after 2 1] := by decide +kernel

/-- The listing of each other arrangement pushes no address of a label. -/
example : [fig57aShareX, fig57aShareA, fig57bSpec, fig57cTwoMoves, fig57cOneMove].map
    (fun w => (lowerDiagram fig57OpCode w).map pushedLabels) = List.replicate 5 (some []) := by
  decide +kernel

/-- The opcodes of the shared code in the program of `fig57ParaBypass`:

- the code of box `2` from opcode `44`, at the position `66`: its `JUMPDEST`, the code of
  `opA`, the `SWAP1` that puts the result below the address, and the `JUMP` to the address;
- the route to the box for the bypass case `0`, from opcode `22`: the `PUSH2` of the address
  `72`, the `SWAP1` that puts it below the input, and the jump to the position `66`;
- the route to the box for the bypass case `1`, from opcode `33`, with the address `83`;
- the two addresses are positions of a `JUMPDEST`, opcodes `49` and `58`. -/
example :
    (((fig57Program fig57ParaBypass).drop 44).take 5,
     offset (fig57Program fig57ParaBypass) 44,
     ((fig57Program fig57ParaBypass).drop 22).take 4,
     ((fig57Program fig57ParaBypass).drop 33).take 4,
     jumpTarget (fig57Program fig57ParaBypass) 72,
     jumpTarget (fig57Program fig57ParaBypass) 83) =
    ([.jumpdest, .push ⟨0, by decide⟩ 1, .add, .swap ⟨0, by decide⟩, .jump],
     66,
     [pushAddress 72, .swap ⟨0, by decide⟩, pushAddress 66, .jump],
     [pushAddress 83, .swap ⟨0, by decide⟩, pushAddress 66, .jump],
     some 49,
     some 58) := by
  decide +kernel

/-! ### Axiom audit -/

/-- info: 'Sonatina.Checks.EvmCost.loopOpCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.loopOpCode

/-- info: 'Sonatina.Checks.EvmCost.fig57OpCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.fig57OpCode

/-- info: 'Sonatina.Checks.EvmCost.machineRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.machineRun

/-- info: 'Sonatina.Checks.EvmCost.stepsAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.stepsAt

/-- info: 'Sonatina.Checks.EvmCost.jumpsRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.jumpsRun

/-- info: 'Sonatina.Checks.EvmCost.dynamicJumps' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.dynamicJumps

/-- info: 'Sonatina.Checks.EvmCost.nextJumpsFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.nextJumpsFrom

/-- info: 'Sonatina.Checks.EvmCost.nextJumps' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.nextJumps

/-- info: 'Sonatina.Checks.EvmCost.compiled' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.compiled

/-- info: 'Sonatina.Checks.EvmCost.diagramRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.diagramRun

/-- info: 'Sonatina.Checks.EvmCost.Row' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.Row

/-- info: 'Sonatina.Checks.EvmCost.instDecidableEqRow' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.instDecidableEqRow

/-- info: 'Sonatina.Checks.EvmCost.row' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.row

/-- info: 'Sonatina.Checks.EvmCost.opDiagram' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.opDiagram

/-- info: 'Sonatina.Checks.EvmCost.opAgrees' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.opAgrees

/-- info: 'Sonatina.Checks.EvmCost.loopWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.loopWord

/-- info: 'Sonatina.Checks.EvmCost.loopOpAgrees' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.loopOpAgrees

/-- info: 'Sonatina.Checks.EvmCost.fig57Word' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.fig57Word

/-- info: 'Sonatina.Checks.EvmCost.loopRow' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.loopRow

/-- info: 'Sonatina.Checks.EvmCost.loopProgram' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.loopProgram

/-- info: 'Sonatina.Checks.EvmCost.rolled' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.rolled

/-- info: 'Sonatina.Checks.EvmCost.unpeeled' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.unpeeled

/-- info: 'Sonatina.Checks.EvmCost.unrolled2' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.unrolled2

/-- info: 'Sonatina.Checks.EvmCost.pipelined' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.pipelined

/-- info: 'Sonatina.Checks.EvmCost.invRolled' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.invRolled

/-- info: 'Sonatina.Checks.EvmCost.invHoisted' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.invHoisted

/-- info: 'Sonatina.Checks.EvmCost.invPeelGuarded' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.invPeelGuarded

/-- info: 'Sonatina.Checks.EvmCost.fig57Cases' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.fig57Cases

/-- info: 'Sonatina.Checks.EvmCost.fig57Program' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.fig57Program

/-- info: 'Sonatina.Checks.EvmCost.pushedLabels' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmCost.pushedLabels

end Sonatina.Checks.EvmCost
