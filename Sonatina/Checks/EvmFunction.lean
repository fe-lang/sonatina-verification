import Sonatina.EvmFunction

/-!
# Checks of the code of a call

1. The opcodes of the entry and of the exit at numbers: the width of each `PUSH`, the `DUP` of
   each returned variable, and the returned variables with no exit.
2. Five functions of `Sonatina.MiniStele`: an arithmetic function with two parameters and one
   returned variable, a loop with two returned variables, an update of a storage slot with a
   `require` on the value of the call, a write and a read of a storage array, and a loop that
   writes a storage array. The prefix, the suffix, and the bytes of the first one.
3. For each function: the number of the opcodes and of the bytes of its machine code, and the
   runs of the machine (`Machine.run`) on the code from the empty stack, the position `0`, and
   the empty memory, compared with the runs of the function (`SFun.run`) at the same arguments
   and storage. The calls of `deposit`, `put`, and `fill` have a revert in the body, and the
   calls of each function have a call with one byte less of data than the selector and the
   arguments, which reverts at the size test.
4. Fallthrough: for each function, the number of the bytes of `assemble` of the prefix, the
   listing of the diagram of its body, and the suffix, and for `sumLoop` this number with the
   number of the bytes of its machine code.
5. A diagram with two input words and one output word through `compileDiagram`, and the
   functions and the diagrams with no machine code.
6. Axiom audit of the definitions of `Sonatina.EvmFunction` and of this module.

The kernel compares the two sides of each equality.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmFunction

open Sonatina.MiniStele

/-! ### The opcodes of the entry and of the exit -/

/-- A `PUSH` of a number has the least width of the number: `PUSH1` of `68`, and `PUSH2` of
`260`. -/
example : sizeTest 2 = [.push 0 68, .calldatasize, .lt] := by decide +kernel
example : sizeTest 8 = [.push 1 260, .calldatasize, .lt] := by decide +kernel

/-- The local variables first, and the arguments from the last one to the first one. -/
example : loadVars 2 1 = [.push0, .push 0 36, .calldataload, .push 0 4, .calldataload] := by
  decide +kernel
example : loadVars 0 2 = [.push0, .push0] := by decide +kernel

/-- The variable `r` is `DUP(r + 1)`, and the position of the first word of the memory is
`PUSH0`. -/
example : returnVars 3 [2] = some [.dup 2, .push0, .mstore, .push 0 32, .push0, .ret] := by
  decide +kernel
example : returnVars 2 [1, 0] =
    some [.dup 1, .push0, .mstore, .dup 0, .push 0 32, .mstore, .push 0 64, .push0, .ret] := by
  decide +kernel
example : returnVars 16 [15] = some [.dup 15, .push0, .mstore, .push 0 32, .push0, .ret] := by
  decide +kernel

/-- No returned variable is `STOP`. -/
example : returnVars 0 [] = some [.stop] := by decide +kernel

/-- A returned variable that is not a word of the stack, and one beyond `DUP16`, have no
exit. -/
example : returnVars 3 [3] = none := by decide +kernel
example : returnVars 17 [0, 16] = none := by decide +kernel

/-! ### Functions -/

/-- `x₂ := x₀ * x₁ + x₀`, with the returned variable `x₂`. -/
def mulAdd : SFun :=
  { params := 2, locals := 1
    body := .assign 2 (.bin .add (.bin .mul (.var 0) (.var 1)) (.var 0))
    rets := [2] }

/-- `x₁ := 0; while x₀ { x₁ := x₁ + x₀; x₀ := x₀ - 1 }`, with the returned variables `x₁` and
`x₀`. -/
def sumLoop : SFun :=
  { params := 1, locals := 1
    body := .seq (.assign 1 (.lit 0))
      (.whileLoop (.var 0)
        (.seq (.assign 1 (.bin .add (.var 1) (.var 0)))
          (.assign 0 (.bin .sub (.var 0) (.lit 1)))))
    rets := [1, 0] }

/-- `require (callvalue == 0); sstore 0 (sload 0 + x₀)`, with no returned variable. -/
def deposit : SFun :=
  { params := 1, locals := 0
    body := .seq (.require (.bin .eq .callvalue (.lit 0)))
      (.sstore 0 (.bin .add (.sload 0) (.var 0)))
    rets := [] }

/-- `a[x₀] := x₁; x₁ := a[x₀]` on the array `a` of `4` slots from `10`, with the returned
variable `x₁`. -/
def put : SFun :=
  { params := 2, locals := 0
    body := .seq (.astore 10 4 (.var 0) (.var 1)) (.assign 1 (.aload 10 4 (.var 0)))
    rets := [1] }

/-- `while x₀ < x₁ { a[x₀] := x₀ * x₀; x₀ := x₀ + 1 }` on the array `a` of `4` slots from
`10`, with the returned variable `x₀`. -/
def fill : SFun :=
  { params := 2, locals := 0
    body := .whileLoop (.bin .lt (.var 0) (.var 1))
      (.seq (.astore 10 4 (.var 0) (.bin .mul (.var 0) (.var 0)))
        (.assign 0 (.bin .add (.var 0) (.lit 1))))
    rets := [0] }

/-- The prefix of `mulAdd`: the size test at `4 + 32 * 2`, the jump to the revert, the local
variable, and the two arguments. -/
example : functionPrefix mulAdd =
    [.plain (.push 0 68), .plain .calldatasize, .plain .lt, .jump .iftrue revertLabel,
      .plain .push0, .plain (.push 0 36), .plain .calldataload, .plain (.push 0 4),
      .plain .calldataload] :=
  rfl

/-- The suffix of `mulAdd`: the return of `x₂`, the binder of the revert, and the revert. -/
example : functionSuffix mulAdd =
    some [.plain (.dup 2), .plain .push0, .plain .mstore, .plain (.push 0 32), .plain .push0,
      .plain .ret, .label revertLabel, .plain .push0, .plain .push0, .plain .revert] :=
  rfl

/-- The bytes of `mulAdd`. The first 15 bytes are the prefix, with the address `0x0021` of the
revert. The next 11 bytes are the body, which has no `JUMP` and no `JUMPDEST`. The last 11
bytes are the suffix, with the `JUMPDEST` of the revert at `0x21`. -/
example : functionBytes mulAdd =
    some [0x60, 0x44, 0x36, 0x10, 0x61, 0x00, 0x21, 0x57, 0x5f, 0x60, 0x24, 0x35, 0x60, 0x04,
      0x35, 0x90, 0x91, 0x50, 0x81, 0x81, 0x02, 0x81, 0x90, 0x01, 0x91, 0x90, 0x82, 0x5f, 0x52,
      0x60, 0x20, 0x5f, 0xf3, 0x5b, 0x5f, 0x5f, 0xfd] := by
  decide +kernel

/-! ### Runs -/

/-- A call: its value, its arguments, the number of the bytes of its data, the word of the
storage slot `0`, and the words of the array of `4` slots from `10`. -/
structure Call where
  value : Nat
  args : List Nat
  size : Nat
  slot : Nat
  cells : List Nat

/-- The call whose data has the selector and the arguments. -/
def call (value : Nat) (args : List Nat) (slot : Nat := 0) (cells : List Nat := []) : Call :=
  ⟨value, args, 4 + 32 * args.length, slot, cells⟩

/-- The call with one byte less of data. -/
def short (c : Call) : Call :=
  { c with size := c.size - 1 }

/-- The data of a call: argument `i` is the word at the position `4 + 32 * i`. -/
def callData (c : Call) : CallData :=
  { callvalue := c.value, size := c.size
    word := fun a => if 4 ≤ a ∧ (a - 4) % 32 = 0 then nthD c.args ((a - 4) / 32) 0 else 0 }

/-- The storage of a call for a function. -/
def sourceStore (c : Call) : Store :=
  ⟨fun k => if k = 0 then c.slot else 0,
    fun base len i => if base = 10 ∧ len = 4 then nthD c.cells i 0 else 0⟩

/-- The storage of a call for the machine: the slot `0` at the key `0`, and the element `i` of
the array at the key `10 + i`. -/
def machineStore (c : Call) : Nat → Nat :=
  fun k => if k = 0 then c.slot else if 10 ≤ k ∧ k < 14 then nthD c.cells (k - 10) 0 else 0

/-- The result of a run: the returned words, with the storage slot `0` and the four words of
the array; the inner `none` is a revert, and the outer `none` is a run with no end in the
bound. -/
abbrev Result := Option (Option (List Nat × List Nat))

/-- The run of the machine on a code, at most 2000 steps from the empty stack, the position
`0`, and the empty memory. -/
def machineRun (code : List Opcode) (c : Call) : Result :=
  (Machine.run (callData c) code 2000 ⟨0, [], [], 0, machineStore c⟩).map
    fun p => p.2.map fun r => (r.1, [r.2 0, r.2 10, r.2 11, r.2 12, r.2 13])

/-- The run of a function, at most 64 rounds of each loop. -/
def sourceRun (f : SFun) (c : Call) : Result :=
  (f.run c.value 64 c.args (sourceStore c)).map fun r => r.map fun p =>
    (p.1, [p.2.slot 0, p.2.arr 10 4 0, p.2.arr 10 4 1, p.2.arr 10 4 2, p.2.arr 10 4 3])

/-- The number of the opcodes of a code, the number of its bytes, and the results of its runs
on calls. -/
structure Report where
  opcodes : Nat
  bytes : Nat
  runs : List Result
  deriving DecidableEq

/-- The report of a code on calls. -/
def report (code : Option (List Opcode)) (cs : List Call) : Option Report :=
  code.map fun c => ⟨c.length, (encode c).length, cs.map (machineRun c)⟩

/-- The calls of `mulAdd`. -/
def mulAddCalls : List Call := [call 0 [3, 4], call 0 [0, 0], call 0 [2 ^ 255, 2]]

/-- The code of `mulAdd` has 31 opcodes and 37 bytes. Its runs are the runs of the function,
and the call with 67 bytes of data reverts. -/
example : report (compileFunction mulAdd) (mulAddCalls ++ [short (call 0 [3, 4])]) =
    some ⟨31, 37, mulAddCalls.map (sourceRun mulAdd) ++ [some none]⟩ := by
  decide +kernel

/-- The product wraps at `2 ^ 256`. -/
example : mulAddCalls.map (sourceRun mulAdd) =
    [some (some ([15], [0, 0, 0, 0, 0])), some (some ([0], [0, 0, 0, 0, 0])),
      some (some ([2 ^ 255], [0, 0, 0, 0, 0]))] := by
  decide +kernel

/-- The calls of `sumLoop`. -/
def sumLoopCalls : List Call := [call 0 [4], call 0 [0], call 0 [10]]

/-- The code of `sumLoop` has 50 opcodes and 67 bytes. Its runs are the runs of the
function, and the call with 35 bytes of data reverts. -/
example : report (compileFunction sumLoop) (sumLoopCalls ++ [short (call 0 [4])]) =
    some ⟨50, 67, sumLoopCalls.map (sourceRun sumLoop) ++ [some none]⟩ := by
  decide +kernel

/-- The returned words are the sum and the counter at the end of the loop. -/
example : sumLoopCalls.map (sourceRun sumLoop) =
    [some (some ([10, 0], [0, 0, 0, 0, 0])), some (some ([0, 0], [0, 0, 0, 0, 0])),
      some (some ([55, 0], [0, 0, 0, 0, 0]))] := by
  decide +kernel

/-- The calls of `deposit`, on the slot `0` with the word `5`. -/
def depositCalls : List Call := [call 0 [42] 5, call 1 [42] 5]

/-- The code of `deposit` has 29 opcodes and 35 bytes. Its runs are the runs of the function,
and the call with 35 bytes of data reverts. -/
example : report (compileFunction deposit) (depositCalls ++ [short (call 0 [42] 5)]) =
    some ⟨29, 35, depositCalls.map (sourceRun deposit) ++ [some none]⟩ := by
  decide +kernel

/-- The call with the value `0` writes the slot and returns no word, and the call with the
value `1` reverts in the body. -/
example : depositCalls.map (sourceRun deposit) =
    [some (some ([], [47, 0, 0, 0, 0])), some none] := by
  decide +kernel

/-- The calls of `put`, on the array with the words `1`, `2`, `3`, `4`. -/
def putCalls : List Call := [call 0 [3, 8] 0 [1, 2, 3, 4], call 0 [4, 8] 0 [1, 2, 3, 4]]

/-- The code of `put` has 47 opcodes and 61 bytes. Its runs are the runs of the function, and
the call with 67 bytes of data reverts. -/
example : report (compileFunction put) (putCalls ++ [short (call 0 [3, 8] 0 [1, 2, 3, 4])]) =
    some ⟨47, 61, putCalls.map (sourceRun put) ++ [some none]⟩ := by
  decide +kernel

/-- The index `3` is in the array, and the call with the index `4` reverts in the body. -/
example : putCalls.map (sourceRun put) =
    [some (some ([8], [0, 1, 2, 3, 8])), some none] := by
  decide +kernel

/-- The calls of `fill`. -/
def fillCalls : List Call := [call 0 [0, 4] 0 [9, 9, 9, 9], call 0 [0, 5], call 0 [2, 2]]

/-- The code of `fill` has 60 opcodes and 81 bytes. Its runs are the runs of the function,
and the call with 67 bytes of data reverts. -/
example : report (compileFunction fill) (fillCalls ++ [short (call 0 [0, 4])]) =
    some ⟨60, 81, fillCalls.map (sourceRun fill) ++ [some none]⟩ := by
  decide +kernel

/-- Four rounds write the array, a fifth round has the index `4` and reverts in the body, and
no round keeps the array. -/
example : fillCalls.map (sourceRun fill) =
    [some (some ([4], [0, 0, 1, 4, 9])), some none, some (some ([2], [0, 0, 0, 0, 0]))] := by
  decide +kernel

/-! ### Fallthrough -/

/-- The number of the bytes of `assemble` of the prefix, the listing of the diagram of the body
of a function, and the suffix. The body has each jump and each binder of the lowering. -/
def listingBytes (f : SFun) : Option Nat :=
  (MiniStele.lower f.vars f.body).bind fun w =>
    (lowerDiagram evmOpCode w).bind fun l =>
      (functionSuffix f).map fun s =>
        (encode (assemble (functionPrefix f ++ l ++ s))).length

/-- The numbers for `mulAdd`, `sumLoop`, `deposit`, `put`, and `fill`. The machine code of each
function, with fallthrough in the body, has 37, 67, 35, 61, and 81 bytes. -/
example : [mulAdd, sumLoop, deposit, put, fill].map listingBytes =
    [some 52, some 96, some 75, some 76, some 120] := by
  decide +kernel

/-- `sumLoop` has 96 bytes with the listing of the diagram as the body, and its machine code
has 67 bytes. -/
example : (listingBytes sumLoop, (functionBytes sumLoop).map List.length) =
    (some 96, some 67) := by
  decide +kernel

/-! ### A diagram with one output word -/

/-- The sum of the two input words. -/
def addWords : WiringDiagram evmSig :=
  { outerIn := [[.word, .word]], outerOut := [[.word]]
    boxes := [ { kind := .op .add, bypass := [[]] } ]
    entry := [some ⟨.box 0 0 0, [0, 1]⟩]
    afterBox := [ [some ⟨.exit 0, [0]⟩] ] }

/-- The code of the call with two arguments around `addWords`, which returns the output word:
20 opcodes and 26 bytes. The call with 67 bytes of data reverts. -/
example : report (compileDiagram evmOpCode 2 0 [0] addWords)
      [call 0 [3, 4], call 0 [2 ^ 256 - 1, 1], short (call 0 [3, 4])] =
    some ⟨20, 26, [some (some ([7], [0, 0, 0, 0, 0])), some (some ([0], [0, 0, 0, 0, 0])),
      some none]⟩ := by
  decide +kernel

/-- A 17-variable function (`14` parameters and `3` locals) that triggers boundary-window spilling
(`diagramMaxLive = 19`, `diagramSpillSlots = 14`), exercising spilled parameters, arithmetic on
spilled and stack-resident variables, storage slot `0` read/write, and returning both spilled
(`x₁₆`, `x₁₃`) and stack-resident (`x₀`) variables. -/
def wideFun : SFun :=
  { params := 14, locals := 3
    body := .seq (.assign 16 (.bin .add (.var 0) (.var 13)))
      (.sstore 0 (.bin .add (.sload 0) (.var 16)))
    rets := [16, 13, 0] }

/-- Calls of `wideFun`. -/
def wideFunCalls : List Call :=
  [ call 0 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10] 100
  , call 0 [2 ^ 256 - 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1] 7 ]

/-- `wideFun` compiles with boundary-window spilling (`235` opcodes, `355` bytes) and matches
`SFun.run` on every call; the call with one byte less of data reverts at the size test. -/
example : report (compileFunction wideFun)
      (wideFunCalls ++ [short (call 0 [5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10] 100)]) =
    some ⟨235, 355, wideFunCalls.map (sourceRun wideFun) ++ [some none]⟩ := by
  decide +kernel

/-- Concrete expected results of `wideFunCalls`. -/
example : wideFunCalls.map (sourceRun wideFun) =
    [ some (some ([15, 10, 5], [115, 0, 0, 0, 0]))
    , some (some ([0, 1, 2 ^ 256 - 1], [7, 0, 0, 0, 0])) ] := by
  decide +kernel

/-- `returnVarsK` supports deep return variables when `K > 0`. -/
example : (returnVarsK 12 18 [17, 13, 0]).isSome = true := by decide +kernel
example : returnVarsK 12 18 [18] = none := by decide +kernel

/-! ### Functions and diagrams with no machine code -/

/-- The input case of the diagram does not have the variables of the entry. -/
example : compileDiagram evmOpCode 1 0 [0] addWords = none := by decide +kernel
example : compileDiagram evmOpCode 2 1 [0] addWords = none := by decide +kernel

/-- The returned variable is not an output word of the diagram. -/
example : compileDiagram evmOpCode 2 0 [1] addWords = none := by decide +kernel

/-- The returned variable is not a variable of the function. -/
example : compileFunction { mulAdd with rets := [3] } = none := by decide +kernel

/-! ### Axiom audit -/

/-- info: 'Sonatina.sizeTest' does not depend on any axioms -/
#guard_msgs in
#print axioms sizeTest

/-- info: 'Sonatina.loadArgs' does not depend on any axioms -/
#guard_msgs in
#print axioms loadArgs

/-- info: 'Sonatina.loadVars' does not depend on any axioms -/
#guard_msgs in
#print axioms loadVars

/-- info: 'Sonatina.storeSpillArgs' does not depend on any axioms -/
#guard_msgs in
#print axioms storeSpillArgs

/-- info: 'Sonatina.loadVarsK' does not depend on any axioms -/
#guard_msgs in
#print axioms loadVarsK

/-- info: 'Sonatina.fetchVarK' does not depend on any axioms -/
#guard_msgs in
#print axioms fetchVarK

/-- info: 'Sonatina.dupVar' does not depend on any axioms -/
#guard_msgs in
#print axioms dupVar

/-- info: 'Sonatina.storeVars' does not depend on any axioms -/
#guard_msgs in
#print axioms storeVars

/-- info: 'Sonatina.storeVarsK' does not depend on any axioms -/
#guard_msgs in
#print axioms storeVarsK

/-- info: 'Sonatina.returnOps' does not depend on any axioms -/
#guard_msgs in
#print axioms returnOps

/-- info: 'Sonatina.returnOpsK' does not depend on any axioms -/
#guard_msgs in
#print axioms returnOpsK

/-- info: 'Sonatina.returnVars' does not depend on any axioms -/
#guard_msgs in
#print axioms returnVars

/-- info: 'Sonatina.returnVarsK' does not depend on any axioms -/
#guard_msgs in
#print axioms returnVarsK

/-- info: 'Sonatina.revertCode' does not depend on any axioms -/
#guard_msgs in
#print axioms revertCode

/-- info: 'Sonatina.revertLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms revertLabel

/-- info: 'Sonatina.codePrefix' does not depend on any axioms -/
#guard_msgs in
#print axioms codePrefix

/-- info: 'Sonatina.codePrefixK' does not depend on any axioms -/
#guard_msgs in
#print axioms codePrefixK

/-- info: 'Sonatina.codeSuffix' does not depend on any axioms -/
#guard_msgs in
#print axioms codeSuffix

/-- info: 'Sonatina.codeSuffixK' does not depend on any axioms -/
#guard_msgs in
#print axioms codeSuffixK

/-- info: 'Sonatina.iftrue_revertLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms iftrue_revertLabel

/-- info: 'Sonatina.frameCode' does not depend on any axioms -/
#guard_msgs in
#print axioms frameCode

/-- info: 'Sonatina.wrapCode' does not depend on any axioms -/
#guard_msgs in
#print axioms wrapCode

/-- info: 'Sonatina.wrapCodeK' does not depend on any axioms -/
#guard_msgs in
#print axioms wrapCodeK

/-- info: 'Sonatina.fallthroughBody' does not depend on any axioms -/
#guard_msgs in
#print axioms fallthroughBody

/-- info: 'Sonatina.diagramBody' does not depend on any axioms -/
#guard_msgs in
#print axioms diagramBody

/-- info: 'Sonatina.diagramBytecode' does not depend on any axioms -/
#guard_msgs in
#print axioms diagramBytecode

/-- info: 'Sonatina.compileDiagram' does not depend on any axioms -/
#guard_msgs in
#print axioms compileDiagram

/-- info: 'Sonatina.functionPrefix' does not depend on any axioms -/
#guard_msgs in
#print axioms functionPrefix

/-- info: 'Sonatina.functionSuffix' does not depend on any axioms -/
#guard_msgs in
#print axioms functionSuffix

/-- info: 'Sonatina.wrapFunction' does not depend on any axioms -/
#guard_msgs in
#print axioms wrapFunction

/-- info: 'Sonatina.functionBytecode' does not depend on any axioms -/
#guard_msgs in
#print axioms functionBytecode

/-- info: 'Sonatina.compileFunction' does not depend on any axioms -/
#guard_msgs in
#print axioms compileFunction

/-- info: 'Sonatina.functionBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms functionBytes

/-- info: 'Sonatina.Checks.EvmFunction.mulAdd' does not depend on any axioms -/
#guard_msgs in
#print axioms mulAdd

/-- info: 'Sonatina.Checks.EvmFunction.sumLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms sumLoop

/-- info: 'Sonatina.Checks.EvmFunction.deposit' does not depend on any axioms -/
#guard_msgs in
#print axioms deposit

/-- info: 'Sonatina.Checks.EvmFunction.put' does not depend on any axioms -/
#guard_msgs in
#print axioms put

/-- info: 'Sonatina.Checks.EvmFunction.fill' does not depend on any axioms -/
#guard_msgs in
#print axioms fill

/-- info: 'Sonatina.Checks.EvmFunction.wideFun' does not depend on any axioms -/
#guard_msgs in
#print axioms wideFun

/-- info: 'Sonatina.Checks.EvmFunction.addWords' does not depend on any axioms -/
#guard_msgs in
#print axioms addWords

/-- info: 'Sonatina.Checks.EvmFunction.call' does not depend on any axioms -/
#guard_msgs in
#print axioms call

/-- info: 'Sonatina.Checks.EvmFunction.short' does not depend on any axioms -/
#guard_msgs in
#print axioms short

/-- info: 'Sonatina.Checks.EvmFunction.callData' does not depend on any axioms -/
#guard_msgs in
#print axioms callData

/-- info: 'Sonatina.Checks.EvmFunction.sourceStore' does not depend on any axioms -/
#guard_msgs in
#print axioms sourceStore

/-- info: 'Sonatina.Checks.EvmFunction.machineStore' does not depend on any axioms -/
#guard_msgs in
#print axioms machineStore

/-- info: 'Sonatina.Checks.EvmFunction.machineRun' does not depend on any axioms -/
#guard_msgs in
#print axioms machineRun

/-- info: 'Sonatina.Checks.EvmFunction.sourceRun' does not depend on any axioms -/
#guard_msgs in
#print axioms sourceRun

/-- info: 'Sonatina.Checks.EvmFunction.report' does not depend on any axioms -/
#guard_msgs in
#print axioms report

/-- info: 'Sonatina.Checks.EvmFunction.listingBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms listingBytes

end Sonatina.Checks.EvmFunction
