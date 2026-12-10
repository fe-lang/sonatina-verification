import Sonatina.EvmOpCodeSound
import Sonatina.MiniSteleSound

/-!
# Checks of the lowering of a wiring diagram to EVM code

1. Four diagrams of `evmSig`: an increment, a loop that sums the numbers down from its input,
   a branch with an addition that the two arms share (a box with two bypass cases, the
   `Para_×` form of Lawrence, "Optimizing compilation with the Value State Dependence Graph",
   University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4), and an update of a
   storage slot and of a storage array with an assertion.
2. The lowering of each diagram (`lowerDiagram evmOpCode`), the opcodes and the bytes of the
   increment, the bytes of the shared addition, and two diagrams with no lowering.
3. Runs of the machine (`Machine.run`) on the code of each diagram, with a `RETURN` of the
   output word after it, and the runs of the diagram (`WiringDiagram.exec`) at the same
   arguments: the output words and the storage of the two runs, and a revert of the machine
   where the run of the diagram stops.
4. The checks of a storage layout, the theorems `evmLower_runs_assemble` and
   `evmLower_stops_assemble` at the storage update, and the relation of a layout at the state
   of a storage of `Sonatina.MiniStele`.
5. Axiom audit of the definitions of `Sonatina.EvmTarget`, `Sonatina.EvmProgram`,
   `Sonatina.EvmLower`, `Sonatina.EvmPlacement`, `Sonatina.EvmLowerSound`,
   `Sonatina.EvmLayout`, and `Sonatina.EvmOpCodeSound`, and of the theorems of the lowering.

The kernel compares the two sides of each equality.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmLower

/-! ### Diagrams -/

/-- The input plus one. -/
def addOne : WiringDiagram evmSig :=
  { outerIn := [[.word]], outerOut := [[.word]]
    boxes := [ { kind := .op (.const 1), bypass := [[.word]] }
             , { kind := .op .add, bypass := [[]] } ]
    entry := [some ⟨.box 0 0 0, [0]⟩]
    afterBox := [ [some ⟨.box 1 0 0, [1, 0]⟩]
                , [some ⟨.exit 0, [0]⟩] ] }

/-- The sum `n + (n - 1) + … + 1` of the input `n`. The branch box `1` has the values
`[n, sum, n]`, and the route from box `4` to it is the back edge of the loop. -/
def sumLoop : WiringDiagram evmSig :=
  { outerIn := [[.word]], outerOut := [[.word]]
    boxes := [ { kind := .op (.const 0), bypass := [[.word]] }
             , { kind := .branch .word, bypass := [[.word, .word]] }
             , { kind := .op .add, bypass := [[.word]] }
             , { kind := .op (.const 1), bypass := [[.word, .word]] }
             , { kind := .op .sub, bypass := [[.word]] } ]
    entry := [some ⟨.box 0 0 0, [0]⟩]
    afterBox := [ [some ⟨.box 1 0 0, [0, 1, 0]⟩]
                , [some ⟨.box 2 0 0, [0, 1, 0]⟩, some ⟨.exit 0, [1]⟩]
                , [some ⟨.box 3 0 0, [0, 1]⟩]
                , [some ⟨.box 4 0 0, [1, 0, 2]⟩]
                , [some ⟨.box 1 0 0, [1, 0, 1]⟩] ] }

/-- For the inputs `c` and `b`: `(b + b) * b` when `c` is true, and `(b + b) - b` when it is
not. The two arms of the branch share the addition of box `1`, which has two bypass cases;
the multiplication is after the case `0` and the subtraction is after the case `1`. -/
def sharedAdd : WiringDiagram evmSig :=
  { outerIn := [[.word, .word]], outerOut := [[.word]]
    boxes := [ { kind := .branch .word, bypass := [[.word]] }
             , { kind := .op .add, bypass := [[.word], [.word]] }
             , { kind := .op .mul, bypass := [[]] }
             , { kind := .op .sub, bypass := [[]] } ]
    entry := [some ⟨.box 0 0 0, [1, 0]⟩]
    afterBox := [ [some ⟨.box 1 0 0, [0, 0, 0]⟩, some ⟨.box 1 1 0, [0, 0, 0]⟩]
                , [some ⟨.box 2 0 0, [1, 0]⟩, some ⟨.box 3 0 0, [1, 0]⟩]
                , [some ⟨.exit 0, [0]⟩]
                , [some ⟨.exit 0, [0]⟩] ] }

/-- For the inputs `i` and `v`, with the array of three words from the key `10` and the slot
`0`: the write of `v` at the index `i`, the read of the index `i`, the sum `r` of the word
and the slot, the write of `r` to the slot, and the assertion that `r` is not zero. The output
is `r`. -/
def storeUpdate : WiringDiagram evmSig :=
  { outerIn := [[.word, .word]], outerOut := [[.word]]
    boxes := [ { kind := .op (.astore 10 3), bypass := [[.word]] }
             , { kind := .op (.aload 10 3), bypass := [[]] }
             , { kind := .op (.sload 0), bypass := [[.word]] }
             , { kind := .op .add, bypass := [[]] }
             , { kind := .op (.sstore 0), bypass := [[.word]] }
             , { kind := .op .assertNonZero, bypass := [[.word]] } ]
    entry := [some ⟨.box 0 0 0, [0, 0, 1]⟩]
    afterBox := [ [some ⟨.box 1 0 0, [0]⟩]
                , [some ⟨.box 2 0 0, [0]⟩]
                , [some ⟨.box 3 0 0, [0, 1]⟩]
                , [some ⟨.box 4 0 0, [0, 0]⟩]
                , [some ⟨.box 5 0 0, [0, 0]⟩]
                , [some ⟨.exit 0, [0]⟩] ] }

/-- `addOne` with two sources on the entry route to a box of one value. -/
def wrongSources : WiringDiagram evmSig :=
  { addOne with entry := [some ⟨.box 0 0 0, [0, 0]⟩] }

/-- `addOne` with two outer input cases. -/
def twoInputCases : WiringDiagram evmSig :=
  { addOne with outerIn := [[.word], [.word]], entry := [some ⟨.box 0 0 0, [0]⟩, none] }

/-! ### The lowering -/

/-- The listing of a diagram, and the empty listing for a diagram with no lowering. -/
def listing (w : WiringDiagram evmSig) : List (Point evmTarget EvmLabel) :=
  (lowerDiagram evmOpCode w).getD []

/-- A diagram with a lowering has the listing `listing w`. -/
theorem lowered (w : WiringDiagram evmSig) (h : (lowerDiagram evmOpCode w).isSome = true) :
    lowerDiagram evmOpCode w = some (listing w) := by
  unfold listing
  cases hl : lowerDiagram evmOpCode w with
  | none => rw [hl] at h; cases h
  | some l => rfl

example : (lowerDiagram evmOpCode addOne).isSome = true := by decide +kernel
example : (lowerDiagram evmOpCode sumLoop).isSome = true := by decide +kernel
example : (lowerDiagram evmOpCode sharedAdd).isSome = true := by decide +kernel
example : (lowerDiagram evmOpCode storeUpdate).isSome = true := by decide +kernel

example : (lowerDiagram evmOpCode wrongSources).isSome = false := by decide +kernel
example : (lowerDiagram evmOpCode twoInputCases).isSome = false := by decide +kernel

example : (listing sumLoop).length = 27 := by decide +kernel
example : listingSize (listing sumLoop) = 52 := by decide +kernel

/-- The opcodes of `addOne`: the entry, the two boxes, and the exit, each with its `JUMPDEST`
and a jump to the next one. -/
example : (assemble (listing addOne) : List Opcode) =
    [ pushAddress 4, .jump,
      .jumpdest, .push ⟨0, by decide⟩ 1, pushAddress 11, .jump,
      .jumpdest, .add, pushAddress 17, .jump,
      .jumpdest ] := by decide +kernel

example : encode (assemble (listing addOne)) =
    [ 0x61, 0x00, 0x04, 0x56,
      0x5b, 0x60, 0x01, 0x61, 0x00, 0x0b, 0x56,
      0x5b, 0x01, 0x61, 0x00, 0x11, 0x56,
      0x5b ] := by decide +kernel

/-- The bytes of `sharedAdd`. Each arm of the branch copies `b` two times, pushes the address
of its code after the addition (`0x22` and `0x27`), and jumps to the shared code at `0x1e`:
`ADD`, `SWAP1`, `JUMP`. -/
example : encode (assemble (listing sharedAdd)) =
    [ 0x61, 0x00, 0x04, 0x56,
      0x5b, 0x61, 0x00, 0x13, 0x57,
      0x80, 0x80, 0x61, 0x00, 0x27, 0x91, 0x61, 0x00, 0x1e, 0x56,
      0x5b, 0x80, 0x80, 0x61, 0x00, 0x22, 0x91, 0x61, 0x00, 0x1e, 0x56,
      0x5b, 0x01, 0x90, 0x56,
      0x5b, 0x61, 0x00, 0x2c, 0x56,
      0x5b, 0x61, 0x00, 0x32, 0x56,
      0x5b, 0x02, 0x61, 0x00, 0x38, 0x56,
      0x5b, 0x03, 0x61, 0x00, 0x38, 0x56,
      0x5b ] := by decide +kernel

/-! ### Runs of the machine and of the diagram -/

/-- The code of a diagram with one output word, and a `RETURN` of the word after it. -/
def program (w : WiringDiagram evmSig) : List Opcode :=
  assemble (listing w ++
    Sonatina.EvmLower.plainPoints [.push0, .mstore, .push ⟨0, by decide⟩ 32, .push0, .ret])

/-- The storage with the word `slot` at the key `0` and the words `arr` from the key `10`. -/
def storage (slot : Nat) (arr : List Nat) : Nat → Nat := fun k =>
  if k = 0 then slot else if k < 10 then 0 else (nth? arr (k - 10)).getD 0

/-- The state with the word `slot` at the slot `0` and the words `arr` in each array. -/
def state (slot : Nat) (arr : List Nat) : State EvmPart
  | .slot k => if k = 0 then slot else 0
  | .array _ _ => fun i => (nth? arr i).getD 0
  | .exit => ()

/-- The run of the machine on the program of a diagram, from the argument words as the stack:
the returned words with the storage at the keys `0`, `10`, `11`, and `12`, and `none` for a
revert. -/
def machineRun (w : WiringDiagram evmSig) (fuel cv : Nat) (args : List Nat) (slot : Nat)
    (arr : List Nat) : Option (Option (List Nat × List Nat)) :=
  (Machine.run ⟨cv, 0, fun _ => 0⟩ (program w) fuel ⟨0, args, [], 0, storage slot arr⟩).map
    fun p => p.2.map fun r => (r.1, [r.2 0, r.2 10, r.2 11, r.2 12])

/-- The run of a diagram from the argument words: the output words with the slot `0` and the
three words of the array from the key `10`. -/
def diagramRun (w : WiringDiagram evmSig) (fuel cv : Nat) (args : List Nat) (slot : Nat)
    (arr : List Nat) : Option (List Nat × List Nat) :=
  (WiringDiagram.exec (evmOpSem cv) evmAsBool w fuel 0 (args.map word) (state slot arr)).map
    fun r => (r.2.1.map wordOf,
      [r.2.2.1 (.slot 0), r.2.2.1 (.array 10 3) 0, r.2.2.1 (.array 10 3) 1,
        r.2.2.1 (.array 10 3) 2])

example : diagramRun addOne 10 0 [41] 0 [] = some ([42], [0, 0, 0, 0]) := by decide +kernel
example : machineRun addOne 50 0 [41] 0 [] = some (some ([42], [0, 0, 0, 0])) := by
  decide +kernel

example : diagramRun sumLoop 100 0 [4] 0 [] = some ([10], [0, 0, 0, 0]) := by decide +kernel
example : machineRun sumLoop 400 0 [4] 0 [] = some (some ([10], [0, 0, 0, 0])) := by
  decide +kernel

example : diagramRun sumLoop 100 0 [0] 0 [] = some ([0], [0, 0, 0, 0]) := by decide +kernel
example : machineRun sumLoop 400 0 [0] 0 [] = some (some ([0], [0, 0, 0, 0])) := by
  decide +kernel

example : diagramRun sharedAdd 100 0 [1, 5] 0 [] = some ([50], [0, 0, 0, 0]) := by
  decide +kernel
example : machineRun sharedAdd 400 0 [1, 5] 0 [] = some (some ([50], [0, 0, 0, 0])) := by
  decide +kernel

example : diagramRun sharedAdd 100 0 [0, 5] 0 [] = some ([5], [0, 0, 0, 0]) := by
  decide +kernel
example : machineRun sharedAdd 400 0 [0, 5] 0 [] = some (some ([5], [0, 0, 0, 0])) := by
  decide +kernel

example : diagramRun storeUpdate 100 0 [1, 7] 5 [1, 2, 3] = some ([12], [12, 1, 7, 3]) := by
  decide +kernel
example : machineRun storeUpdate 400 0 [1, 7] 5 [1, 2, 3] =
    some (some ([12], [12, 1, 7, 3])) := by decide +kernel

/-- An index that is not below the length: the run of the diagram stops, and the machine
reverts. -/
example : diagramRun storeUpdate 100 0 [3, 7] 5 [1, 2, 3] = none := by decide +kernel
example : machineRun storeUpdate 400 0 [3, 7] 5 [1, 2, 3] = some none := by decide +kernel

/-- The sum zero: the run of the diagram stops at the assertion, and the machine reverts. -/
example : diagramRun storeUpdate 100 0 [0, 0] 0 [1, 2, 3] = none := by decide +kernel
example : machineRun storeUpdate 400 0 [0, 0] 0 [1, 2, 3] = some none := by decide +kernel

/-- The runs of the machine and of the diagram agree at each argument of a list. -/
def agree (w : WiringDiagram evmSig) (argss : List (List Nat)) : Bool :=
  argss.all fun args =>
    decide (machineRun w 400 0 args 5 [1, 2, 3] = (diagramRun w 100 0 args 5 [1, 2, 3]).map some)

example : agree sumLoop [[0], [1], [2], [3], [5], [7]] = true := by decide +kernel
example : agree sharedAdd [[0, 0], [1, 0], [0, 9], [2, 9], [1, 2 ^ 255]] = true := by
  decide +kernel
example : agree storeUpdate [[0, 1], [1, 2], [2, 3], [2, 2 ^ 256 - 1]] = true := by
  decide +kernel

/-! ### The layout and the theorems -/

/-- The layout of `storeUpdate`: the slot `0`, and the array of three words from the key
`10`. -/
def layout : Layout := ⟨[0], [(10, 3)]⟩

example : layout.ok = true := by decide +kernel
example : layout.coversDiagram storeUpdate = true := by decide +kernel

/-- A slot at a key of an array. -/
example : (⟨[11], [(10, 3)]⟩ : Layout).ok = false := by decide +kernel

/-- Two arrays with a key in common. -/
example : (⟨[], [(10, 3), (12, 2)]⟩ : Layout).ok = false := by decide +kernel

/-- An array that ends after the last key. -/
example : (⟨[], [(2 ^ 256 - 2, 3)]⟩ : Layout).ok = false := by decide +kernel

/-- A layout with no array does not cover `storeUpdate`. -/
example : (⟨[0], []⟩ : Layout).coversDiagram storeUpdate = false := by decide +kernel

/-- A run of `storeUpdate` to its exit is a run of the machine through its code, and the
storage keeps its word at each key that the layout does not own. -/
example {cd : CallData} {inVals outVals : List (Tagged EvmVal)} {s s' : State EvmPart}
    {σ : Nat → Nat} {mem : List Nat} {aw : Nat} (hin : inVals.length = 2)
    (hruns : storeUpdate.Runs (evmOpSem cd.callvalue) evmAsBool 0 inVals s 0 outVals s')
    (hrel : layout.Rel s σ) :
    ∃ mem' aw' σ', layout.Rel s' σ' ∧ (∀ k, ¬ layout.Owns k → σ' k = σ k) ∧
      Machine.Goes cd (assemble (listing storeUpdate)) ⟨0, inVals.map wordOf, mem, aw, σ⟩
        ⟨(assemble (listing storeUpdate)).length, outVals.map wordOf, mem', aw', σ'⟩ := by
  obtain ⟨mem', aw', σ', hrel', hfr, houtLen, _, hgo⟩ :=
    evmLower_runs_assemble (L := layout) (by decide +kernel) (by decide +kernel)
      (lowered storeUpdate (by decide +kernel)) hin (fun _ hj => absurd hj (Nat.not_lt_zero _))
      hruns hrel
  have htakeIn : (inVals.map wordOf).take 2 = inVals.map wordOf :=
    List.take_of_length_le (by rw [List.length_map, hin]; exact Nat.le_refl _)
  have htakeOut : (outVals.map wordOf).take 1 = outVals.map wordOf :=
    List.take_of_length_le (by rw [List.length_map, houtLen]; exact Nat.le_refl _)
  change Machine.Goes cd (assemble (listing storeUpdate))
    ⟨0, (inVals.map wordOf).take 2, mem, aw, σ⟩
    ⟨(assemble (listing storeUpdate)).length, (outVals.map wordOf).take 1, mem', aw', σ'⟩ at hgo
  rw [htakeIn, htakeOut] at hgo
  exact ⟨mem', aw', σ', hrel', hfr, hgo⟩

/-- A run of `storeUpdate` that stops is a run of the machine that ends with a revert. -/
example {cd : CallData} {inVals : List (Tagged EvmVal)} {s : State EvmPart} {σ : Nat → Nat}
    {mem : List Nat} {aw : Nat} (hin : inVals.length = 2)
    (hstops : storeUpdate.Stops (evmOpSem cd.callvalue) evmAsBool 0 inVals s)
    (hrel : layout.Rel s σ) :
    ∃ g, Machine.Ends cd (assemble (listing storeUpdate)) ⟨0, inVals.map wordOf, mem, aw, σ⟩ g
      none := by
  have hend := evmLower_stops_assemble (L := layout) (mem := mem) (aw := aw)
    (by decide +kernel) (by decide +kernel)
    (lowered storeUpdate (by decide +kernel)) hin (fun _ hj => absurd hj (Nat.not_lt_zero _))
    hstops hrel
  have htakeIn : (inVals.map wordOf).take 2 = inVals.map wordOf :=
    List.take_of_length_le (by rw [List.length_map, hin]; exact Nat.le_refl _)
  change ∃ g, Machine.Ends cd (assemble (listing storeUpdate))
    ⟨0, (inVals.map wordOf).take 2, mem, aw, σ⟩ g none at hend
  rwa [htakeIn] at hend

/-- The code of a diagram in a listing with code after it: each label of the diagram is at
its address when the listing binds no label two times. -/
example {post : List (Point evmTarget EvmLabel)} (hpost : binders post = []) :
    LabelsAt (fun ℓ => labelOffset ℓ 0 ([] ++ listing sumLoop ++ post)) [] (listing sumLoop) :=
  labelsAt_labelOffset (lowerDiagram_nodup_around (lowered sumLoop (by decide +kernel))
    (by rw [hpost]; exact List.nodup_nil) (by rw [hpost]; exact fun _ h => nomatch h))

/-- The relation of a layout at the state of a storage of `Sonatina.MiniStele`: the storage of
the machine has the word of each slot at its key and the words of each array from its base. -/
example (L : Layout) (store : MiniStele.Store) (σ : Nat → Nat) :
    L.Rel (MiniStele.stateOf store) σ ↔
      (∀ k ∈ L.slots, store.slot k = σ k) ∧
        ∀ p ∈ L.arrays, ∀ i, i < p.2 → store.arr p.1 p.2 i = σ (p.1 + i) :=
  Iff.rfl

/-! ### Axiom audit -/

/-! #### `Sonatina.EvmTarget` -/

/-- info: 'Sonatina.Entry' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry

/-- info: 'Sonatina.instDecidableEqEntry' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instDecidableEqEntry

/-- info: 'Sonatina.EvmJump' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmJump

/-- info: 'Sonatina.swapTop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.swapTop

/-- info: 'Sonatina.Entry.words' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.words

/-- info: 'Sonatina.Entry.popWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.popWord

/-- info: 'Sonatina.Entry.next' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.next

/-- info: 'Sonatina.Entry.unary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.unary

/-- info: 'Sonatina.Entry.binary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.binary

/-- info: 'Sonatina.Entry.takeTwo' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.takeTwo

/-- info: 'Sonatina.Entry.endTwo' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.endTwo

/-- info: 'Sonatina.Entry.takeAny' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.takeAny

/-- info: 'Sonatina.Entry.jumpOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.jumpOn

/-- info: 'Sonatina.Entry.dupAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.dupAt

/-- info: 'Sonatina.Entry.swapAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.swapAt

/-- info: 'Sonatina.evmPlainPost' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmPlainPost

/-- info: 'Sonatina.evmJumpPost' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmJumpPost

/-- info: 'Sonatina.EvmJump.size' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmJump.size

/-- info: 'Sonatina.pushAddress' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pushAddress

/-- info: 'Sonatina.EvmJump.out' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmJump.out

/-- info: 'Sonatina.evmTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmTarget

/-- info: 'Sonatina.instDecidableEqEntryEvmTarget' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instDecidableEqEntryEvmTarget

/-- info: 'Sonatina.LabelsAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.LabelsAt

/-! #### `Sonatina.EvmProgram` -/

/-- info: 'Sonatina.CodeAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.CodeAt

/-- info: 'Sonatina.Machine.Goes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Machine.Goes

/-- info: 'Sonatina.gather' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.gather

/-- info: 'Sonatina.rotateOnce' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.rotateOnce

/-- info: 'Sonatina.dupOpcode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.dupOpcode

/-- info: 'Sonatina.swapOpcode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.swapOpcode

/-- info: 'Sonatina.maxNat' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.maxNat

/-- info: 'Sonatina.stepSym' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.stepSym

/-- info: 'Sonatina.runSym' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.runSym

/-- info: 'Sonatina.nextDepth' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.nextDepth

/-- info: 'Sonatina.peakSym' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.peakSym

/-- info: 'Sonatina.synthShuffle' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.synthShuffle

/-- info: 'Sonatina.shuffle' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.shuffle

/-! #### `Sonatina.EvmLower` -/

/-- info: 'Sonatina.BlockKey' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.BlockKey

/-- info: 'Sonatina.instDecidableEqBlockKey' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instDecidableEqBlockKey

/-- info: 'Sonatina.EvmLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLabel

/-- info: 'Sonatina.BlockKey.isOuter' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.BlockKey.isOuter

/-- info: 'Sonatina.OpCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpCode

/-- info: 'Sonatina.EvmLower.plainPoints' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.plainPoints

/-- info: 'Sonatina.EvmLower.concatCases' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.concatCases

/-- info: 'Sonatina.EvmLower.distinct' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.distinct

/-- info: 'Sonatina.EvmLower.minNat' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.minNat

/-- info: 'Sonatina.EvmLower.windowOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.windowOf

/-- info: 'Sonatina.EvmLower.outerStk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.outerStk

/-- info: 'Sonatina.EvmLower.bypassOnStack' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.bypassOnStack

/-- info: 'Sonatina.EvmLower.boxMaxLive' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.boxMaxLive

/-- info: 'Sonatina.EvmLower.diagramMaxLive' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.diagramMaxLive

/-- info: 'Sonatina.EvmLower.diagramSpillSlots' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.diagramSpillSlots

/-- info: 'Sonatina.EvmLower.boxLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.boxLabel

/-- info: 'Sonatina.EvmLower.sharedLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.sharedLabel

/-- info: 'Sonatina.EvmLower.afterLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.afterLabel

/-- info: 'Sonatina.EvmLower.takenLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.takenLabel

/-- info: 'Sonatina.EvmLower.Landing' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.Landing

/-- info: 'Sonatina.EvmLower.exitLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.exitLabel

/-- info: 'Sonatina.EvmLower.boxLanding' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.boxLanding

/-- info: 'Sonatina.EvmLower.landing' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.landing

/-- info: 'Sonatina.EvmLower.Landing.order' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.Landing.order

/-- info: 'Sonatina.EvmLower.swapUnder' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.swapUnder

/-- info: 'Sonatina.EvmLower.Landing.jump' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.Landing.jump

/-- info: 'Sonatina.EvmLower.stackIndex' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.stackIndex

/-- info: 'Sonatina.EvmLower.transfer' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.transfer

/-- info: 'Sonatina.EvmLower.transferAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.transferAt

/-- info: 'Sonatina.EvmLower.opBoxCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.opBoxCode

/-- info: 'Sonatina.EvmLower.afterCase' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.afterCase

/-- info: 'Sonatina.EvmLower.returnCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.returnCode

/-- info: 'Sonatina.EvmLower.sharedBoxCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.sharedBoxCode

/-- info: 'Sonatina.EvmLower.branchCase' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.branchCase

/-- info: 'Sonatina.EvmLower.lowerBox' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.lowerBox

/-- info: 'Sonatina.EvmLower.returnsDistinct' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.returnsDistinct

/-- info: 'Sonatina.EvmLower.listingOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.listingOk

/-- info: 'Sonatina.lowerDiagram' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram

/-- info: 'Sonatina.byteWidth' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.byteWidth

/-- info: 'Sonatina.pushWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pushWord

/-- info: 'Sonatina.boundTest' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.boundTest

/-- info: 'Sonatina.evmOpCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmOpCode

/-! #### `Sonatina.EvmPlacement` -/

/-- info: 'Sonatina.pcAfter' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pcAfter

/-- info: 'Sonatina.Placed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Placed

/-! #### `Sonatina.EvmLowerSound` -/

/-- info: 'Sonatina.PointsAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PointsAt

/-- info: 'Sonatina.OpCode.Sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpCode.Sound

/-- info: 'Sonatina.landingStack' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.landingStack

/-- info: 'Sonatina.jumpStack' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.jumpStack

/-- info: 'Sonatina.landingSpill' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.landingSpill

/-- info: 'Sonatina.Sim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Sim

/-- info: 'Sonatina.BoxesAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.BoxesAt

/-! #### `Sonatina.EvmLayout` and `Sonatina.EvmOpCodeSound` -/

/-- info: 'Sonatina.Layout' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout

/-- info: 'Sonatina.Layout.apart' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.apart

/-- info: 'Sonatina.Layout.pairwiseApart' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.pairwiseApart

/-- info: 'Sonatina.Layout.regions' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.regions

/-- info: 'Sonatina.Layout.ok' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.ok

/-- info: 'Sonatina.Layout.covers' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.covers

/-- info: 'Sonatina.Layout.coversKind' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.coversKind

/-- info: 'Sonatina.Layout.coversDiagram' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.coversDiagram

/-- info: 'Sonatina.Layout.Rel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.Rel

/-- info: 'Sonatina.Layout.Owns' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.Owns

/-- info: 'Sonatina.Layout.Framed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.Framed

/-! #### The theorems of the lowering -/

/-- info: 'Sonatina.shuffle_stackRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.shuffle_stackRun

/-- info: 'Sonatina.lowerDiagram_typedForm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_typedForm

/-- info: 'Sonatina.lowerDiagram_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_goes

/-- info: 'Sonatina.lowerDiagram_goes_stop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_goes_stop

/-- info: 'Sonatina.lowerDiagram_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_runs

/-- info: 'Sonatina.lowerDiagram_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.lowerDiagram_stops

/-- info: 'Sonatina.evmOpCode_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmOpCode_sound

/-- info: 'Sonatina.evmLower_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.evmLower_runs

/-- info: 'Sonatina.evmLower_stops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.evmLower_stops

end Sonatina.Checks.EvmLower
