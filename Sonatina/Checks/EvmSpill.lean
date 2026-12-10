import Sonatina.EvmSpill
import Sonatina.EvmOpCodeSound
import Sonatina.EvmFunction
import Sonatina.KernelCompare

/-!
# Checks of spill-slot synthesis, `MemStackRun`, framed memory transfers, and >16-variable shared code

1. Zero-opcode fast case on a 17-variable identity transfer (`K = 10, nStk = 12, nMem = 5`).
2. Constructive `kernel_rfl` elimination of `spillShuffleRun` on a 20-variable cyclic spill
   permutation with stack-to-spill, spill-to-stack, duplication, drops, and 8 symbolic scratch
   slots (confirming staging slots eliminate cyclic overwrite hazards), plus a negative kernel
   check rejecting a wrong spill ordering.
3. Direct spill growth (`nMem = 2 → 6`, `K = 12`).
4. Constructive `kernel_rfl` elimination of `PointsAt.goes_spillShuffle` through an actual typed
   `Bytecode` over `MemCells 0 spill ∗ (· ≡ MemCells.tailFrom 4)` with symbolic words and
   symbolic storage `sh`, verifying both `MemCells.readPrefix` and frame preservation at slot `4`.
5. Negative checks on `stepMemSym` (unaligned address, out-of-bounds slot `≥ K`, reading an
   uninitialized `none` scratch slot).
6. End-to-end >16-variable `Para_×` shared-box diagram (`wideSharedDiagram`, 18 inputs, shared
   `.op .add` box with two distinct spilled bypass cases of 15 and 16 words): constructive
   `evmLowerVerified` elimination via `kernel_rfl` on both branches (with a negative kernel check)
   and `compileDiagram` execution on `Machine.run` returning stack-resident and spilled words.
7. Zero-axiom `#guard_msgs in #print axioms` audit across `Sonatina.EvmProgram` spill additions,
   `Sonatina.EvmSpill`, and the shared-box check.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmSpill

open Prelude Prelude.Container ListNat
open scoped Prelude

/-! ### 1. Identity transfer (`17` variables) -/

private def deepCode : List Opcode :=
  (spillShuffle 10 12 5 [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] [12, 13, 14, 15, 16]).getD []

example : deepCode = [] := by decide +kernel

/-! ### 2. 20-variable cyclic spill permutation and cross-moves -/

private def cycDstStk : List Nat := [19, 18, 0, 19, 12, 5, 11, 17, 3, 14, 1, 16]
private def cycDstMem : List Nat := [13, 12, 19, 0, 16, 15, 14, 18]
private def cycCode : List Opcode :=
  (spillShuffle 16 12 8 cycDstStk cycDstMem).getD []
private theorem cycValid : spillShuffle 16 12 8 cycDstStk cycDstMem = some cycCode := by
  decide +kernel

def cycSpillCheck (cd : CallData)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) :
    Nat × List Nat :=
  let srcAll := [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11,
                 v12, v13, v14, v15, v16, v17, v18, v19]
  let spill0 := [v12, v13, v14, v15, v16, v17, v18, v19, s0, s1, s2, s3, s4, s5, s6, s7]
  let res := spillShuffleRun (cd := cd) (K := 16) (nStk := 12) (nMem := 8)
    (srcAll := srcAll) (spill := spill0) cycValid
    (show 12 + 8 ≤ 20 by decide) rfl .refl
  (res.2.2.2.length, res.1.take 8)

set_option smartUnfolding false in
example (cd : CallData)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : Nat)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Nat) :
    (cycSpillCheck cd v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
      s0 s1 s2 s3 s4 s5 s6 s7).2 ≡ [v13, v12, v19, v0, v16, v15, v14, v18] := by
  kernel_rfl

private def cycConcrete : List Nat :=
  (cycSpillCheck ⟨0, 0, fun _ => 0⟩ 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19
    90 91 92 93 94 95 96 97).2

set_option smartUnfolding false in
example : cycConcrete ≡ [13, 12, 19, 0, 16, 15, 14, 18] := by kernel_rfl

/--
error: (kernel) declaration type mismatch, 'Sonatina.Checks.EvmSpill._example' has type
  Identity cycConcrete cycConcrete
but it is expected to have type
  Identity cycConcrete [12, 13, 19, 0, 16, 15, 14, 18]
-/
#guard_msgs in
set_option smartUnfolding false in
example : cycConcrete ≡ [12, 13, 19, 0, 16, 15, 14, 18] := by kernel_rfl

/-! ### 3. Direct spill growth (`nMem = 2 → 6`, `K = 12`) -/

private def growDstStk : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13]
private def growDstMem : List Nat := [12, 11, 10, 9, 8, 13]
private def growCode : List Opcode :=
  (spillShuffle 12 12 2 growDstStk growDstMem).getD []

example : spillShuffle 12 12 2 growDstStk growDstMem = some growCode := by decide +kernel

/-! ### 4. Typed bytecode execution through `PointsAt.goes_spillShuffle` -/

private def miniDstStk : List Nat := [3, 0]
private def miniDstMem : List Nat := [2, 1]
private def miniCode : List Opcode := (spillShuffle 4 2 2 miniDstStk miniDstMem).getD []
private theorem miniValid : spillShuffle 4 2 2 miniDstStk miniDstMem = some miniCode := by
  decide +kernel
private def miniListing : List (Point evmTarget EvmLabel) := EvmLower.plainPoints miniCode
private theorem miniTypedSome :
    (Bytecode.ofListing Prod.snd (Entry.words 2) (Entry.words 2) miniListing).isSome = true := by
  decide +kernel
@[irreducible] private def miniTyped : (K : Intf EvmLabel) ×
    Bytecode evmTarget Prod.snd (Entry.words 2) (Entry.words 2) K :=
  (Bytecode.ofListing Prod.snd (Entry.words 2) (Entry.words 2) miniListing).get miniTypedSome
@[irreducible] private def miniB :
    Bytecode evmTarget Prod.snd (Entry.words 2) (Entry.words 2) miniTyped.1 := miniTyped.2
private theorem miniListingEq : miniB.listing = miniListing := by kernel_rfl

def miniBytecodeCheck (cd : CallData) (v0 v1 v2 v3 : Nat) (sh : Heap Nat Nat) :
    Option (List Nat) × Option Nat :=
  let srcAll := [v0, v1, v2, v3]
  let h0 : PRSA.Star (MemCells 0 [0, 0, 0, 0]) (fun h => h ≡ MemCells.tailFrom 4)
      (fun _ => some 0) := MemCells.ofZeroTotal 4
  let hInit := MemCells.writePrefix [v2, v3] 0 (spill := [0, 0, 0, 0])
    (show 0 + 2 ≤ 4 by decide) h0
  have hP : PointsAt miniB.listing [] (EvmLower.plainPoints miniCode ++ []) :=
    ⟨[], miniListingEq.trans (appendNil _).toEq.symm⟩
  let g := hP.goes_spillShuffle (addr := fun _ => 0) (cd := cd) (sh := sh)
    (srcAll := srcAll) (spill := MemCells.setFrom [0, 0, 0, 0] 0 [v2, v3])
    miniValid (show 2 + 2 ≤ 4 by decide) rfl .refl hInit
  (EvmState.memReadSlice g.2.1 0 2, g.2.2.2.2.1.right 4)

set_option smartUnfolding false in
example (cd : CallData) (v0 v1 v2 v3 : Nat) (sh : Heap Nat Nat) :
    miniBytecodeCheck cd v0 v1 v2 v3 sh ≡ (some [v2, v1], some 0) := by
  kernel_rfl

/-! ### 5. Negative checks on `stepMemSym` -/

example : stepMemSym 4 .mload ([.lit 1, .src 0], initSymMem 4 2 2) = none := by decide +kernel
example : stepMemSym 4 .mload ([.lit 128, .src 0], initSymMem 4 2 2) = none := by decide +kernel
example : stepMemSym 4 .mload ([.lit 64, .src 0], initSymMem 4 2 2) = none := by decide +kernel
example : stepMemSym 4 .mstore ([.lit 128, .src 0], initSymMem 4 2 2) = none := by decide +kernel

/-! ### 6. >16-variable `Para_×` shared-box diagram (`evmLowerVerified` and `compileDiagram`) -/

open EvmLower WiringDiagram

/-- An 18-variable diagram with a branch feeding a shared `.op .add` box through two spilled
bypass cases of `15` words each (`diagramMaxLive = 18`, `diagramSpillSlots = 12`). Input `0` is
the branch flag; inputs `1..17` are words `x₁..x₁₇`.
- True branch (`flag ≠ 0`): shared case 0 computes `x₁ + x₁₇` with `x₁₂..x₁₇` kept in spill slots
  `0..5` and exits with `[x₁ + x₁₇, x₁, …, x₉, x₁ + x₁₇, x₁₂, x₁₂, x₁₃, x₁₄, x₁₅, x₁₆, x₁₇]`.
- False branch (`flag = 0`): shared case 1 swaps `x₁₂ ↔ x₁₇` across spill slots `0` and `5` while
  computing `x₁₆ + x₁₇`, exiting with `[x₁₆ + x₁₇, x₁, …, x₉, x₁₆ + x₁₇, x₁₇, x₁₇, x₁₃, …, x₁₆, x₁₂]`. -/
def wideSharedDiagram : WiringDiagram evmSig :=
  { outerIn := [List.replicate 18 .word]
    outerOut := [List.replicate 18 .word]
    boxes := [ { kind := .branch .word, bypass := [List.replicate 17 .word] }
             , { kind := .op .add, bypass := [List.replicate 15 .word, List.replicate 15 .word] } ]
    entry := [some ⟨.box 0 0 0, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 0]⟩]
    afterBox :=
      [ [ some ⟨.box 1 0 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 15, 16, 0, 16]⟩
        , some ⟨.box 1 1 0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 16, 12, 13, 14, 15, 11, 15, 16]⟩ ]
      , [ some ⟨.exit 0, [15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 9, 10, 11, 12, 13, 14]⟩
        , some ⟨.exit 0, [15, 0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 9, 9, 10, 11, 12, 13, 14]⟩ ] ] }

example : diagramMaxLive wideSharedDiagram = 18 := by decide +kernel
example : diagramSpillSlots wideSharedDiagram = 12 := by decide +kernel

@[irreducible] private def wsDiag : WiringDiagram evmSig := wideSharedDiagram

private theorem wsLowers : (lowerDiagram evmOpCode wsDiag).isSome = true := by
  decide +kernel
@[irreducible] private def wsListing : List (Point evmTarget EvmLabel) :=
  (lowerDiagram evmOpCode wsDiag).get wsLowers
private theorem wsLowered : lowerDiagram evmOpCode wsDiag = some wsListing := by
  kernel_rfl
private abbrev wsIn := Entry.words (outerStk (diagramSpillSlots wsDiag) (wsDiag.outerIn.portCount 0))
private abbrev wsOut := Entry.words (outerStk (diagramSpillSlots wsDiag) (wsDiag.outerOut.portCount 0))
private theorem wsTypedSome :
    (Bytecode.ofListing Prod.snd wsIn wsOut wsListing).isSome = true := by
  decide +kernel
@[irreducible] private def wsTyped : (K : Intf EvmLabel) ×
    Bytecode evmTarget Prod.snd wsIn wsOut K :=
  (Bytecode.ofListing Prod.snd wsIn wsOut wsListing).get wsTypedSome
@[irreducible] private def wsCode :
    Bytecode evmTarget Prod.snd wsIn wsOut wsTyped.1 := wsTyped.2
private theorem wsClosed : wsTyped.1.imp = [] := by decide +kernel
private def wsAddr (ℓ : EvmLabel) : Nat := labelOffset ℓ 0 wsListing
private theorem wsBound : ∀ ℓ ∈ binders wsListing, wsAddr ℓ < 2 ^ 16 := by decide +kernel
private theorem wsInj :
    ∀ ℓ ∈ binders wsListing, ∀ ℓ' ∈ binders wsListing, wsAddr ℓ' = wsAddr ℓ → ℓ' = ℓ := by
  decide +kernel
private def wsLayout : Layout := ⟨[], []⟩
private theorem wsCovers : wsLayout.coversDiagram wsDiag = true := by decide +kernel
private def wsState : State EvmPart
  | .slot _ => 0
  | .array _ _ => fun _ => 0
  | .exit => ()
private def wsHolds : Layout.Holds wsLayout wsState PRSA.unit :=
  { left := PRSA.unit, right := PRSA.unit, sep := PRSA.idLeft PRSA.unit
    px := fun _ => .refl, qx := fun _ => .refl }
private def wsFramed : wsLayout.Framed (fun h => h ≡ PRSA.unit) wsState PRSA.unit :=
  { left := PRSA.unit, right := PRSA.unit, sep := PRSA.idLeft PRSA.unit
    px := wsHolds, qx := .refl }
private def wsCD : CallData := ⟨0, 0, fun _ => 0⟩

private def wsForm : TypedForm evmOpCode wsDiag where
  listing := wsListing
  lowers := Identity.ofEq wsLowered
  intf := wsTyped.1
  code := wsCode
  typed := by kernel_rfl

private def wsArgs (flag : Nat) : List (Tagged EvmVal) :=
  ([flag, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170]).map word

private def wsCall (flag : Nat) : RunCall evmSig EvmVal EvmPart (Heap Nat Nat) :=
  ⟨wsDiag, 0, wsArgs flag, wsState, PRSA.unit⟩

private def wsCond (flag : Nat) :
    LowerCond evmOpCode (evmOpSem 0) wordOf (wsLayout.Framed (fun h => h ≡ PRSA.unit))
      (fun h => h ≡ MemCells.tailFrom 12) (fun _ => some 0) wsAddr wsCD (wsCall flag) where
  form := wsForm
  closed := wsClosed
  bound := wsBound
  inj := wsInj
  opsSound := evmOpCode_sound_boxes (L := wsLayout) (F := fun h => h ≡ PRSA.unit) rfl wsCovers wsCD
  inCaseZero := .refl
  argCount := by kernel_rfl
  initSpill := List.replicate 12 0
  initSpillLen := by kernel_rfl
  memPre := MemCells.ofZeroTotal 12

private def runWsFree
    {Post : Halt ⊕ (Nat × List Nat × Heap Nat Nat) → Type} :
    {t : Free EvmRuns (Halt ⊕ (Nat × List Nat × Heap Nat Nat))} →
      FreeDep (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) wsAddr
        (evmSemantics wsCD)) Post t →
      (res : Halt ⊕ (Nat × List Nat × Heap Nat Nat)) × Post res
  | .pure res, .pure p => ⟨res, p⟩
  | .request _ _, .request pre next => runWsFree (next pre.1 .refl)

private def wsEntryCfg (flag : Nat) : WiringDiagram.Config EvmVal EvmPart :=
  ⟨.box 0 0 0, ([10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170, flag]).map word,
    wsState⟩

private def wsEntryEq (flag : Nat) :
    WiringDiagram.entryConfig wsDiag 0 (wsArgs flag) wsState ≡ some (wsEntryCfg flag) := by
  kernel_rfl

def wsVerifiedCheck (flag : Nat) : Option (List Nat) :=
  (WiringDiagram.runner (evmOpSem 0) evmAsBool wsDiag 10 (wsEntryCfg flag)).map fun found =>
    let pre : RunPre (evmOpSem 0) evmAsBool (wsLayout.Framed (fun h => h ≡ PRSA.unit))
        (LowerCond evmOpCode (evmOpSem 0) wordOf (wsLayout.Framed (fun h => h ≡ PRSA.unit))
          (fun h => h ≡ MemCells.tailFrom 12) (fun _ => some 0) wsAddr wsCD)
        (wsCall flag) :=
      ⟨wsEntryCfg flag, wsEntryEq flag, found.1, found.2, wsFramed, wsCond flag⟩
    let ev := (evmLowerVerified wsLayout (fun h => h ≡ PRSA.unit)
      (fun h => h ≡ MemCells.tailFrom 12) (fun _ => some 0) wsAddr wsCD).verification
      (wsCall flag) pre
    let out := runWsFree ev
    match out.1 with
    | .inl _ => []
    | .inr (_, words, _) => words

set_option smartUnfolding false in
example : wsVerifiedCheck 1 ≡
    some [180, 10, 20, 30, 40, 50, 60, 70, 80, 90, 180, 120, 120, 130, 140, 150, 160, 170] := by
  kernel_rfl

set_option smartUnfolding false in
example : wsVerifiedCheck 0 ≡
    some [330, 10, 20, 30, 40, 50, 60, 70, 80, 90, 330, 170, 170, 130, 140, 150, 160, 120] := by
  kernel_rfl

/--
error: (kernel) declaration type mismatch, 'Sonatina.Checks.EvmSpill._example' has type
  Identity (wsVerifiedCheck 1) (wsVerifiedCheck 1)
but it is expected to have type
  Identity (wsVerifiedCheck 1) (some [330, 10, 20, 30, 40, 50, 60, 70, 80, 90, 330, 170, 170, 130, 140, 150, 160, 120])
-/
#guard_msgs in
set_option smartUnfolding false in
example : wsVerifiedCheck 1 ≡
    some [330, 10, 20, 30, 40, 50, 60, 70, 80, 90, 330, 170, 170, 130, 140, 150, 160, 120] := by
  kernel_rfl

private def wsCallData (flag : Nat) : CallData :=
  let args := [flag, 10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160, 170]
  { callvalue := 0, size := 4 + 32 * 18
    word := fun a => if 4 ≤ a ∧ (a - 4) % 32 = 0 then nthD args ((a - 4) / 32) 0 else 0 }

/-- `compileDiagram` compiles `wideSharedDiagram` returning stack-resident (`0`) and spilled
(`12`, `17`) outputs, matching `wideSharedDiagram` on both branches. -/
example :
    (compileDiagram evmOpCode 18 0 [0, 12, 17] wsDiag).map (fun code =>
      [ (Machine.run (wsCallData 1) code 400 ⟨0, [], [], 0, fun _ => 0⟩).map (fun p => p.2.map Prod.fst)
      , (Machine.run (wsCallData 0) code 400 ⟨0, [], [], 0, fun _ => 0⟩).map (fun p => p.2.map Prod.fst) ]) =
    some [some (some [180, 120, 170]), some (some [330, 170, 120])] := by
  decide +kernel

/-! ### 7. Zero-axiom audit -/

/-- info: 'Sonatina.SymWord' does not depend on any axioms -/
#guard_msgs in #print axioms SymWord

/-- info: 'Sonatina.SymWord.eval' does not depend on any axioms -/
#guard_msgs in #print axioms SymWord.eval

/-- info: 'Sonatina.exchangeList' does not depend on any axioms -/
#guard_msgs in #print axioms exchangeList

/-- info: 'Sonatina.stepMemSym' does not depend on any axioms -/
#guard_msgs in #print axioms stepMemSym

/-- info: 'Sonatina.runMemSym' does not depend on any axioms -/
#guard_msgs in #print axioms runMemSym

/-- info: 'Sonatina.nextMemDepth' does not depend on any axioms -/
#guard_msgs in #print axioms nextMemDepth

/-- info: 'Sonatina.peakMemSym' does not depend on any axioms -/
#guard_msgs in #print axioms peakMemSym

/-- info: 'Sonatina.initSymStk' does not depend on any axioms -/
#guard_msgs in #print axioms initSymStk

/-- info: 'Sonatina.initSymMem' does not depend on any axioms -/
#guard_msgs in #print axioms initSymMem

/-- info: 'Sonatina.synthSpillShuffle' does not depend on any axioms -/
#guard_msgs in #print axioms synthSpillShuffle

/-- info: 'Sonatina.spillShuffle' does not depend on any axioms -/
#guard_msgs in #print axioms spillShuffle

/-- info: 'Sonatina.MemCells.loadFramed' does not depend on any axioms -/
#guard_msgs in #print axioms MemCells.loadFramed

/-- info: 'Sonatina.MemCells.storeFramed' does not depend on any axioms -/
#guard_msgs in #print axioms MemCells.storeFramed

/-- info: 'Sonatina.mloadStep_memCells' does not depend on any axioms -/
#guard_msgs in #print axioms mloadStep_memCells

/-- info: 'Sonatina.mstoreStep_memCells' does not depend on any axioms -/
#guard_msgs in #print axioms mstoreStep_memCells

/-- info: 'Sonatina.MemCells.ofTotal' does not depend on any axioms -/
#guard_msgs in #print axioms MemCells.ofTotal

/-- info: 'Sonatina.MemCells.readPrefix' does not depend on any axioms -/
#guard_msgs in #print axioms MemCells.readPrefix

/-- info: 'Sonatina.MemCells.writePrefix' does not depend on any axioms -/
#guard_msgs in #print axioms MemCells.writePrefix

/-- info: 'Sonatina.MemCells.setFrom_take_zero' does not depend on any axioms -/
#guard_msgs in #print axioms MemCells.setFrom_take_zero

/-- info: 'Sonatina.MemCells.memTotal_read' does not depend on any axioms -/
#guard_msgs in #print axioms MemCells.memTotal_read

/-- info: 'Sonatina.MemStackRun' does not depend on any axioms -/
#guard_msgs in #print axioms MemStackRun

/-- info: 'Sonatina.PointsAt.goes_memStackRun' does not depend on any axioms -/
#guard_msgs in #print axioms PointsAt.goes_memStackRun

/-- info: 'Sonatina.MemMatches' does not depend on any axioms -/
#guard_msgs in #print axioms MemMatches

/-- info: 'Sonatina.runMemSymRun' does not depend on any axioms -/
#guard_msgs in #print axioms runMemSymRun

/-- info: 'Sonatina.spillShuffleRun' does not depend on any axioms -/
#guard_msgs in #print axioms spillShuffleRun

/-- info: 'Sonatina.PointsAt.goes_spillShuffle' does not depend on any axioms -/
#guard_msgs in #print axioms PointsAt.goes_spillShuffle

/-- info: 'Sonatina.Checks.EvmSpill.cycSpillCheck' does not depend on any axioms -/
#guard_msgs in #print axioms cycSpillCheck

/-- info: 'Sonatina.Checks.EvmSpill.miniBytecodeCheck' does not depend on any axioms -/
#guard_msgs in #print axioms miniBytecodeCheck

/-- info: 'Sonatina.Checks.EvmSpill.wideSharedDiagram' does not depend on any axioms -/
#guard_msgs in #print axioms wideSharedDiagram

/-- info: 'Sonatina.Checks.EvmSpill.wsVerifiedCheck' does not depend on any axioms -/
#guard_msgs in #print axioms wsVerifiedCheck

end Sonatina.Checks.EvmSpill
