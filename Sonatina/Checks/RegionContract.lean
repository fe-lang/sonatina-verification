import Sonatina.RegionContract
import Sonatina.EvmOpCodeSound
import Sonatina.KernelCompare

/-!
# Checks of `ControlRun`, `RegionRun`, `RegionContract`, and 3-Layer `VerifiedImpl.trans`

1. Symbolic `.refl` checks of `Region.lowerRegionVerified` and `Region.lowerThenShare`
   implementations, and of the `Region.runAt1ToFree` bridge on an arbitrary symbolic input.
2. Full 3-layer `VerifiedImpl.trans` composition:
   `Region.lowerRegionVerified.trans (WiringDiagram.shareVerified.trans EvmLower.evmLowerVerified)`
   on `sumLoopRegion` (a Layer 1 `.theta`-loop RVSDG computing `sum(4) = 10`), eliminating
   `FreeDep` and `Region.Matches` in the kernel (`kernel_rfl`), with a negative `#guard_msgs`
   check confirming kernel rejection of `[11]`.
3. Zero-axiom `#guard_msgs in #print axioms` audit for `ControlRun`, `RegionRun`, and
   `RegionContract`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.RegionContract

open Prelude Prelude.Container Sonatina Sonatina.WiringDiagram EvmLower
open scoped Prelude

/-! ### 1. Symbolic checks of implementations and `Free` bridge -/

set_option smartUnfolding false in
example {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
    [DecidableEq Eff] {CVal CSt : Type}
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → CVal} {Rel : State Part → CSt → Type}
    {Q : WiringDiagram.RunCall S Val Part CSt → Type}
    (cfg : LowerCfg S) (fuel : Nat) (harity : sem.OutArity)
    (a : Region.RunCall S Val Part CSt) :
    (Region.lowerRegionVerified (sem := sem) (asBool := asBool) (enc := enc) (Rel := Rel) (Q := Q)
      cfg fuel harity).impl a ≡
      Region.callLoweredDiagram a (Region.lowerRegion cfg fuel [] a.region) :=
  Identity.refl

set_option smartUnfolding false in
example {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
    [DecidableEq Ty] [DecidableEq Eff] [DecidableEq S.Op] {CVal CSt : Type}
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → CVal} {Rel : State Part → CSt → Type}
    {Q : WiringDiagram.RunCall S Val Part CSt → Type}
    (cfg : LowerCfg S) (lowerFuel shareFuel : Nat) (harity : sem.OutArity)
    (a : Region.RunCall S Val Part CSt) :
    (Region.lowerThenShare (sem := sem) (asBool := asBool) (enc := enc) (Rel := Rel) (Q := Q)
      cfg lowerFuel shareFuel harity).impl a ≡
      Free.subst
        (WiringDiagram.shareVerified (sem := sem) (asBool := asBool) (enc := enc) (Rel := Rel) (Q := Q)
          shareFuel).impl
        (Region.lowerRegionImpl (CVal := CVal) cfg lowerFuel a) :=
  Identity.refl

/-- One-node addition region for checking `Region.runAt1ToFree` on arbitrary symbolic words. -/
private def addOneRegion : Region evmSig :=
  .mk [.word, .word] [] [.op .add [.arg 0, .arg 1] []] [.res 0 0] []

private def addOneRun (cv x y : Nat) (s : State EvmPart) :
    Region.RunAtT (evmOpSem cv) evmAsBool (fun r => List.range r.nodes.length) 1
      addOneRegion [word x, word y] s (.inr ([word ((x + y) % wordMod)], s)) :=
  .ok (.cons Identity.refl (.opOk Identity.refl Identity.refl) .nil) Identity.refl

set_option smartUnfolding false in
example (cv x y : Nat) (s : State EvmPart) :
    Region.runAt1ToFree (addOneRun cv x y s) ≡ Identity.refl :=
  Identity.refl

/-! ### 2. Full 3-layer end-to-end check on `sumLoopRegion` -/

/-- Layer 1 RVSDG body of `sumLoopRegion`: takes `(n, acc)` and returns `(n - 1, n - 1, n + acc)`. -/
def sumLoopBody : Region evmSig :=
  .mk [.word, .word] []
    [ .op .add [.arg 0, .arg 1] []
    , .op (.const 1) [] []
    , .op .sub [.arg 0, .res 1 0] [] ]
    [.res 2 0, .res 2 0, .res 0 0]
    []

/-- Layer 1 RVSDG with a `.theta` loop computing `n + (n - 1) + ... + 1` (for `n ≥ 1`). -/
def sumLoopRegion : Region evmSig :=
  .mk [.word] []
    [ .op (.const 0) [] []
    , .theta [.arg 0, .res 0 0] [] sumLoopBody ]
    [.res 1 1]
    []

private def slCfg : LowerCfg evmSig := ⟨.word, fun r => List.range r.nodes.length⟩

/-- Lowered Layer 2 wiring diagram of `sumLoopRegion`. -/
private def slDiag : WiringDiagram evmSig :=
  { outerIn := [[.word]]
    outerOut := [[.word]]
    boxes := [ { kind := .op (.const 0), bypass := [[.word]] }
             , { kind := .op .add, bypass := [[.word]] }
             , { kind := .op (.const 1), bypass := [[.word, .word]] }
             , { kind := .op .sub, bypass := [[.word]] }
             , { kind := .branch .word, bypass := [[.word, .word]] } ]
    entry := [some ⟨.box 0 0 0, [0]⟩]
    afterBox := [ [some ⟨.box 1 0 0, [0, 0, 1]⟩]
                , [some ⟨.box 2 0 0, [0, 1]⟩]
                , [some ⟨.box 3 0 0, [1, 0, 2]⟩]
                , [some ⟨.box 4 0 0, [1, 0, 1]⟩]
                , [some ⟨.box 1 0 0, [0, 0, 1]⟩, some ⟨.exit 0, [1]⟩] ] }

private theorem slRegLowered : Region.lowerRegion slCfg 3 [] sumLoopRegion = some slDiag := by
  kernel_rfl

@[irreducible] private def slSharedDiag : WiringDiagram evmSig := slDiag

private theorem slSharedEq : WiringDiagram.share 4 slDiag = slSharedDiag := by
  unfold slSharedDiag
  kernel_rfl

private theorem slCodeLowers : (lowerDiagram evmOpCode slDiag).isSome = true := by
  decide +kernel
private def slListing : List (Point evmTarget EvmLabel) :=
  (lowerDiagram evmOpCode slDiag).get slCodeLowers
private theorem slCodeLowered : lowerDiagram evmOpCode slDiag = some slListing :=
  Option.eq_some_of_isSome slCodeLowers

private theorem slTypedSome :
    (Bytecode.ofListing Prod.snd (Entry.words 1) (Entry.words 1) slListing).isSome = true := by
  decide +kernel
@[irreducible] private def slTyped : (K : Intf EvmLabel) ×
    Bytecode evmTarget Prod.snd (Entry.words 1) (Entry.words 1) K :=
  (Bytecode.ofListing Prod.snd (Entry.words 1) (Entry.words 1) slListing).get slTypedSome
@[irreducible] private def slCode :
    Bytecode evmTarget Prod.snd (Entry.words 1) (Entry.words 1) slTyped.1 := slTyped.2
private theorem slClosed : slTyped.1.imp = [] := by decide +kernel
private def slAddr (ℓ : EvmLabel) : Nat := labelOffset ℓ 0 slListing
private theorem slBound : ∀ ℓ ∈ binders slListing, slAddr ℓ < 2 ^ 16 := by decide +kernel
private theorem slInj :
    ∀ ℓ ∈ binders slListing, ∀ ℓ' ∈ binders slListing, slAddr ℓ' = slAddr ℓ → ℓ' = ℓ := by
  decide +kernel

private def emptyLayout : Layout := ⟨[], []⟩
private theorem slCovers : emptyLayout.coversDiagram slDiag = true := by decide +kernel

private def emptyState : State EvmPart
  | .slot _ => 0
  | .array _ _ => fun _ => 0
  | .exit => ()

private def emptyHolds : Layout.Holds emptyLayout emptyState PRSA.unit :=
  { left := PRSA.unit, right := PRSA.unit, sep := PRSA.idLeft PRSA.unit,
    px := fun _ => Identity.refl, qx := fun _ => Identity.refl }

private def emptyFramed : emptyLayout.Framed (fun h => h ≡ PRSA.unit) emptyState PRSA.unit :=
  { left := PRSA.unit, right := PRSA.unit, sep := PRSA.idLeft PRSA.unit,
    px := emptyHolds, qx := Identity.refl }

private def zeroCD : CallData := ⟨0, 0, fun _ => 0⟩

private def slForm : TypedForm evmOpCode slDiag where
  listing := slListing
  lowers := Identity.ofEq slCodeLowered
  intf := slTyped.1
  code := slCode
  typed := by kernel_rfl

/-- Composed 3-layer EVM compiler pipeline via `VerifiedImpl.trans`:
Layer 1 (`Region`) → Layer 2 (`WiringDiagram`) → Layer 2 (`share`) → Layer 3 (`Bytecode`). -/
def evmRegionPipeline (cfg : LowerCfg evmSig) (lowerFuel shareFuel : Nat)
    (L : Layout) (F MemF : Heap Nat Nat → Type) (mh₀ : Heap Nat Nat)
    (addr : EvmLabel → Nat) (cd : CallData) :
    VerifiedImpl
      (Region.runSpec (evmOpSem cd.callvalue) evmAsBool cfg.pick wordOf (L.Framed F)
        (Region.LowerCond cfg lowerFuel
          (fun a => LowerCond evmOpCode (evmOpSem cd.callvalue) wordOf (L.Framed F) MemF mh₀
            addr cd (a.mapDiagram (WiringDiagram.share shareFuel)))))
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  (Region.lowerRegionVerified cfg lowerFuel (EvmLower.evmOpSem_outArity cd.callvalue)).trans
    (evmShareThenLower shareFuel L F MemF mh₀ addr cd)

private def runVerifiedFree {addr : EvmLabel → Nat} {cd : CallData}
    {Post : Halt ⊕ (List Nat × Heap Nat Nat) → Type} :
    {t : Free EvmRuns (Halt ⊕ (List Nat × Heap Nat Nat))} →
      FreeDep (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) Post t →
      (res : Halt ⊕ (List Nat × Heap Nat Nat)) × Post res
  | .pure res, .pure p => ⟨res, p⟩
  | .request _ _, .request pre next => runVerifiedFree (next pre.1 Identity.refl)

private def extractRegionMatch {e : Region.RunEnd EvmVal EvmPart}
    {y : Halt ⊕ (List Nat × Heap Nat Nat)}
    (m : Region.Matches wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit)) e y) :
    Option (List Nat × Option Nat) :=
  match e, m with
  | .inl _, _ => none
  | .inr _, ⟨_, _, framed⟩ =>
      match y with
      | .inl _ => none
      | .inr (st, _) => some (st, framed.right 0)

private def slCall (n : Nat) : Region.RunCall evmSig EvmVal EvmPart (Heap Nat Nat) :=
  ⟨sumLoopRegion, [word n], emptyState, PRSA.unit⟩

private def slDiagramCond (n : Nat) :
    LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
      (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD
      ⟨slDiag, 0, [word n], emptyState, PRSA.unit⟩ where
  form := slForm
  closed := slClosed
  bound := slBound
  inj := slInj
  opsSound := evmOpCode_sound_boxes (L := emptyLayout) (F := fun h => h ≡ PRSA.unit) rfl slCovers zeroCD
  inCaseZero := Identity.refl
  argCount := rfl
  initSpill := []
  initSpillLen := rfl
  memPre := emptySpillStar PRSA.unit

private theorem slShareSelf : WiringDiagram.share 4 slDiag = slDiag := by
  have h := slSharedEq
  unfold slSharedDiag at h
  exact h

private def slCond (n : Nat) :
    Region.LowerCond slCfg 3
      (fun a => LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
        (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD (a.mapDiagram (WiringDiagram.share 4)))
      (slCall n) where
  diagram := slDiag
  lowers := Identity.ofEq slRegLowered
  argLen := Identity.refl
  diagramCond :=
    Identity.transport
      (fun w => LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
        (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD ⟨w, 0, [word n], emptyState, PRSA.unit⟩)
      (Identity.ofEq slShareSelf.symm)
      (slDiagramCond n)

/-- Executes `sumLoopRegion` at Layer 1, threads the witness through `evmRegionPipeline`,
eliminates `FreeDep` and `Region.Matches`, and extracts the resulting EVM stack and frame cell. -/
def sl3LayerCheck (n : Nat) : Option (Option (List Nat × Option Nat)) :=
  (Region.runnerAtT (evmOpSem 0) evmAsBool slCfg.pick 10 3 sumLoopRegion [word n] emptyState).map fun found =>
    let pre : Region.RunPre (evmOpSem 0) evmAsBool slCfg.pick
        (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
        (Region.LowerCond slCfg 3
          (fun a => LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
            (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD (a.mapDiagram (WiringDiagram.share 4))))
        (slCall n) :=
      ⟨found.1, ⟨3, found.2⟩, emptyFramed, slCond n⟩
    let ev := (evmRegionPipeline slCfg 3 4 emptyLayout (fun h => h ≡ PRSA.unit)
      (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD).verification (slCall n) pre
    let out := runVerifiedFree ev
    extractRegionMatch out.2

set_option smartUnfolding false in
example : sl3LayerCheck 4 ≡ some (some ([10], none)) := by kernel_rfl

/--
error: (kernel) declaration type mismatch, 'Sonatina.Checks.RegionContract._example' has type
  Identity (sl3LayerCheck 4) (sl3LayerCheck 4)
but it is expected to have type
  Identity (sl3LayerCheck 4) (some (some ([11], none)))
-/
#guard_msgs in
set_option smartUnfolding false in
example : sl3LayerCheck 4 ≡ some (some ([11], none)) := by kernel_rfl

/-! ### 3. Zero-axiom audit -/

/-- info: 'Sonatina.mapMEqMapMOpt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.mapMEqMapMOpt

/-- info: 'Sonatina.pullPortsAppend' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pullPortsAppend

/-- info: 'Sonatina.pullPortsCompose' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pullPortsCompose

/-- info: 'Sonatina.pullPortsRange' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pullPortsRange

/-- info: 'Sonatina.pullPortsPrefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pullPortsPrefix

/-- info: 'Sonatina.pullPortsShift' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.pullPortsShift

/-- info: 'Sonatina.WiringDiagram.wireRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.wireRun

/-- info: 'Sonatina.WiringDiagram.opBoxRunOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.opBoxRunOk

/-- info: 'Sonatina.WiringDiagram.opBoxRunStop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.opBoxRunStop

/-- info: 'Sonatina.WiringDiagram.branchRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.branchRun

/-- info: 'Sonatina.WiringDiagram.mapExitsRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.mapExitsRun

/-- info: 'Sonatina.WiringDiagram.seqRunPass' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.seqRunPass

/-- info: 'Sonatina.WiringDiagram.seqRunStop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.seqRunStop

/-- info: 'Sonatina.WiringDiagram.seqRunExit' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.seqRunExit

/-- info: 'Sonatina.WiringDiagram.iterateRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.iterateRun

/-- info: 'Sonatina.WiringDiagram.condRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.condRun

/-- info: 'Sonatina.Region.lowerNodeRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerNodeRun

/-- info: 'Sonatina.Region.lowerNodesRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerNodesRun

/-- info: 'Sonatina.Region.lowerRegionSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerRegionSpec

/-- info: 'Sonatina.Region.lowerRegionRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerRegionRun

/-- info: 'Sonatina.Region.runnerAtT' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.runnerAtT

/-- info: 'Sonatina.Region.nodesRunAt0ToFree' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.nodesRunAt0ToFree

/-- info: 'Sonatina.Region.runAt1ToFree' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.runAt1ToFree

/-- info: 'Sonatina.Region.runSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.runSpec

/-- info: 'Sonatina.Region.lowerRegionImpl' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerRegionImpl

/-- info: 'Sonatina.Region.lowerRegionVerified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerRegionVerified

/-- info: 'Sonatina.Region.lowerThenShare' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerThenShare

/-- info: 'Sonatina.Checks.RegionContract.evmRegionPipeline' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.RegionContract.evmRegionPipeline

/-- info: 'Sonatina.Checks.RegionContract.sl3LayerCheck' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.RegionContract.sl3LayerCheck

end Sonatina.Checks.RegionContract
