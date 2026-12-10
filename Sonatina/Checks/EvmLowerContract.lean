import Sonatina.EvmOpCodeSound
import Sonatina.KernelCompare

/-!
# Checks of `EvmLowerContract` and `shareVerified.trans evmLowerVerified`

Kernel-checked witness elimination and `#print axioms` guards for `EvmLowerContract` and
`EvmOpCodeSound`:

1. Symbolic `.refl` check that `(evmShareThenLower fuel …).impl a` is definitionally
   `(lowerImpl … (a.mapDiagram (share fuel))).bind Free.pure`.
2. Execution of `evmLowerVerified` and `evmShareThenLower 4` on `sumLoop` (`n = 4`, 19 diagram
   steps, eliminating `FreeDep` and `Matches` in the kernel), with a negative `#guard_msgs`
   check confirming kernel rejection of a wrong output stack.
3. Execution of `evmShareThenLower 4` on `twoAdds` (where `share 4` merges two addition boxes
   from 3 boxes to 2 boxes before lowering), on both branches.
4. Zero-axiom `#guard_msgs in #print axioms` guards for `EvmLowerContract` and `EvmOpCodeSound`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmLowerContract

open EvmLower Prelude Prelude.Container
open scoped Prelude
open WiringDiagram (RunCall RunPre Matches End share)

/-! ### 1. Symbolic check of the composed implementation -/

example (fuel : Nat) (L : Layout) (F MemF : Heap Nat Nat → Type) (mh₀ : Heap Nat Nat)
    (addr : EvmLabel → Nat) (cd : CallData)
    (a : RunCall evmSig EvmVal EvmPart (Heap Nat Nat)) :
    (evmShareThenLower fuel L F MemF mh₀ addr cd).impl a ≡
      (lowerImpl evmOpCode wordOf mh₀ (a.mapDiagram (share fuel))).bind Free.pure :=
  .refl

/-! ### 2. Shared helpers for concrete contract checks -/

/-- Eliminates a `FreeDep` proof for a single-request bytecode call (`Bytecode.runSpec`),
extracting the concrete call response and applying the postcondition to `.refl`. -/
private def runVerifiedFree {addr : EvmLabel → Nat} {cd : CallData}
    {Post : Halt ⊕ (Nat × List Nat × Heap Nat Nat) → Type} :
    {t : Free EvmRuns (Halt ⊕ (Nat × List Nat × Heap Nat Nat))} →
      FreeDep (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) Post t →
      (res : Halt ⊕ (Nat × List Nat × Heap Nat Nat)) × Post res
  | .pure res, .pure p => ⟨res, p⟩
  | .request _ _, .request pre next => runVerifiedFree (next pre.1 .refl)

private def emptyLayout : Layout := ⟨[], []⟩

private def emptyState : State EvmPart
  | .slot _ => 0
  | .array _ _ => fun _ => 0
  | .exit => ()

private def emptyHolds : Layout.Holds emptyLayout emptyState PRSA.unit :=
  { left := PRSA.unit
    right := PRSA.unit
    sep := PRSA.idLeft PRSA.unit
    px := fun _ => .refl
    qx := fun _ => .refl }

private def emptyFramed : emptyLayout.Framed (fun h => h ≡ PRSA.unit) emptyState PRSA.unit :=
  { left := PRSA.unit
    right := PRSA.unit
    sep := PRSA.idLeft PRSA.unit
    px := emptyHolds
    qx := .refl }

private def zeroCD : CallData := ⟨0, 0, fun _ => 0⟩

private def extractMatch {e : End EvmVal EvmPart} {y : Halt ⊕ (Nat × List Nat × Heap Nat Nat)}
    (m : Matches wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit)) e y) :
    Option (Nat × List Nat × Option Nat) :=
  match e, m with
  | .inl _, _ => none
  | .inr _, ⟨_, _, framed⟩ =>
    match y with
    | .inl _ => none
    | .inr (k, st, _) => some (k, st, framed.right 0)

/-! ### 3. `sumLoop`: `evmLowerVerified` and `evmShareThenLower` -/

private def sumLoop : WiringDiagram evmSig :=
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

private theorem sumLoopSharedEq : share 4 sumLoop = sumLoop := by kernel_rfl

private theorem slLowers : (lowerDiagram evmOpCode sumLoop).isSome = true := by decide +kernel
private def slListing : List (Point evmTarget EvmLabel) :=
  (lowerDiagram evmOpCode sumLoop).get slLowers
private theorem slLowered : lowerDiagram evmOpCode sumLoop = some slListing :=
  Option.eq_some_of_isSome slLowers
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
private theorem slCovers : emptyLayout.coversDiagram sumLoop = true := by decide +kernel

private def slForm : TypedForm evmOpCode sumLoop where
  listing := slListing
  lowers := Identity.ofEq slLowered
  intf := slTyped.1
  code := slCode
  typed := by kernel_rfl

private def slCall (n : Nat) : RunCall evmSig EvmVal EvmPart (Heap Nat Nat) :=
  ⟨sumLoop, 0, [word n], emptyState, PRSA.unit⟩

private def slCond (n : Nat) :
    LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
      (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD (slCall n) where
  form := slForm
  closed := slClosed
  bound := slBound
  inj := slInj
  opsSound := evmOpCode_sound_boxes (L := emptyLayout) (F := fun h => h ≡ PRSA.unit) rfl slCovers zeroCD
  inCaseZero := .refl
  argCount := rfl
  initSpill := []
  initSpillLen := rfl
  memPre := emptySpillStar PRSA.unit

private def slSharedCond (n : Nat) :
    LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
      (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD ((slCall n).mapDiagram (share 4)) :=
  Identity.transport
    (fun w => LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
      (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD ⟨w, 0, [word n], emptyState, PRSA.unit⟩)
    (Identity.ofEq sumLoopSharedEq.symm)
    (slCond n)

def slVerifiedCheck (n : Nat) : Option (Option (Nat × List Nat × Option Nat)) :=
  (WiringDiagram.runner (evmOpSem 0) evmAsBool sumLoop 40
    ⟨.box 0 0 0, [word n], emptyState⟩).map fun found =>
    let pre : RunPre (evmOpSem 0) evmAsBool (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
        (LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
          (fun h => h ≡ PRSA.unit) PRSA.unit slAddr zeroCD)
        (slCall n) :=
      ⟨⟨.box 0 0 0, [word n], emptyState⟩, .refl, found.1, found.2, emptyFramed, slCond n⟩
    let ev := (evmLowerVerified emptyLayout (fun h => h ≡ PRSA.unit) (fun h => h ≡ PRSA.unit)
      PRSA.unit slAddr zeroCD).verification (slCall n) pre
    let out := runVerifiedFree ev
    extractMatch out.2

def slShareThenLowerCheck (n : Nat) : Option (Option (Nat × List Nat × Option Nat)) :=
  (WiringDiagram.runner (evmOpSem 0) evmAsBool sumLoop 40
    ⟨.box 0 0 0, [word n], emptyState⟩).map fun found =>
    let pre : RunPre (evmOpSem 0) evmAsBool (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
        (fun a => LowerCond evmOpCode (evmOpSem 0) wordOf
          (emptyLayout.Framed (fun h => h ≡ PRSA.unit)) (fun h => h ≡ PRSA.unit) PRSA.unit
          slAddr zeroCD (a.mapDiagram (share 4)))
        (slCall n) :=
      ⟨⟨.box 0 0 0, [word n], emptyState⟩, .refl, found.1, found.2, emptyFramed, slSharedCond n⟩
    let ev := (evmShareThenLower 4 emptyLayout (fun h => h ≡ PRSA.unit) (fun h => h ≡ PRSA.unit)
      PRSA.unit slAddr zeroCD).verification (slCall n) pre
    let out := runVerifiedFree ev
    extractMatch out.2

set_option smartUnfolding false in
example : slVerifiedCheck 4 ≡ some (some (0, [10], none)) := by kernel_rfl

set_option smartUnfolding false in
example : slShareThenLowerCheck 4 ≡ some (some (0, [10], none)) := by kernel_rfl

/--
error: (kernel) declaration type mismatch, 'Sonatina.Checks.EvmLowerContract._example' has type
  Identity (slShareThenLowerCheck 4) (slShareThenLowerCheck 4)
but it is expected to have type
  Identity (slShareThenLowerCheck 4) (some (some (0, [11], none)))
-/
#guard_msgs in
set_option smartUnfolding false in
example : slShareThenLowerCheck 4 ≡ some (some (0, [11], none)) := by kernel_rfl

/-! ### 4. `twoAdds`: non-trivial `share 4` merging two addition boxes, then lowering -/

private def twoAdds : WiringDiagram evmSig :=
  { outerIn := [[.word, .word, .word]], outerOut := [[.word]]
    boxes := [ { kind := .branch .word, bypass := [[.word, .word]] }
             , { kind := .op .add, bypass := [[]] }
             , { kind := .op .add, bypass := [[]] } ]
    entry := [some ⟨.box 0 0 0, [1, 2, 0]⟩]
    afterBox := [ [some ⟨.box 1 0 0, [0, 1]⟩, some ⟨.box 2 0 0, [0, 1]⟩]
                , [some ⟨.exit 0, [0]⟩]
                , [some ⟨.exit 0, [0]⟩] ] }

private def twoAddsShared : WiringDiagram evmSig := share 4 twoAdds

example : twoAddsShared.boxes.length = 2 := by decide +kernel

private theorem taLowers : (lowerDiagram evmOpCode twoAddsShared).isSome = true := by decide +kernel
private def taListing : List (Point evmTarget EvmLabel) :=
  (lowerDiagram evmOpCode twoAddsShared).get taLowers
private theorem taLowered : lowerDiagram evmOpCode twoAddsShared = some taListing :=
  Option.eq_some_of_isSome taLowers
private theorem taTypedSome :
    (Bytecode.ofListing Prod.snd (Entry.words 3) (Entry.words 1) taListing).isSome = true := by
  decide +kernel
@[irreducible] private def taTyped : (K : Intf EvmLabel) ×
    Bytecode evmTarget Prod.snd (Entry.words 3) (Entry.words 1) K :=
  (Bytecode.ofListing Prod.snd (Entry.words 3) (Entry.words 1) taListing).get taTypedSome
@[irreducible] private def taCode :
    Bytecode evmTarget Prod.snd (Entry.words 3) (Entry.words 1) taTyped.1 := taTyped.2
private theorem taClosed : taTyped.1.imp = [] := by decide +kernel
private def taAddr (ℓ : EvmLabel) : Nat := labelOffset ℓ 0 taListing
private theorem taBound : ∀ ℓ ∈ binders taListing, taAddr ℓ < 2 ^ 16 := by decide +kernel
private theorem taInj :
    ∀ ℓ ∈ binders taListing, ∀ ℓ' ∈ binders taListing, taAddr ℓ' = taAddr ℓ → ℓ' = ℓ := by
  decide +kernel
private theorem taCovers : emptyLayout.coversDiagram twoAddsShared = true := by decide +kernel

private def taForm : TypedForm evmOpCode twoAddsShared where
  listing := taListing
  lowers := Identity.ofEq taLowered
  intf := taTyped.1
  code := taCode
  typed := by kernel_rfl

private def taCall (flag a b : Nat) : RunCall evmSig EvmVal EvmPart (Heap Nat Nat) :=
  ⟨twoAdds, 0, [word flag, word a, word b], emptyState, PRSA.unit⟩

private def taSharedCond (flag a b : Nat) :
    LowerCond evmOpCode (evmOpSem 0) wordOf (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
      (fun h => h ≡ PRSA.unit) PRSA.unit taAddr zeroCD ((taCall flag a b).mapDiagram (share 4)) where
  form := taForm
  closed := taClosed
  bound := taBound
  inj := taInj
  opsSound := evmOpCode_sound_boxes (L := emptyLayout) (F := fun h => h ≡ PRSA.unit) rfl taCovers zeroCD
  inCaseZero := .refl
  argCount := rfl
  initSpill := []
  initSpillLen := rfl
  memPre := emptySpillStar PRSA.unit

def taShareThenLowerCheck (flag a b : Nat) : Option (Option (Nat × List Nat × Option Nat)) :=
  (WiringDiagram.runner (evmOpSem 0) evmAsBool twoAdds 10
    ⟨.box 0 0 0, [word a, word b, word flag], emptyState⟩).map fun found =>
    let pre : RunPre (evmOpSem 0) evmAsBool (emptyLayout.Framed (fun h => h ≡ PRSA.unit))
        (fun c => LowerCond evmOpCode (evmOpSem 0) wordOf
          (emptyLayout.Framed (fun h => h ≡ PRSA.unit)) (fun h => h ≡ PRSA.unit) PRSA.unit
          taAddr zeroCD (c.mapDiagram (share 4)))
        (taCall flag a b) :=
      ⟨⟨.box 0 0 0, [word a, word b, word flag], emptyState⟩, .refl, found.1, found.2, emptyFramed,
        taSharedCond flag a b⟩
    let ev := (evmShareThenLower 4 emptyLayout (fun h => h ≡ PRSA.unit) (fun h => h ≡ PRSA.unit)
      PRSA.unit taAddr zeroCD).verification (taCall flag a b) pre
    let out := runVerifiedFree ev
    extractMatch out.2

set_option smartUnfolding false in
example : taShareThenLowerCheck 0 5 7 ≡ some (some (0, [12], none)) := by kernel_rfl

set_option smartUnfolding false in
example : taShareThenLowerCheck 1 5 7 ≡ some (some (0, [12], none)) := by kernel_rfl

/-! ### 5. Axiom guards -/

/-- info: 'Sonatina.EvmLower.decode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.decode

/-- info: 'Sonatina.EvmLower.initState' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.initState

/-- info: 'Sonatina.EvmLower.emptySpillStar' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.emptySpillStar

/-- info: 'Sonatina.EvmLower.lowerImpl' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.lowerImpl

/-- info: 'Sonatina.EvmLower.lowerVerified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.lowerVerified

/-- info: 'Sonatina.EvmLower.LowerCond' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.LowerCond

/-- info: 'Sonatina.EvmLower.lowerDiagramVerified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.lowerDiagramVerified

/-- info: 'Sonatina.EvmLower.shareThenLower' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.shareThenLower

/-- info: 'Sonatina.EvmLower.shareThenLowerImpl' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.shareThenLowerImpl

/-- info: 'Sonatina.evmOpCode_sound_boxes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmOpCode_sound_boxes

/-- info: 'Sonatina.evmAsBool_wordOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmAsBool_wordOf

/-- info: 'Sonatina.EvmLower.evmOpSem_outArity' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.evmOpSem_outArity

/-- info: 'Sonatina.EvmLower.evmLowerVerified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.evmLowerVerified

/-- info: 'Sonatina.EvmLower.evmShareThenLower' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.evmShareThenLower

/-- info: 'Sonatina.Checks.EvmLowerContract.slVerifiedCheck' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerContract.slVerifiedCheck

/-- info: 'Sonatina.Checks.EvmLowerContract.slShareThenLowerCheck' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerContract.slShareThenLowerCheck

/-- info: 'Sonatina.Checks.EvmLowerContract.taShareThenLowerCheck' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerContract.taShareThenLowerCheck

end Sonatina.Checks.EvmLowerContract
