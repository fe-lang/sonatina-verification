import Sonatina.DiagramContract
import Sonatina.BytecodeContract
import Sonatina.KernelCompare
import Sonatina.Checks.EvmLower

/-!
# Checks of the runs of wiring diagrams

The search for a run of the diagram `sumLoop` of `Sonatina.Checks.EvmLower` from its first
configuration finds a run through the four rounds of its loop. The kernel computes the exit, the
output words, and the number of steps of the run that the search finds.

The passes of `Sonatina.Sharing` give a run of their result for a run of a diagram. The kernel
computes the boxes of the run that `unpeelRun` gives for the run of `sumLoop`, and the boxes of
the run that `shareRun` gives for a run of a diagram with two boxes of the same content.

The composite of two verified passes makes one call, on the diagram of the two passes, at each
call. The contract of the passes has an instance on the values and the states of the diagram
semantics, and an instance on each type of concrete values and concrete states.

The last section is the axiom audit of `Sonatina.LoopSimulation`, `Sonatina.DiagramRun`,
`Sonatina.SharingRun`, `Sonatina.DiagramContract`, `Sonatina.BytecodeContract`, and this module.
The theorems that relate the runs to the trajectories of `Sonatina.Trajectory` are in `Prop`
and have the axioms that their guards list.
-/

set_option autoImplicit false

namespace Sonatina.Checks.DiagramRun

open Prelude
open scoped Prelude
open Sonatina.WiringDiagram (Config End Run entryConfig runner shareRun unpeelRun)
open Sonatina.Checks.EvmLower (sumLoop state)

/-! ### The run of a diagram with a loop -/

/-- The exit, the output words, and the number of steps of the run of `sumLoop` on the input
`n` that the search with at most `bound` steps finds from the first configuration. A run that
an operation stops has its stop in place of the exit and the output words. -/
def sumLoopRun (bound n : Nat) : Option ((Halt ⊕ (Nat × List Nat)) × Nat) :=
  (entryConfig sumLoop 0 [word n] (state 0 [])).bind fun c =>
    (runner (evmOpSem 0) evmAsBool sumLoop bound c).map fun found =>
      (Sum.map id (fun out => (out.1, out.2.1.map wordOf)) found.1, found.2.length)

/-- The run of `sumLoop` on the input `4` has `19` steps, and it ends at the exit `0` with the
output word `10`. -/
example : sumLoopRun 40 4 ≡ some (.inr (0, [10]), 19) := by kernel_rfl

/-- A search with at most `18` steps finds no run of `sumLoop` on the input `4`. -/
example : sumLoopRun 18 4 ≡ none := by kernel_rfl

/-! ### The runs of the passes -/

/-- The box of a destination at a box, as a list. -/
def destBox : Dest → List Nat
  | .exit _ => []
  | .box i _ _ => [i]

/-- The boxes of the steps of a run, in the order of the run. -/
def boxesOf {sem : OpSem evmSig EvmVal EvmPart} {asBool : Tagged EvmVal → Option Bool}
    {w : WiringDiagram evmSig} :
    {c : Config EvmVal EvmPart} → {e : End EvmVal EvmPart} → Run sem asBool w c e → List Nat :=
  Loop.elim (R := fun _ _ => List Nat) (fun c _ _ => destBox c.dest)
    (fun c _ _ _ rest => destBox c.dest ++ rest)

/-- A value of an option with the identity of the option and the value. -/
def withSome {α : Type} : (o : Option α) → Option ((a : α) × (o ≡ some a))
  | none => none
  | some a => some ⟨a, .refl⟩

/-- The loop of `sumLoop`: the boxes after the box `0`. -/
def inLoop : Nat → Bool := fun i => Nat.ble 1 i

/-- The boxes of the run of `sumLoop` on the input `n` that the search finds, and the boxes of
the run of the diagram with the first round of the loop outside the loop that `unpeelRun` gives
for it. -/
def unpeeledRun (bound n : Nat) : Option (List Nat × List Nat) :=
  (withSome (entryConfig sumLoop 0 [word n] (state 0 []))).bind fun first =>
    (runner (evmOpSem 0) evmAsBool sumLoop bound first.1).map fun found =>
      (boxesOf found.2, boxesOf (unpeelRun inLoop sumLoop first.2 found.2).2.2)

/-- The diagram with the first round of the loop of `sumLoop` outside the loop has a second copy
of the four boxes of the loop. -/
example : (WiringDiagram.unpeel inLoop sumLoop).boxes.length ≡ 9 := by kernel_rfl

/-- The run of `sumLoop` on the input `4` has the first round of the loop at the boxes `1` to
`4` of the diagram with the second copy, and each later round at the boxes `5` to `8`. -/
example : unpeeledRun 40 4 ≡
    some ([0, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 1, 2, 3, 4, 1],
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 5, 6, 7, 8, 5, 6, 7, 8, 5]) := by kernel_rfl

/-- The sum of two words after a branch on a third word, with one addition box for each case of
the branch. The two addition boxes have the same content and the same routes. -/
def twoAdds : WiringDiagram evmSig :=
  { outerIn := [[.word, .word, .word]], outerOut := [[.word]]
    boxes := [ { kind := .branch .word, bypass := [[.word, .word]] }
             , { kind := .op .add, bypass := [[]] }
             , { kind := .op .add, bypass := [[]] } ]
    entry := [some ⟨.box 0 0 0, [1, 2, 0]⟩]
    afterBox := [ [some ⟨.box 1 0 0, [0, 1]⟩, some ⟨.box 2 0 0, [0, 1]⟩]
                , [some ⟨.exit 0, [0]⟩]
                , [some ⟨.exit 0, [0]⟩] ] }

/-- The boxes of the run of `twoAdds` on the input words `ns` that the search finds, and the
boxes of the run of the diagram with shared boxes that `shareRun` gives for it. -/
def sharedRun (bound : Nat) (ns : List Nat) : Option (List Nat × List Nat) :=
  (withSome (entryConfig twoAdds 0 (ns.map word) (state 0 []))).bind fun first =>
    (runner (evmOpSem 0) evmAsBool twoAdds bound first.1).map fun found =>
      (boxesOf found.2, boxesOf (shareRun 4 twoAdds first.2 found.2).2.2)

/-- The diagram with shared boxes has one addition box. -/
example : (WiringDiagram.share 4 twoAdds).boxes.length ≡ 2 := by kernel_rfl

/-- The run of `twoAdds` at the addition box `2` is a run at the addition box `1` of the diagram
with shared boxes. -/
example : sharedRun 10 [0, 5, 7] ≡ some ([0, 2], [0, 1]) := by kernel_rfl

/-- The run of `twoAdds` at the addition box `1` is a run at the same box of the diagram with
shared boxes. -/
example : sharedRun 10 [1, 5, 7] ≡ some ([0, 1], [0, 1]) := by kernel_rfl

/-! ### The contract of the passes -/

section Contract

open Prelude.Container
open Sonatina.WiringDiagram (RunCall RunInterface runSpec share unpeel unroll2 shareThenUnpeel
  unroll2Verified)

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
  {CVal CSt : Type} [DecidableEq Eff] [DecidableEq Ty] [DecidableEq S.Op]

/-- The implementation of the two passes makes one call, on the diagram of the two passes. -/
example (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (enc : Tagged Val → CVal)
    (Rel : State Part → CSt → Type) (Q : (RunInterface S Val Part CVal CSt).Shape → Type)
    (fuel : Nat) (inLoop : Nat → Bool) (a : RunCall S Val Part CSt) :
    (shareThenUnpeel (sem := sem) (asBool := asBool) (enc := enc) (Rel := Rel) (Q := Q) fuel
      inLoop).impl a ≡
      Free.call (C := RunInterface S Val Part CVal CSt)
        (a.mapDiagram fun w => unpeel inLoop (share fuel w)) :=
  .refl

/-- The contract on the values and the states of the diagram semantics: the encoding is the
identity, and the concrete state is the state. -/
example (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (Q : (RunInterface S Val Part (Tagged Val) (State Part)).Shape → Type) (fuel : Nat)
    (inLoop : Nat → Bool) :
    VerifiedImpl
      (runSpec sem asBool id (fun s h => h ≡ s)
        (fun a => Q (a.mapDiagram fun w => unpeel inLoop (share fuel w))))
      (runSpec sem asBool id (fun s h => h ≡ s) Q) :=
  shareThenUnpeel fuel inLoop

/-- The contract on each type of concrete values and of concrete states, with each encoding and
each relation of the states. -/
example (CVal CSt : Type) (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (enc : Tagged Val → CVal) (Rel : State Part → CSt → Type)
    (Q : (RunInterface S Val Part CVal CSt).Shape → Type) (inLoop : Nat → Bool) :
    VerifiedImpl (runSpec sem asBool enc Rel (fun a => Q (a.mapDiagram (unroll2 inLoop))))
      (runSpec sem asBool enc Rel Q) :=
  unroll2Verified inLoop

end Contract

end Sonatina.Checks.DiagramRun

/-! ### Axiom audit -/

/-- info: 'Sonatina.Loop.afterSteps' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Loop.afterSteps

/-- info: 'Sonatina.StepSim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.StepSim

/-- info: 'Sonatina.StepSim.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.StepSim.run

/-- info: 'Sonatina.StepSim.steps' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.StepSim.steps

/-- info: 'Sonatina.StepSim.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.StepSim.refl

/-- info: 'Sonatina.StepSim.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.StepSim.trans

/-- info: 'Sonatina.WiringDiagram.End' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.End

/-- info: 'Sonatina.WiringDiagram.BoxEnd' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.BoxEnd

/-- info: 'Sonatina.WiringDiagram.routeConfig' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeConfig

/-- info: 'Sonatina.WiringDiagram.entryConfig' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.entryConfig

/-- info: 'Sonatina.WiringDiagram.follow' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.follow

/-- info: 'Sonatina.WiringDiagram.branchStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.branchStep

/-- info: 'Sonatina.WiringDiagram.kindStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.kindStep

/-- info: 'Sonatina.WiringDiagram.boxStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.boxStep

/-- info: 'Sonatina.WiringDiagram.step' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.step

/-- info: 'Sonatina.WiringDiagram.Stepped' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.Stepped

/-- info: 'Sonatina.WiringDiagram.Run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.Run

/-- info: 'Sonatina.WiringDiagram.runnerStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.runnerStep

/-- info: 'Sonatina.WiringDiagram.runner' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.runner

/-- info: 'Sonatina.WiringDiagram.stopNotFault' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.stopNotFault

/-- info: 'Sonatina.WiringDiagram.mapInrNotInl' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.mapInrNotInl

/-- info: 'Sonatina.WiringDiagram.followNotFault' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.followNotFault

/-- info: 'Sonatina.WiringDiagram.stepNotFault' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.stepNotFault

/-- info: 'Sonatina.WiringDiagram.runNotFault' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.runNotFault

/-- info: 'Sonatina.WiringDiagram.routeConfig_eq_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeConfig_eq_some

/-- info: 'Sonatina.WiringDiagram.entryConfig_eq_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.entryConfig_eq_some

/-- info: 'Sonatina.WiringDiagram.follow_eq_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.follow_eq_some

/-- info: 'Sonatina.WiringDiagram.kindStep_eq_some_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.kindStep_eq_some_none

/-- info: 'Sonatina.WiringDiagram.kindStep_eq_some_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.kindStep_eq_some_some

/-- info: 'Sonatina.WiringDiagram.step_box_eq_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.step_box_eq_some

/-- info: 'Sonatina.WiringDiagram.getElem?_nthD_nil' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.getElem?_nthD_nil

/-- info: 'Sonatina.WiringDiagram.step_eq_inr_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.step_eq_inr_iff

/-- info: 'Sonatina.WiringDiagram.step_eq_stop_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.step_eq_stop_iff

/-- info: 'Sonatina.WiringDiagram.step_eq_exit_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.step_eq_exit_iff

/-- info: 'Sonatina.WiringDiagram.steps_iff_path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.steps_iff_path

/-- info: 'Sonatina.WiringDiagram.nonempty_run_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.nonempty_run_iff

/-- info: 'Sonatina.WiringDiagram.runs_iff_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.runs_iff_run

/-- info: 'Sonatina.WiringDiagram.stops_iff_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.stops_iff_run

/-- info: 'Sonatina.WiringDiagram.nth?Map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.nth?Map

/-- info: 'Sonatina.WiringDiagram.nth?_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.nth?_lt

/-- info: 'Sonatina.WiringDiagram.nth?_of_lt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.nth?_of_lt

/-- info: 'Sonatina.WiringDiagram.map_eq_some' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.map_eq_some

/-- info: 'Sonatina.WiringDiagram.and_true_left' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.and_true_left

/-- info: 'Sonatina.WiringDiagram.and_true_right' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.and_true_right

/-- info: 'Sonatina.WiringDiagram.all_nth' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.all_nth

/-- info: 'Sonatina.WiringDiagram.all_range_loop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.all_range_loop

/-- info: 'Sonatina.WiringDiagram.all_range' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.all_range

/-- info: 'Sonatina.WiringDiagram.Config.rename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.Config.rename

/-- info: 'Sonatina.WiringDiagram.HomAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.HomAt

/-- info: 'Sonatina.WiringDiagram.ClosedAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.ClosedAt

/-- info: 'Sonatina.WiringDiagram.routeInRange_box' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeInRange_box

/-- info: 'Sonatina.WiringDiagram.closedAt_of_check' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.closedAt_of_check

/-- info: 'Sonatina.WiringDiagram.homAt_of_check' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.homAt_of_check

/-- info: 'Sonatina.WiringDiagram.HomAt.boxes_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.HomAt.boxes_eq

/-- info: 'Sonatina.WiringDiagram.HomAt.after_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.HomAt.after_eq

/-- info: 'Sonatina.WiringDiagram.validDest_of_box' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.validDest_of_box

/-- info: 'Sonatina.WiringDiagram.routeValsMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeValsMap

/-- info: 'Sonatina.WiringDiagram.routeVals_dest' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeVals_dest

/-- info: 'Sonatina.WiringDiagram.routeConfig_dest' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeConfig_dest

/-- info: 'Sonatina.WiringDiagram.pulledRename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.pulledRename

/-- info: 'Sonatina.WiringDiagram.routeConfigRename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeConfigRename

/-- info: 'Sonatina.WiringDiagram.entryConfigRename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.entryConfigRename

/-- info: 'Sonatina.WiringDiagram.mapInrRename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.mapInrRename

/-- info: 'Sonatina.WiringDiagram.followRename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.followRename

/-- info: 'Sonatina.WiringDiagram.bindFollowRename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.bindFollowRename

/-- info: 'Sonatina.WiringDiagram.bindFollowNil' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.bindFollowNil

/-- info: 'Sonatina.WiringDiagram.routesForward' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routesForward

/-- info: 'Sonatina.WiringDiagram.bind_follow_inr' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.bind_follow_inr

/-- info: 'Sonatina.WiringDiagram.box_eq_of_step' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.box_eq_of_step

/-- info: 'Sonatina.WiringDiagram.nth?_nthD_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.nth?_nthD_nil

/-- info: 'Sonatina.WiringDiagram.stepForward' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.stepForward

/-- info: 'Sonatina.WiringDiagram.stepRename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.stepRename

/-- info: 'Sonatina.WiringDiagram.step_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.step_valid

/-- info: 'Sonatina.WiringDiagram.entryConfig_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.entryConfig_valid

/-- info: 'Sonatina.WiringDiagram.stepBackward' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.stepBackward

/-- info: 'Sonatina.WiringDiagram.HomAt.forward' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.HomAt.forward

/-- info: 'Sonatina.WiringDiagram.Config.ImageOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.Config.ImageOf

/-- info: 'Sonatina.WiringDiagram.backwardExit' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.backwardExit

/-- info: 'Sonatina.WiringDiagram.backwardNext' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.backwardNext

/-- info: 'Sonatina.WiringDiagram.HomAt.backward' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.HomAt.backward

/-- info: 'Sonatina.WiringDiagram.HomAt.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.HomAt.run

/-- info: 'Sonatina.WiringDiagram.HomAt.lift' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.HomAt.lift

/-- info: 'Sonatina.WiringDiagram.firstSome_cons_some' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.firstSome_cons_some

/-- info: 'Sonatina.WiringDiagram.firstSome_cons_none' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.firstSome_cons_none

/-- info: 'Sonatina.WiringDiagram.firstSomeWitness' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.firstSomeWitness

/-- info: 'Sonatina.WiringDiagram.homAt_of_mergeCandidate' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.homAt_of_mergeCandidate

/-- info: 'Sonatina.WiringDiagram.mergeStepMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.mergeStepMap

/-- info: 'Sonatina.WiringDiagram.share_succ_none' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.share_succ_none

/-- info: 'Sonatina.WiringDiagram.share_succ_some' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.share_succ_some

/-- info: 'Sonatina.WiringDiagram.shareRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.shareRun

/-- info: 'Sonatina.WiringDiagram.unfoldChecked_of_true' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unfoldChecked_of_true

/-- info: 'Sonatina.WiringDiagram.unfoldChecked_of_false' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unfoldChecked_of_false

/-- info: 'Sonatina.WiringDiagram.unfoldCheckedRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unfoldCheckedRun

/-- info: 'Sonatina.WiringDiagram.unpeelRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unpeelRun

/-- info: 'Sonatina.WiringDiagram.unroll2Run' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unroll2Run

/-- info: 'Sonatina.WiringDiagram.RunCall' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.RunCall

/-- info: 'Sonatina.WiringDiagram.RunCall.mapDiagram' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.RunCall.mapDiagram

/-- info: 'Sonatina.WiringDiagram.RunInterface' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.RunInterface

/-- info: 'Sonatina.WiringDiagram.Matches' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.Matches

/-- info: 'Sonatina.WiringDiagram.RunPre' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.RunPre

/-- info: 'Sonatina.WiringDiagram.runSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.runSpec

/-- info: 'Sonatina.WiringDiagram.passVerified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.passVerified

/-- info: 'Sonatina.WiringDiagram.shareVerified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.shareVerified

/-- info: 'Sonatina.WiringDiagram.unpeelVerified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unpeelVerified

/-- info: 'Sonatina.WiringDiagram.unroll2Verified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unroll2Verified

/-- info: 'Sonatina.WiringDiagram.shareThenUnpeel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.shareThenUnpeel

/-- info: 'Sonatina.Bytecode.Call' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.Call

/-- info: 'Sonatina.Bytecode.RunInterface' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.RunInterface

/-- info: 'Sonatina.Bytecode.runSpec' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.runSpec

/-- info: 'Sonatina.Checks.DiagramRun.sumLoopRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.DiagramRun.sumLoopRun

/-- info: 'Sonatina.Checks.DiagramRun.destBox' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.DiagramRun.destBox

/-- info: 'Sonatina.Checks.DiagramRun.boxesOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.DiagramRun.boxesOf

/-- info: 'Sonatina.Checks.DiagramRun.withSome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.DiagramRun.withSome

/-- info: 'Sonatina.Checks.DiagramRun.inLoop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.DiagramRun.inLoop

/-- info: 'Sonatina.Checks.DiagramRun.unpeeledRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.DiagramRun.unpeeledRun

/-- info: 'Sonatina.Checks.DiagramRun.twoAdds' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.DiagramRun.twoAdds

/-- info: 'Sonatina.Checks.DiagramRun.sharedRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.DiagramRun.sharedRun
