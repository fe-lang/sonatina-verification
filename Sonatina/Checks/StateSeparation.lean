import Sonatina.EvmSeparation

/-!
# Checks of the machines of the operations and of the frame rule of the tokens

1. The machine of the EVM operations on total states: the run of a computation of operations
   at an arbitrary state, with a result and with a stop, and the isomorphism of `Outcome α`
   with `Halt ⊕ α`.
2. The frame rule of the machine on partial states. The state has a word `v` at each slot, a
   map `m` at each array, and the exit. Its part with the slots runs a write of the slot `5`
   with the rest as the frame. Each check eliminates a part of the evidence at arbitrary `v`,
   `m`, and written word `x`: the part of the last state at three tokens, and the composition
   with the frame at a token of the frame and at the written token.
3. The locality of a run: a write of the slot `5` and then a read of it, on the part with the
   slots and on the whole state.
4. Axiom audit of the definitions of `Sonatina.OperationMachine`, of
   `Sonatina.StateSeparation`, and of the tokens of `Sonatina.EvmSeparation`.

The kernel compares the two sides of each identity.
-/

set_option autoImplicit false

namespace Sonatina.Checks.StateSeparation

open Prelude Prelude.Container
open scoped Prelude

/-! ### 1. The machine on total states -/

/-- `3 + 4`. -/
def addProg : Free (evmSig.container EvmVal) (List (Tagged EvmVal)) :=
  .request (.const 3, []) fun a => .request (.const 4, []) fun b =>
    .request (.add, a ++ b) fun c => .pure c

set_option smartUnfolding false in
example (s : State EvmPart) : (evmOpSem 0).machine.run addProg s ≡ .inr ([word 7], s) := .refl

/-- A check of a word that is `0` stops the run. -/
def stopProg : Free (evmSig.container EvmVal) (List (Tagged EvmVal)) :=
  .request (.const 0, []) fun a => .request (.assertNonZero, a) fun _ => .pure a

set_option smartUnfolding false in
example (s : State EvmPart) : (evmOpSem 0).machine.run stopProg s ≡ .inl .stop := .refl

example (a : Nat) : Outcome.sumIso.inv (Outcome.sumIso.to (Outcome.ok a)) ≡ .ok a := .refl

example : Outcome.sumIso.to (Outcome.stop : Outcome Nat) ≡ .inl .stop := .refl

example : Outcome.sumIso.to (Outcome.fault : Outcome Nat) ≡ .inl .fault := .refl

/-! ### 2. The frame rule on partial states -/

/-- The partial state with a word at each slot. -/
def slots (v : Nat) : PState EvmPart
  | .slot _ => some v
  | .array _ _ => none
  | .exit => none

/-- The partial state with a map at each array, and the exit. -/
def others (m : Nat → Nat) : PState EvmPart
  | .slot _ => none
  | .array _ _ => some m
  | .exit => some ()

/-- The state with each token. -/
def whole (v : Nat) (m : Nat → Nat) : PState EvmPart
  | .slot _ => some v
  | .array _ _ => some m
  | .exit => some ()

/-- The state with each token is the composition of the two parts. -/
def wholeSep (v : Nat) (m : Nat → Nat) : PRSA.Sep (slots v) (others m) (whole v m)
  | .slot _ => .refl
  | .array _ _ => .refl
  | .exit => .refl

/-- The write of `x` at the slot `5`. -/
abbrev sstore5 (x : Nat) : (evmSig.container EvmVal).Shape := (.sstore 5, [word x])

set_option smartUnfolding false in
example (cv v x : Nat) (m : Nat → Nat) :
    (evmOpSem cv).partialMachine (sstore5 x, whole v m) ≡
      .inr ([], (whole v m).writeList [⟨.slot 5, x⟩]) := .refl

/-- The write on the part with no slot is a fault. -/
example (cv x : Nat) (m : Nat → Nat) :
    (evmOpSem cv).partialMachine (sstore5 x, others m) ≡ .inl .fault := .refl

/-- The evidence of the framed specification at the write, on the whole state: a part of the
last state, and its composition with the frame. -/
def framedWrite (cv v x : Nat) (m : Nat → Nat) :
    (part : PState EvmPart) ×
      PRSA.Sep part (others m) ((whole v m).writeList [⟨.slot 5, x⟩]) ×
      ((evmOpSem cv).partialMachine (sstore5 x, slots v) ≡ .inr ([], part)) :=
  (evmOpSem cv).partialFramed (evmWritesWithin cv) (fun _ => Unit) (sstore5 x, whole v m)
    { left := slots v, right := others m,
      px := fun (same : (evmOpSem cv).partialMachine (sstore5 x, slots v) ≡ .inl .fault) =>
        Identity.inrNotInl (x := (([] : List (Tagged EvmVal)),
          (slots v).writeList [⟨.slot 5, x⟩])) same,
      sep := wholeSep v m, qx := () }

set_option smartUnfolding false in
example (cv v x : Nat) (m : Nat → Nat) : (framedWrite cv v x m).1 (.slot 5) ≡ some x := .refl

set_option smartUnfolding false in
example (cv v x : Nat) (m : Nat → Nat) : (framedWrite cv v x m).1 (.slot 6) ≡ some v := .refl

set_option smartUnfolding false in
example (cv v x b l : Nat) (m : Nat → Nat) : (framedWrite cv v x m).1 (.array b l) ≡ none :=
  .refl

set_option smartUnfolding false in
/-- The composition of the part with the frame, at a token of the frame. -/
def framedJoin (cv v x b l : Nat) (m : Nat → Nat) : some m ≡ some m :=
  (framedWrite cv v x m).2.1 (.array b l)

set_option smartUnfolding false in
example (cv v x b l : Nat) (m : Nat → Nat) : framedJoin cv v x b l m ≡ .refl := .refl

set_option smartUnfolding false in
/-- The composition of the part with the frame, at the written token. -/
def framedJoinSlot (cv v x : Nat) (m : Nat → Nat) : some x ≡ some x :=
  (framedWrite cv v x m).2.1 (.slot 5)

set_option smartUnfolding false in
example (cv v x : Nat) (m : Nat → Nat) : framedJoinSlot cv v x m ≡ .refl := .refl

set_option smartUnfolding false in
example (cv v x : Nat) (m : Nat → Nat) : (framedWrite cv v x m).2.2 ≡ .refl := .refl

/-! ### 3. The locality of a run -/

/-- A write of `x` at the slot `5`, and then a read of it. -/
def writeRead (x : Nat) : Free (evmSig.container EvmVal) (List (Tagged EvmVal)) :=
  .request (sstore5 x) fun _ => .request (.sload 5, []) fun w => .pure w

/-- The state after the write and the read: each of the two operations writes its token. -/
abbrev afterWriteRead (q : PState EvmPart) (x : Nat) : PState EvmPart :=
  (q.writeList [⟨.slot 5, x⟩]).writeList [⟨.slot 5, x⟩]

set_option smartUnfolding false in
example (cv v x : Nat) :
    (evmOpSem cv).partialMachine.run (writeRead x) (slots v) ≡
      .inr ([word x], afterWriteRead (slots v) x) := .refl

set_option smartUnfolding false in
/-- The run on the whole state, from the run on the part with the slots: the last state, its
composition with the frame, and the identity of the result. -/
def localRun (cv v x : Nat) (m : Nat → Nat) :
    (last : PState EvmPart) ×
      PRSA.Sep (afterWriteRead (slots v) x) (others m) last ×
      ((evmOpSem cv).partialMachine.run (writeRead x) (whole v m) ≡ .inr ([word x], last)) :=
  Machine.Local.run (evmPartialLocal cv) (writeRead x) (wholeSep v m)

set_option smartUnfolding false in
example (cv v x : Nat) (m : Nat → Nat) : (localRun cv v x m).1 (.slot 5) ≡ some x := .refl

set_option smartUnfolding false in
example (cv v x : Nat) (m : Nat → Nat) : (localRun cv v x m).1 .exit ≡ some () := .refl

set_option smartUnfolding false in
example (cv v x : Nat) (m : Nat → Nat) : (localRun cv v x m).2.2 ≡ .refl := .refl

end Sonatina.Checks.StateSeparation

/-! ### 4. Axiom audit -/

/-- info: 'Sonatina.Outcome.sumIso' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Outcome.sumIso

/-- info: 'Sonatina.OpSem.machine' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.machine

/-- info: 'Sonatina.OpSem.partialMachine' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.partialMachine

/-- info: 'Sonatina.PMap.readLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.readLocal

/-- info: 'Sonatina.PMap.writeListSep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.writeListSep

/-- info: 'Sonatina.PMap.singleSep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.singleSep

/-- info: 'Sonatina.noFault.safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.noFault.safe

/-- info: 'Sonatina.OpSem.partialLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.partialLocal

/-- info: 'Sonatina.OpSem.partialFramed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.partialFramed

/-- info: 'Sonatina.evmWritesWithin' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmWritesWithin

/-- info: 'Sonatina.evmPartialLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmPartialLocal

/-- info: 'Sonatina.Checks.StateSeparation.framedWrite' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.StateSeparation.framedWrite

/-- info: 'Sonatina.Checks.StateSeparation.framedJoinSlot' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.StateSeparation.framedJoinSlot

/-- info: 'Sonatina.Checks.StateSeparation.localRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.StateSeparation.localRun

/-! #### `Sonatina.Semantics` -/

/-- info: 'Sonatina.TypedVals' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.TypedVals

/-- info: 'Sonatina.Outcome.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Outcome.map

/-- info: 'Sonatina.PMap.total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.total

/-- info: 'Sonatina.PMap.restrict' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.restrict

/-- info: 'Sonatina.PMap.single' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.single

/-- info: 'Sonatina.PMap.set' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.set

/-- info: 'Sonatina.PMap.readList' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.readList

/-- info: 'Sonatina.PMap.writeList' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.writeList

/-- info: 'Sonatina.readFootprint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.readFootprint

/-- info: 'Sonatina.applyFootprint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.applyFootprint

/-- info: 'Sonatina.OpSem.outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.outcome

/-- info: 'Sonatina.OpSem.stepGlobal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepGlobal

/-- info: 'Sonatina.OpSem.stepOutcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepOutcome

/-- info: 'Sonatina.OpSem.stepPartial' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepPartial
