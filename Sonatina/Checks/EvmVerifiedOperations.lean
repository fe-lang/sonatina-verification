import Sonatina.EvmOpCodeSound
import Sonatina.Checks.EvmSeparation
import Sonatina.KernelCompare

/-!
# Checks of the verified bytecode of the EVM operations

The layout has the slots `5` and `6` and one array of two words at the base `10`. The state of
the tokens, the memory, and the call data are arbitrary.

1. The frame rule on the verified bytecode of three operations, with the predicate of the word
   `w` at the key `7`, and the run of each one on the storage of the layout with the key `7`
   in addition: the write of an arbitrary word at the slot `5` (`VerifiedOp.store`), the read
   of the index `1` of the array (`VerifiedOp.loadIndex`), and the constant `300`
   (`VerifiedOp.const`). The checks eliminate the two parts of the last storage, the identity
   of the last stack and memory, and the evidence of the predicate.
2. The run of the verified bytecode of a revert (`VerifiedOp.fail`): the evidence of the stop
   is the identity of a revert.
3. Axiom audit of `Sonatina.EvmPushWord`, `Sonatina.EvmVerifiedOperations`,
   `Sonatina.EvmLayoutHeap`, and the steps of verified code in `Sonatina.EvmOpCodeSound`.

The kernel compares the two sides of each identity. A check of a run gives its term to the
kernel with `kernel_rfl` or `kernel_exact`, and the elaborator does not run the search.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmVerifiedOperations

open Prelude Prelude.Container
open scoped Prelude
open Sonatina.Checks.EvmSeparation (lay part whole wholeSep one)

/-- The code has no label. -/
abbrev addr : EvmLabel → Nat := fun _ => 0

abbrev specOf : EvmLabel → VerifiedOp.Assn := fun _ => .never

/-- No run stops. -/
abbrev NoStop : EvmStop → Type := fun _ => Empty

/-- The slot `5` of the layout. -/
abbrev slot5 : Layout.Access lay := .slot 5 .here

section

variable (cd : CallData) (mh : Heap Nat Nat) (t : State EvmPart) (w v : Nat)

/-- A frame with memory `mh` and the word `w` at the storage key `7`. -/
abbrev HasCell (r : EvmRes) : Type := (r.1 ≡ mh) × (r.2 7 ≡ some w)

/-- The conjunction of the condition of a stack at the state `t` and the predicate, at the whole
resource. -/
def startPre (st : List Nat) :
    PRSA.Star (fun r₁ => VerifiedOp.holds lay (.at st t) (st, r₁)) (HasCell mh w)
      (mh, whole t w) :=
  { left := (PRSA.unit, part t), right := (mh, one 7 w),
    px := (Identity.refl, Identity.refl, EvmSeparation.holds t),
    sep := (PRSA.idLeft mh, wholeSep t w), qx := (Identity.refl, Heap.singleSelf 7 w) }

/-- Verified bytecode with no stop, with a frame of the predicate. -/
abbrev Starred (ψ₁ : List Entry) (P : VerifiedOp.Assn) (ψ₂ : List Entry) (Q : VerifiedOp.Assn) :
    Type :=
  VerifiedBytecode (Prod.snd : EvmLabel → List Entry) addr (evmSemantics cd)
    (starHolds (VerifiedOp.holds lay) (HasCell mh w)) specOf (starStop NoStop (HasCell mh w))
    (ψ₁, P) (ψ₂, Q) ⟨[], []⟩

/-- The frame rule at the predicate. -/
def starred {ψ₁ ψ₂ : List Entry} {P Q : VerifiedOp.Assn}
    (c : VerifiedOp.Code lay cd NoStop specOf addr ψ₁ P ψ₂ Q) : Starred cd mh w ψ₁ P ψ₂ Q :=
  VerifiedBytecode.star (HasCell mh w) (evmSemanticsLocal cd) (fun _ h _ => h) c

/-! ### 1. The write of a slot, the read of an index, and a constant -/

/-- The write of the word `v` at the slot `5`. -/
def storeCode :
    VerifiedOp.Code lay cd NoStop specOf addr [.word] (.at [v] t) []
      (.at [] (slot5.write t v)) :=
  VerifiedOp.store lay cd NoStop specOf addr slot5 v (by decide) (by decide) (by decide)

example :
    (VerifiedBytecode.plain (storeCode cd t v)).listing =
      [.plain (.push ⟨0, by decide⟩ 5), .plain .sstore] := rfl

example :
    VerifiedBytecode.plain (starred cd mh w (storeCode cd t v)) ≡
      VerifiedBytecode.plain (storeCode cd t v) := by
  kernel_rfl

/-- The evidence of the end of the run of the write on the whole resource. -/
def storeEnded :
    PRSA.Star (fun r₁ => VerifiedOp.holds lay (.at [] (slot5.write t v)) ([], r₁))
      (HasCell mh w) (mh, PMap.set (whole t w) 5 v) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (starred cd mh w (storeCode cd t v)))
    (VerifiedBytecode.runner 2 (starred cd mh w (storeCode cd t v)))
    (none, ([v], (mh, whole t w))) (startPre mh t w [v])

example : (storeEnded cd mh t w v).left.2 ≡ PMap.set (part t) 5 v := by kernel_rfl

example : (storeEnded cd mh t w v).right.1 ≡ mh := by kernel_rfl

example : (storeEnded cd mh t w v).right.2 ≡ one 7 w := by kernel_rfl

example : (storeEnded cd mh t w v).left.2 5 ≡ some v := by kernel_rfl

example : (storeEnded cd mh t w v).left.2 6 ≡ some (t (.slot 6)) := by kernel_rfl

example : (storeEnded cd mh t w v).left.2 7 ≡ none := by kernel_rfl

/-- The identity of the last stack. -/
def storeState : ([] : List Nat) ≡ [] := by
  kernel_exact (storeEnded cd mh t w v).px.1

example : storeState cd mh t w v ≡ .refl := by kernel_rfl

/-- The evidence of the predicate at the frame of the last storage. -/
def storeFrame : some w ≡ some w := by kernel_exact (storeEnded cd mh t w v).qx.2

example : storeFrame cd mh t w v ≡ .refl := by kernel_rfl

/-- The read of the index `1` of the array. -/
def loadCode :
    VerifiedOp.Code lay cd NoStop specOf addr [.word] (.at [1] t) [.word]
      (.at [t (.array 10 2) 1] t) :=
  VerifiedOp.loadIndex lay cd NoStop specOf addr 10 2 1 .here .here (by decide) (by decide)
    (by decide) (by decide)

example :
    (VerifiedBytecode.plain (loadCode cd t)).listing =
      [.plain (.push ⟨0, by decide⟩ 10), .plain .add, .plain .sload] := rfl

/-- The evidence of the end of the run of the read on the whole resource. -/
def loadEnded :
    PRSA.Star
      (fun r₁ => VerifiedOp.holds lay (.at [t (.array 10 2) 1] t)
        ([t (.array 10 2) 1], r₁))
      (HasCell mh w) (mh, whole t w) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (starred cd mh w (loadCode cd t)))
    (VerifiedBytecode.runner 2 (starred cd mh w (loadCode cd t)))
    (none, ([1], (mh, whole t w))) (startPre mh t w [1])

example : (loadEnded cd mh t w).left.2 ≡ part t := by kernel_rfl

example : (loadEnded cd mh t w).right.1 ≡ mh := by kernel_rfl

example : (loadEnded cd mh t w).right.2 ≡ one 7 w := by kernel_rfl

/-- The identity of the last stack. -/
def loadState : [t (.array 10 2) 1] ≡ [t (.array 10 2) 1] := by
  kernel_exact (loadEnded cd mh t w).px.1

example : loadState cd mh t w ≡ .refl := by kernel_rfl

/-- The constant `300`: a `PUSH` of two bytes. -/
def constCode :
    VerifiedOp.Code lay cd NoStop specOf addr [] (.at [] t) [.word] (.at [300] t) :=
  VerifiedOp.const lay cd NoStop specOf addr 300 (by decide) (by decide) (by decide)

example :
    (VerifiedBytecode.plain (constCode cd t)).listing =
      [.plain (.push ⟨1, by decide⟩ 300)] := rfl

/-- The evidence of the end of the run of the constant on the whole resource. -/
def constEnded :
    PRSA.Star (fun r₁ => VerifiedOp.holds lay (.at [300] t) ([300], r₁))
      (HasCell mh w) (mh, whole t w) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (starred cd mh w (constCode cd t)))
    (VerifiedBytecode.runner 2 (starred cd mh w (constCode cd t)))
    (none, ([], (mh, whole t w))) (startPre mh t w [])

example : (constEnded cd mh t w).left.2 ≡ part t := by kernel_rfl

/-- The identity of the last stack. -/
def constState : [300] ≡ [300] := by
  kernel_exact (constEnded cd mh t w).px.1

example : constState cd mh t w ≡ .refl := by kernel_rfl

/-- The identity of the word of a `PUSH` of the least width and its value, at two closed
values. -/
example : VerifiedOp.pushedWord 300 (by decide) ≡ .refl := by kernel_rfl

example : VerifiedOp.pushedWord (2 ^ 256 - 1) (by decide) ≡ .refl := by kernel_rfl

/-! ### 2. A revert -/

/-- The verified bytecode of a revert, with the condition of a revert at a stop. -/
def failCode :
    VerifiedOp.Code lay cd VerifiedOp.Reverts specOf addr [] (.at [] t) [] .never :=
  VerifiedOp.fail lay cd VerifiedOp.Reverts specOf addr .refl [] (by decide) (by decide)

example :
    (VerifiedBytecode.plain (failCode cd t)).listing =
      [.plain .push0, .plain .push0, .plain .revert] := rfl

/-- The evidence of the stop of the run of the revert on the storage of the layout. -/
def failStopped : (Sum.inl Halt.stop : EvmStop) ≡ .inl Halt.stop := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (failCode cd t))
    (VerifiedBytecode.runner 2 (failCode cd t)) (none, ([], (PRSA.unit, part t)))
    (Identity.refl, Identity.refl, EvmSeparation.holds t)

example : failStopped cd t ≡ .refl := by kernel_rfl

end

/-! ### 3. Axiom audit -/

/-! #### `Sonatina.EvmPushWord` -/

/-- info: 'Sonatina.lt_pow_pushWidth' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.lt_pow_pushWidth

/-- info: 'Sonatina.goes_pushWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.goes_pushWord

/-! #### `Sonatina.EvmVerifiedOperations` -/

/-- info: 'Sonatina.VerifiedOp.Assn' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.Assn

/-- info: 'Sonatina.VerifiedOp.holds' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.holds

/-- info: 'Sonatina.VerifiedOp.Code' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.Code

/-- info: 'Sonatina.VerifiedOp.pushedWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.pushedWord

/-- info: 'Sonatina.VerifiedOp.purePoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.purePoint

/-- info: 'Sonatina.VerifiedOp.pushPoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.pushPoint

/-- info: 'Sonatina.VerifiedOp.sloadPoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.sloadPoint

/-- info: 'Sonatina.VerifiedOp.sstorePoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.sstorePoint

/-- info: 'Sonatina.VerifiedOp.revertPoint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.revertPoint

/-- info: 'Sonatina.VerifiedOp.const' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.const

/-- info: 'Sonatina.VerifiedOp.binary' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.binary

/-- info: 'Sonatina.VerifiedOp.isZero' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.isZero

/-- info: 'Sonatina.VerifiedOp.callvalue' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.callvalue

/-- info: 'Sonatina.VerifiedOp.load' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.load

/-- info: 'Sonatina.VerifiedOp.store' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.store

/-- info: 'Sonatina.VerifiedOp.boundTest' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.boundTest

/-- info: 'Sonatina.VerifiedOp.fail' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.fail

/-- info: 'Sonatina.VerifiedOp.loadIndex' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.loadIndex

/-- info: 'Sonatina.VerifiedOp.storeIndex' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.storeIndex

/-! #### The checks -/

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.starred' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.starred

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.storeEnded' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.storeEnded

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.storeState' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.storeState

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.storeFrame' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.storeFrame

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.loadEnded' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.loadEnded

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.loadState' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.loadState

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.constEnded' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.constEnded

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.constState' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.constState

/-- info: 'Sonatina.Checks.EvmVerifiedOperations.failStopped' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmVerifiedOperations.failStopped

/-! #### The steps of verified code in a bytecode, and the heap of a layout -/

/-- info: 'Sonatina.StackRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.StackRun

/-- info: 'Sonatina.VerifiedBytecode.listing_star' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedBytecode.listing_star

/-- info: 'Sonatina.VerifiedOp.goes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.goes

/-- info: 'Sonatina.VerifiedOp.stops' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedOp.stops

/-- info: 'Sonatina.Layout.holds_of_rel' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.Layout.holds_of_rel

/-- info: 'Sonatina.Layout.rel_of_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.Layout.rel_of_holds

/-- info: 'Sonatina.Layout.frame_of_holds' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.Layout.frame_of_holds

end Sonatina.Checks.EvmVerifiedOperations
