import Sonatina.EvmStructural
import Sonatina.EvmLower
import Sonatina.Checks.EvmSeparation
import Sonatina.KernelCompare

/-!
# Checks of the frame rule on the storage of a layout

The code reads the slot `5` of a layout, adds one, and writes the sum at the slot `5` and at
the index `1` of the array at the base `10`:

    PUSH1 5  SLOAD  PUSH1 1  ADD  DUP1  PUSH1 5  SSTORE  PUSH1 11  SSTORE  STOP

The layout has the slots `5` and `6` and one array of two words at the base `10`. The state of
the tokens, the memory, and the call data are arbitrary.

1. The verified bytecode of the ten code points in the structural semantics of the EVM. The
   condition of each code point has a stack, and the storage of the layout at a state of the
   tokens (`Layout.Holds`). `SLOAD` and `SSTORE` have their conditions from the read and the
   write of a cell of the layout (`Layout.Access.load`, `Layout.Access.store`).
2. The frame rule with a predicate (`VerifiedBytecode.star` at `evmSemanticsLocal`): the same
   code points, at each frame of the storage with the predicate. The end of each run from a
   storage with the layout and a frame of a predicate `F` has the layout at the state with the
   two writes and a frame of `F`. A key that the layout does not own has the cell of the frame
   at the end of each run.
3. The run on the storage of the layout with the key `7` in addition, at an arbitrary word.
   The checks eliminate the two parts of the last storage, the conjunction of the layout at
   the cells of the two writes, the evidence of the predicate, and the cell of the key `7`.
4. Negative checks: the run on the frame alone is a state with no step, the layout owns the
   key `5`, a frame with the key `5` does not compose with the storage of the layout, and the
   key `7` is not a cell of the layout.
5. Axiom audit.

The kernel compares the two sides of each identity. A check of a run gives its term to the
kernel with `kernel_rfl` or `kernel_exact`, and the elaborator does not run the search. The
evidence of a run goes whole to a function with an identity as its result (`Heap.starCell`).
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmStorageFrame

open Prelude Prelude.Container
open scoped Prelude
open Sonatina.Checks.EvmSeparation (lay part whole wholeSep unowned7 one)

/-! ### The code -/

abbrev shapeOf : EvmLabel → List Entry := Prod.snd

/-- The code has no label. -/
abbrev addr : EvmLabel → Nat := fun _ => 0

def push1 (v : Nat) : Opcode := .push ⟨0, by decide⟩ v

def dup1 : Opcode := .dup ⟨0, by decide⟩

def listing : List (Point evmTarget EvmLabel) :=
  [ .plain (push1 5),
    .plain .sload,
    .plain (push1 1),
    .plain .add,
    .plain dup1,
    .plain (push1 5),
    .plain .sstore,
    .plain (push1 11),
    .plain .sstore,
    .plain .stop ]

/-- The slot `5` of the layout. -/
abbrev slot5 : Layout.Access lay := .slot 5 .here

/-- The index `1` of the array of the layout. -/
abbrev index1 : Layout.Access lay := .index 10 2 .here 1 .here

/-! ### 1. The verified bytecode -/

section

variable (cd : CallData) (t : State EvmPart)

/-- The word of the slot `5` plus one. -/
abbrev sum : Nat := wrap256 (1 + t (.slot 5))

/-- The state of the tokens after the write of the slot. -/
abbrev tok₁ : State EvmPart := slot5.write t (sum t)

/-- The state of the tokens after the two writes. -/
abbrev tok₂ : State EvmPart := index1.write (tok₁ t) (sum t)

/-- The code of a condition: a stack, and a state of the tokens. -/
inductive Assn where
  | at (st : List Nat) (s : State EvmPart)

/-- The state has the stack, empty owned memory, and the storage of the layout at the state of
the tokens. -/
def holds : Assn → EvmState → Type
  | .at st s, x => (x.1 ≡ st) × (x.2.1 ≡ PRSA.unit) × Layout.Holds lay s x.2.2

abbrev specOf : EvmLabel → Assn := fun _ => .at [] t

/-- The end of a run has no returned word, empty owned memory, and the storage of the layout at
the state with the two writes. No run has a revert, and no run has a state with no step. -/
def Stop : EvmStop → Type
  | .inl _ => Empty
  | .inr z => (z.1 ≡ []) × (z.2.1 ≡ PRSA.unit) × Layout.Holds lay (tok₂ t) z.2.2

abbrev VP : List Entry × Assn → List Entry × Assn → Intf EvmLabel → Type :=
  VerifiedPoint shapeOf addr (evmSemantics cd) holds (specOf t) (Stop t)

/-- The condition at the step of an opcode. -/
abbrev PlainOk (Q : Assn) (o : Opcode) (x : EvmState) : Type :=
  VerifiedPoint.PlainPost holds (Stop t) (evmSemantics cd).stuck Q
    ((evmSemantics cd).plain o x)

/-- A condition of each state with a stack and the layout, from the condition at each storage
with the layout. -/
def ofAt {st : List Nat} {s : State EvmPart} {M : EvmState → Type}
    (v : (q : Heap Nat Nat) → Layout.Holds lay s q → M (st, (PRSA.unit, q))) :
    (x : EvmState) → holds (.at st s) x → M x :=
  fun x h =>
    Identity.transport (fun st' => M (st', x.2)) h.1.symm
      (Identity.transport (fun mh' => M (st, (mh', x.2.2))) h.2.1.symm (v x.2.2 h.2.2))

/-- The verified point of an opcode. -/
def vPlain (ψ₁ ψ₂ : List Entry) (P Q : Assn) (o : Opcode) (h : evmTarget.PlainTyped o ψ₁ ψ₂)
    (v : (x : EvmState) → holds P x → PlainOk cd t Q o x) :
    VP cd t (ψ₁, P) (ψ₂, Q) ⟨[], []⟩ :=
  VerifiedPoint.plain (T := evmTarget) (stackOf := shapeOf) (addr := addr)
    (sem := evmSemantics cd) (holds := holds) (specOf := specOf t) (Stop := Stop t) o h v

/-- The read of the slot: the word of its token, and the layout at the same state. -/
def loadOk (x : EvmState) (h : holds (.at [5] t) x) :
    PlainOk cd t (.at [t (.slot 5)] t) .sload x :=
  ofAt (st := [5]) (s := t) (M := PlainOk cd t (.at [t (.slot 5)] t) .sload)
    (fun _ layout =>
      EvmState.loadStepOk (H := Layout.Holds lay t)
        (M := VerifiedPoint.PlainPost holds (Stop t) (evmSemantics cd).stuck
          (.at [t (.slot 5)] t))
        5 [] (slot5.load layout) (fun _ layout' => (Identity.refl, Identity.refl, layout')))
    x h

/-- The write of the slot: the layout at the state with the write of its token. -/
def storeSlotOk (x : EvmState) (h : holds (.at [5, sum t, sum t] t) x) :
    PlainOk cd t (.at [sum t] (tok₁ t)) .sstore x :=
  ofAt (st := [5, sum t, sum t]) (s := t)
    (M := PlainOk cd t (.at [sum t] (tok₁ t)) .sstore)
    (fun _ layout =>
      EvmState.storeStepOk (H := Layout.Holds lay (tok₁ t))
        (M := VerifiedPoint.PlainPost holds (Stop t) (evmSemantics cd).stuck
          (.at [sum t] (tok₁ t)))
        5 (sum t) [sum t] (slot5.store (sum t) layout)
        (fun _ layout' => (Identity.refl, Identity.refl, layout')))
    x h

/-- The write of the index of the array: the layout at the state with the write of the token
of the array. -/
def storeIndexOk (x : EvmState) (h : holds (.at [11, sum t] (tok₁ t)) x) :
    PlainOk cd t (.at [] (tok₂ t)) .sstore x :=
  ofAt (st := [11, sum t]) (s := tok₁ t)
    (M := PlainOk cd t (.at [] (tok₂ t)) .sstore)
    (fun _ layout =>
      EvmState.storeStepOk (H := Layout.Holds lay (tok₂ t))
        (M := VerifiedPoint.PlainPost holds (Stop t) (evmSemantics cd).stuck
          (.at [] (tok₂ t)))
        11 (sum t) [] (index1.store (sum t) layout)
        (fun _ layout' => (Identity.refl, Identity.refl, layout')))
    x h

/-- The verified code points of the listing. An opcode with no use of the storage keeps the
layout. -/
def points : Unlinked (VP cd t) ([], .at [] t) ([], .at [] (tok₂ t)) :=
  .cons (vPlain cd t [] [.word] (.at [] t) (.at [5] t) (push1 5) rfl
      (ofAt fun _ layout => (Identity.refl, Identity.refl, layout))) <|
  .cons (vPlain cd t [.word] [.word] (.at [5] t) (.at [t (.slot 5)] t) .sload rfl
      (loadOk cd t)) <|
  .cons (vPlain cd t [.word] [.word, .word] (.at [t (.slot 5)] t)
      (.at [1, t (.slot 5)] t) (push1 1) rfl
      (ofAt fun _ layout => (Identity.refl, Identity.refl, layout))) <|
  .cons (vPlain cd t [.word, .word] [.word] (.at [1, t (.slot 5)] t) (.at [sum t] t)
      .add rfl (ofAt fun _ layout => (Identity.refl, Identity.refl, layout))) <|
  .cons (vPlain cd t [.word] [.word, .word] (.at [sum t] t) (.at [sum t, sum t] t)
      dup1 rfl (ofAt fun _ layout => (Identity.refl, Identity.refl, layout))) <|
  .cons (vPlain cd t [.word, .word] [.word, .word, .word] (.at [sum t, sum t] t)
      (.at [5, sum t, sum t] t) (push1 5) rfl
      (ofAt fun _ layout => (Identity.refl, Identity.refl, layout))) <|
  .cons (vPlain cd t [.word, .word, .word] [.word] (.at [5, sum t, sum t] t)
      (.at [sum t] (tok₁ t)) .sstore rfl (storeSlotOk cd t)) <|
  .cons (vPlain cd t [.word] [.word, .word] (.at [sum t] (tok₁ t))
      (.at [11, sum t] (tok₁ t)) (push1 11) rfl
      (ofAt fun _ layout => (Identity.refl, Identity.refl, layout))) <|
  .cons (vPlain cd t [.word, .word] [] (.at [11, sum t] (tok₁ t)) (.at [] (tok₂ t))
      .sstore rfl (storeIndexOk cd t)) <|
  .cons (vPlain cd t [] [] (.at [] (tok₂ t)) (.at [] (tok₂ t)) .stop trivial
      (ofAt fun _ layout => (Identity.refl, Identity.refl, layout))) <|
  .nil

/-- The interfaces of the code points of the listing. -/
def intfs : List (Intf EvmLabel) := listing.map Point.intf

/-- The compositions of the interfaces, from the decision. -/
def links : (K : Intf EvmLabel) × Links intfs K := (Links.find [] intfs).get rfl

example : links.1 ≡ ⟨[], []⟩ := .refl

/-- The verified bytecode: the chain of the verified code points at the compositions of their
interfaces. -/
def verified :
    VerifiedBytecode shapeOf addr (evmSemantics cd) holds (specOf t) (Stop t)
      ([], .at [] t) ([], .at [] (tok₂ t)) links.1 :=
  (points cd t).chain links.2

/-- The listing of the code points of the verified bytecode is the listing. -/
example : (VerifiedBytecode.plain (verified cd t)).listing = listing := rfl

/-! ### 2. The frame rule with a predicate -/

/-- No stop with no storage has a condition. -/
def safe : (e : Halt) → Stop t (.inl e) → Halt.IsFault e → Empty := fun _ h _ => h

/-- The verified bytecode with a frame of a predicate: the same code points, with the
separating conjunction of each condition and the predicate. -/
def starred (F : EvmRes → Type) :
    VerifiedBytecode shapeOf addr (evmSemantics cd) (starHolds holds F) (specOf t)
      (starStop (Stop t) F) ([], .at [] t) ([], .at [] (tok₂ t)) links.1 :=
  VerifiedBytecode.star F (evmSemanticsLocal cd) (safe t) (verified cd t)

example (F : EvmRes → Type) :
    VerifiedBytecode.plain (starred cd t F) ≡ VerifiedBytecode.plain (verified cd t) := by
  kernel_rfl

/-- The end of each run of the code from its start, on each resource with the layout at the
state `t` and a frame of the predicate `F`: no returned word, and a resource with the layout at
the state with the two writes and a frame of `F`. -/
def endOf (F : Heap Nat Nat → Type) {mh q : Heap Nat Nat}
    (pre : PRSA.Star (Layout.Holds lay t) F q) {z : List Nat × EvmRes}
    (run : VerifiedBytecode.runs (starred cd t (fun r => (r.1 ≡ mh) × F r.2))
      (none, ([], (mh, q))) (.inl (.inr z))) :
    PRSA.Star (fun r₁ => (z.1 ≡ []) × (r₁.1 ≡ PRSA.unit) × Layout.Holds lay (tok₂ t) r₁.2)
      (fun r₂ => (r₂.1 ≡ mh) × F r₂.2) z.2 :=
  VerifiedBytecode.sound (starred cd t (fun r => (r.1 ≡ mh) × F r.2)) (none, ([], (mh, q)))
    (.inl (.inr z))
    { left := (PRSA.unit, pre.left)
      right := (mh, pre.right)
      px := (Identity.refl, Identity.refl, pre.px)
      sep := (PRSA.idLeft mh, pre.sep)
      qx := (Identity.refl, pre.qx) }
    run

/-- At the end of each run of the code from its start, on each storage with the layout and a
frame with the cell `c` at a key that the layout does not own, the key has the cell `c`. -/
def keptEnd {k : Nat} (u : Layout.Unowned lay k) (c : Option Nat) {mh q : Heap Nat Nat}
    (pre : PRSA.Star (Layout.Holds lay t) (fun r => r k ≡ c) q) {z : List Nat × EvmRes}
    (run : VerifiedBytecode.runs (starred cd t (fun r => (r.1 ≡ mh) × (r.2 k ≡ c)))
      (none, ([], (mh, q))) (.inl (.inr z))) :
    z.2.2 k ≡ c :=
  let post := endOf cd t (fun r => r k ≡ c) pre run
  let sp : PRSA.Star (Layout.Holds lay (tok₂ t)) (fun r => r k ≡ c) z.2.2 :=
    { left := post.left.2, right := post.right.2, px := post.px.2.2, sep := post.sep.2,
      qx := post.qx.2 }
  (Heap.starCell k (A := Layout.Holds lay (tok₂ t)) (fun h => Layout.holdsFree h u) sp).trans
    post.qx.2

/-! ### 3. The run on a storage with the key `7` in addition -/

section Run

variable (mh : Heap Nat Nat) (w : Nat)

/-- A frame with memory `mh` and the word `w` at the storage key `7`. -/
abbrev HasCell (r : EvmRes) : Type := (r.1 ≡ mh) × (r.2 7 ≡ some w)

/-- The conjunction of the condition of the start and the predicate, at the whole resource. -/
def startPre :
    PRSA.Star (fun r₁ => holds (.at [] t) ([], r₁)) (HasCell mh w) (mh, whole t w) :=
  { left := (PRSA.unit, part t), right := (mh, one 7 w),
    px := (Identity.refl, Identity.refl, EvmSeparation.holds t),
    sep := (PRSA.idLeft mh, wholeSep t w), qx := (Identity.refl, Heap.singleSelf 7 w) }

/-- The storage after the two writes. -/
abbrev after (q : Heap Nat Nat) : Heap Nat Nat := PMap.set (PMap.set q 5 (sum t)) 11 (sum t)

/-- The evidence of the end at the run of the code with the predicate on the whole resource. -/
def ended :
    PRSA.Star (fun r₁ => ([] : List Nat) ≡ [] × (r₁.1 ≡ PRSA.unit) × Layout.Holds lay (tok₂ t) r₁.2)
      (HasCell mh w) (mh, after t (whole t w)) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (starred cd t (HasCell mh w)))
    (VerifiedBytecode.runner 4 (starred cd t (HasCell mh w))) (none, ([], (mh, whole t w)))
    (startPre t mh w)

/-- The two parts of the last storage: the storage of the layout after the two writes, and the
frame. -/
example : (ended cd t mh w).left.2 ≡ after t (part t) := by kernel_rfl

example : (ended cd t mh w).right.1 ≡ mh := by kernel_rfl

example : (ended cd t mh w).right.2 ≡ one 7 w := by kernel_rfl

example : (ended cd t mh w).left.2 5 ≡ some (sum t) := by kernel_rfl

example : (ended cd t mh w).left.2 6 ≡ some (t (.slot 6)) := by kernel_rfl

example : (ended cd t mh w).left.2 10 ≡ some (t (.array 10 2) 0) := by kernel_rfl

example : (ended cd t mh w).left.2 11 ≡ some (sum t) := by kernel_rfl

example : (ended cd t mh w).left.2 7 ≡ none := by kernel_rfl

/-- The condition of the slot `5` in the conjunction of the layout at the end, at the key
`5`. -/
def endSlot : some (sum t) ≡ some (sum t) := by
  kernel_exact (ended cd t mh w).px.2.2.px.px 5

example : endSlot cd t mh w ≡ .refl := by kernel_rfl

/-- The condition of the index `1` of the array in the conjunction of the layout at the end,
at its key. -/
def endIndex : some (sum t) ≡ some (sum t) := by
  kernel_exact (ended cd t mh w).px.2.2.qx.px.px 11

example : endIndex cd t mh w ≡ .refl := by kernel_rfl

/-- The evidence of the predicate at the end is its evidence at the start. -/
def endFrame : some w ≡ some w := by kernel_exact (ended cd t mh w).qx.2

example : endFrame cd t mh w ≡ .refl := by kernel_rfl

/-- Projection of a framed storage cell from a `PRSA.Star` over `EvmRes`. -/
private def starCellSnd (k : Nat) {A B : EvmRes → Type} {mh q : Heap Nat Nat}
    (free : {r : EvmRes} → A r → r.2 k ≡ none) (s : PRSA.Star A B (mh, q)) :
    q k ≡ s.right.2 k :=
  Heap.frameCell s.sep.2 (free s.px)

/-- The key `7` has the word of the frame in the last storage. -/
def endKept : after t (whole t w) 7 ≡ some w :=
  (starCellSnd 7 (A := fun r₁ => ([] : List Nat) ≡ [] × (r₁.1 ≡ PRSA.unit) ×
      Layout.Holds lay (tok₂ t) r₁.2)
    (fun h => Layout.holdsFree h.2.2 unowned7) (ended cd t mh w)).trans (ended cd t mh w).qx.2

example : endKept cd t mh w ≡ .refl := by kernel_rfl

end Run

/-! ### 4. Negative checks -/

/-- The run of the code on the frame alone: the read of the slot `5` is a state with no
step. -/
example (mh : Heap Nat Nat) (w : Nat) :
    (VerifiedBytecode.runner 4 (verified cd t) (none, ([], (mh, one 7 w)))).map
        (fun r => r.1) ≡
      some (.inl (.inl .fault)) := by
  kernel_rfl

end

/-- The layout owns the key `5`. -/
example : Layout.Unowned lay 5 → Empty := fun u => u.1.head .refl

/-- A frame with the key `5` does not compose with the storage of the layout. -/
example : True := by
  fail_if_success
    have : (t : State EvmPart) → (w : Nat) →
        PRSA.Sep (part t) (one 5 w) (PMap.set (part t) 5 w) :=
      fun t w => PRSA.comm (PMap.singleSep 5 w (part t) .refl)
  trivial

/-- The key `7` is not a cell of the layout. -/
example : True := by
  fail_if_success
    have : Layout.Access lay := .slot 7 .here
  trivial

end Sonatina.Checks.EvmStorageFrame

/-! ### 5. Axiom audit -/

/-- info: 'Sonatina.evmSemanticsLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmSemanticsLocal

/-- info: 'Sonatina.EvmState.loadStepOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmState.loadStepOk

/-- info: 'Sonatina.EvmState.storeStepOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmState.storeStepOk

/-- info: 'Sonatina.Layout.holdsFree' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.holdsFree

/-- info: 'Sonatina.Checks.EvmStorageFrame.verified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStorageFrame.verified

/-- info: 'Sonatina.Checks.EvmStorageFrame.starred' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStorageFrame.starred

/-- info: 'Sonatina.Checks.EvmStorageFrame.endOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStorageFrame.endOf

/-- info: 'Sonatina.Checks.EvmStorageFrame.keptEnd' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStorageFrame.keptEnd

/-- info: 'Sonatina.Checks.EvmStorageFrame.ended' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStorageFrame.ended

/-- info: 'Sonatina.Checks.EvmStorageFrame.endSlot' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStorageFrame.endSlot

/-- info: 'Sonatina.Checks.EvmStorageFrame.endIndex' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStorageFrame.endIndex

/-- info: 'Sonatina.Checks.EvmStorageFrame.endKept' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStorageFrame.endKept
