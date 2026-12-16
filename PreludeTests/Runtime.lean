import Prelude

/-! Machines, and specifications of an interface with a runtime. -/

set_option autoImplicit false
set_option genInjectivity false

open Prelude Container

namespace PreludeTests.Runtime

/-- Test fixture: a single mutable cell container and its machine. -/
inductive CellOp (A : Type) : Type where
  | get
  | put (a : A)

def cell (A : Type) : Container.{0, 0} where
  Shape := CellOp A
  Pos
    | .get => A
    | .put _ => PUnit

def cellMachine (A : Type) (E : Type) : Machine (cell A) A E
  | (.get, a) => .inr (a, a)
  | (.put b, _) => .inr (⟨⟩, b)

/-- The interface of the program: one call that returns a number. -/
abbrev Tick : Container.{0, 0} := ⟨Unit, fun _ => Nat⟩

/-- Read the counter, write its successor, and return the value of the read. -/
def tick : Impl Tick (cell Nat) := fun _ =>
  .request .get fun (s : Nat) => .request (.put (s + 1)) fun _ => .pure s

/-- The machine of the program has the value of the read, and the successor as its next
runtime. -/
theorem tickRun (s : Nat) : Machine.impl tick (cellMachine Nat Empty) ((), s) = .inr (s, s + 1) :=
  rfl

/-! The state invariant. -/

/-- A write has the invariant at its value, and a read gives the invariant at its response. -/
def Invariant (S : Type) (T : S → Type) : DepPoly.{0, 0, 0, 0} (cell S) where
  Pre
    | .get => Unit
    | .put s => T s
  Post
    | .get, _, s => T s
    | .put _, _, _ => Unit

/-- The machine has evidence of the specification with the invariant of the runtime. -/
def invariant (S : Type) (T : S → Type) :
    Evidence ((Invariant S T).invariant T (fun _ : Empty => Empty)) (cellMachine S Empty)
  | (.get, _), (t, _) => ⟨(t, t)⟩
  | (.put _, _), (_, t') => ⟨((), t')⟩

/-- The invariant: the state is a lower bound plus a number. -/
abbrev AtLeast (b : Nat) (s : Nat) : Type := { d : Nat // s = b + d }

/-- The evidence of the program for the state invariant. The write has the invariant at the
successor, from the invariant at the read. -/
def tickInvariant (b : Nat) :
    FreeDep (Invariant Nat (AtLeast b)) (fun r => AtLeast b r) (tick ()) :=
  .request () fun _ t =>
    .request ⟨t.1 + 1, congrArg (fun k => k + 1) t.2⟩ fun _ _ => .pure t

/-- The evidence at the result of the run on the machine: the invariant at the returned value,
and the invariant at the last runtime. -/
def tickOutcome (b d : Nat) :=
  FreeDep.run (invariant Nat (AtLeast b))
    ((tickInvariant b).thread (Z := fun _ : Empty => Empty) (b + d) ⟨d, rfl⟩)

/-- The invariant at the last runtime has one more than the number of the first runtime, for
an arbitrary bound and an arbitrary number. -/
theorem tickOutcomeLast (b d : Nat) : (tickOutcome b d).down.2.1 = d + 1 := rfl

theorem tickOutcomeValue (b d : Nat) : (tickOutcome b d).down.1.1 = d := rfl

/-! A specification of two runtimes. -/

/-- The response is the runtime before the call, and the runtime after it is its successor. -/
def tickSpec : DepPoly.{0, 0, 0, 0} (Tick.runtime Nat Empty) where
  Pre _ := Unit
  Post a _ b := PLift (b = .inr (a.2, a.2 + 1))

/-- The program is a verified implementation of the specification, with the graph of the
machine as the assumption on each call. -/
def tickDep : ImplDep tickSpec (cellMachine Nat Empty).graph (Impl.thread tick) := fun _ _ =>
  .request ⟨⟩ fun b post =>
    match b, post with
    | _, ⟨rfl⟩ =>
        .request ⟨⟩ fun b' post' =>
          match b', post' with
          | _, ⟨rfl⟩ => .pure ⟨rfl⟩

/-- The machine of the program has evidence of the specification: the run of the verified
implementation with the machine, which has evidence of its graph. -/
def tickEvidence : Evidence tickSpec (Machine.impl tick (cellMachine Nat Empty)) :=
  tickDep.run (cellMachine Nat Empty).graphEvidence

/-- The evidence computes: it is the reflexivity at each runtime. -/
theorem tickEvidenceRefl (s : Nat) : tickEvidence ((), s) () = ⟨rfl⟩ := rfl

/-! The laws of the run on a machine. -/

/-- The rest after the first call: one more call, and the sum of the two responses. -/
def second (a : Nat) : Free Tick Nat := (Free.call ()).bind fun b => .pure (a + b)

/-- Two calls of the program, and the sum of the two responses. -/
def twice : Free Tick Nat := (Free.call ()).bind second

/-- The machine of the program. -/
abbrev tickMachine : Machine Tick Nat Empty := Machine.impl tick (cellMachine Nat Empty)

/-- The last runtime of a result. -/
def last : Empty ⊕ (Nat × Nat) → Nat
  | .inr b => b.2

/-- The run of the two calls, for an arbitrary runtime. -/
theorem twiceRun (s : Nat) : tickMachine.run twice s = .inr (s + (s + 1), s + 2) := rfl

/-- The equality of the run of a bind is consumed through a dependent payload, for an arbitrary
runtime. -/
theorem twiceRunBind (s : Nat) :
    (Eq.rec (motive := fun out _ => Fin (last out + 1)) ⟨s + 2, Nat.lt_succ_self _⟩
      (Machine.runBind tickMachine second (Free.call ()) s)).val = s + 2 := rfl

/-- The equality of the run of a substitution: the run of the substituted computation on the
machine of the state effect, and the run of the computation on the machine of the program. -/
theorem twiceRunSubst (s : Nat) :
    (Eq.rec (motive := fun out _ => Fin (last out + 1)) ⟨s + 2, Nat.lt_succ_self _⟩
      (Machine.runSubst tick (cellMachine Nat Empty) twice s)).val = s + 2 := rfl

/-- The interface of the computation: one call that returns a number. -/
abbrev Pair : Container.{0, 0} := ⟨Unit, fun _ => Nat⟩

/-- The computation as an implementation by calls of the program. -/
def pair : Impl Pair Tick := fun _ => twice

/-- The machine of the composite is the machine of the first implementation on the machine of
the program. -/
theorem pairTrans (s : Nat) :
    (Eq.rec (motive := fun out _ => Fin (last out + 1)) ⟨s + 2, Nat.lt_succ_self _⟩
      (Machine.implTrans pair tick (cellMachine Nat Empty) ((), s))).val = s + 2 := rfl

/-- The machine of the implementation with one call is the machine. -/
theorem tickId (s : Nat) :
    (Eq.rec (motive := fun out _ => Fin (last out + 1)) ⟨s + 1, Nat.lt_succ_self _⟩
      (Machine.implId tickMachine ((), s))).val = s + 1 := rfl

/-- The evidence of one call of the program, for the specification of two runtimes. -/
def callDep (s : Nat) :
    FreeDep tickSpec (fun out => PLift (out = .inr (s, s + 1))) ((Free.call (C := Tick) ()).thread s) :=
  .request () fun b post =>
    match b, post with
    | _, ⟨rfl⟩ => .pure ⟨rfl⟩

/-- The evidence of the two calls, by the law of a bind. The rest receives the response and
the runtime of the first call. -/
def twiceDep (s : Nat) :
    FreeDep tickSpec (fun out => PLift (out = .inr (s + (s + 1), s + 2))) (twice.thread s) :=
  FreeDep.threadBind (callDep s) fun b post =>
    match b, post with
    | _, ⟨rfl⟩ =>
        FreeDep.threadBind (f := fun b => .pure (s + b)) (callDep (s + 1)) fun b' post' =>
          match b', post' with
          | _, ⟨rfl⟩ => .pure ⟨rfl⟩

/-- The evidence moves along the law of a substitution, to the calls of the state effect. The
run on the machine of the state effect gives the result of the two calls. -/
def twiceEvidence (s : Nat) :
    PLift ((cellMachine Nat Empty).run (twice.subst tick) s = .inr (s + (s + 1), s + 2)) :=
  FreeDep.run (cellMachine Nat Empty).graphEvidence ((twiceDep s).threadSubst tickDep)

/-- The evidence computes: it is the reflexivity at each runtime. -/
theorem twiceEvidenceRefl (s : Nat) : twiceEvidence s = ⟨rfl⟩ := rfl

/-! The sources of a verified implementation with a runtime. -/

/-- The program is a verified implementation between the graphs of the two machines. -/
def tickGraph : ImplDep tickMachine.graph (cellMachine Nat Empty).graph (Impl.thread tick) :=
  ImplDep.graph (Impl.thread tick) (cellMachine Nat Empty)

/-- Its run with the machine of the state effect is the evidence of the graph of the machine
of the program. -/
theorem tickGraphRefl (s : Nat) :
    tickGraph.run (cellMachine Nat Empty).graphEvidence ((), s) ⟨⟩ = ⟨rfl⟩ := rfl

/-- The specification of the program for the state invariant: the response has the
invariant. -/
def tickBound (b : Nat) : DepPoly.{0, 0, 0, 0} Tick where
  Pre _ := Unit
  Post _ _ r := AtLeast b r

/-- The program is a verified implementation for the state invariant. -/
def tickBoundDep (b : Nat) : ImplDep (tickBound b) (Invariant Nat (AtLeast b)) tick :=
  fun _ _ => tickInvariant b

/-- The verified implementation with a runtime, on the machine of the state effect: the machine
of the program has evidence of the specification with the invariant of the runtime. -/
def tickBoundEvidence (b : Nat) :
    Evidence ((tickBound b).invariant (AtLeast b) (fun _ : Empty => Empty)) tickMachine :=
  (tickBoundDep b).thread.run (invariant Nat (AtLeast b))

/-- The invariant at the next runtime, for an arbitrary bound and an arbitrary number. -/
theorem tickBoundLast (b d : Nat) :
    (tickBoundEvidence b ((), b + d) (⟨d, rfl⟩, ())).down.2.1 = d + 1 := rfl

/-- A specification of the program whose precondition is one level above its postcondition. A
witness of the precondition is a family of types on the numbers, with an element at each
number that has the invariant. The postcondition is the family at the response. -/
def tickFamily (b : Nat) : DepPoly.{0, 0, 1, 0} Tick where
  Pre _ := (P : Nat → Type) × ((r : Nat) → AtLeast b r → P r)
  Post _ pre r := pre.1 r

/-- The program is a verified implementation of it for the state invariant: the element at the
value of the read, from the invariant at that value. -/
def tickFamilyDep (b : Nat) : ImplDep (tickFamily b) (Invariant Nat (AtLeast b)) tick :=
  fun _ pre =>
    .request () fun r t =>
      .request ⟨t.1 + 1, congrArg (fun k => k + 1) t.2⟩ fun _ _ => .pure (pre.2 r t)

/-- The verified implementation with a runtime. The specification with the invariant of the
runtime has its precondition at the level of the family, and its postcondition at the level of
the invariant. -/
def tickFamilyEvidence (b : Nat) :
    Evidence ((tickFamily b).invariant (AtLeast b) (fun _ : Empty => Empty)) tickMachine :=
  (tickFamilyDep b).thread.run (invariant Nat (AtLeast b))

/-- The element of the family of the witness at the response has the number of the invariant
at the read, for an arbitrary bound and an arbitrary number. -/
theorem tickFamilyValue (b d : Nat) :
    (tickFamilyEvidence b ((), b + d)
      (⟨d, rfl⟩, ⟨fun _ => Nat × Nat, fun r t => (t.1, r)⟩)).down.1 = (d, b + d) := rfl

/-! The congruence of a machine. -/

/-- Two writes, and then a read. -/
def writeTwice (a b : Nat) : Free (cell Nat) Nat :=
  .request (.put a) fun _ => .request (.put b) fun _ => .request .get .pure

/-- One write, and then the value. -/
def writeOnce (b : Nat) : Free (cell Nat) Nat := .request (.put b) fun _ => .pure b

/-- The two computations have different calls, and one run from each runtime. -/
theorem written (a b : Nat) :
    (cellMachine Nat Empty).congruence.Rel (writeTwice a b) (writeOnce b) := fun _ => rfl

/-- A call keeps the congruence: a read, and then each of the two computations. -/
theorem readFirst (b : Nat) :
    (cellMachine Nat Empty).congruence.Rel (.request .get fun s => writeTwice s b)
      (.request .get fun _ => writeOnce b) :=
  (cellMachine Nat Empty).congruence.request .get fun s => written s b

/-- The equality of the two runs is consumed through a dependent payload, for an arbitrary
value and an arbitrary runtime. -/
theorem readFirstLast (b s : Nat) :
    (Eq.rec (motive := fun out _ => Fin (last out + 1)) ⟨b, Nat.lt_succ_self _⟩
      (readFirst b s)).val = b := rfl

/-- Agreement after the substitution of the program gives one run on the machine of the
program. -/
theorem twiceOfSubst (s : Nat) :
    (Eq.rec (motive := fun out _ => Fin (last out + 1)) ⟨s + 2, Nat.lt_succ_self _⟩
      (Machine.runOfSubst tick (cellMachine Nat Empty) ((Free.Congruence.subst tick).refl twice) s)).val =
      s + 2 := rfl

/-! The unit runtime. -/

/-- The evidence of the program for the state invariant, as evidence of the program with the
unit runtime. -/
def tickStill (b : Nat) :=
  FreeDep.toStill (tick ()) (tickInvariant b)

theorem tickStillBack (b : Nat) : FreeDep.ofStill (tick ()) (tickStill b) = tickInvariant b := rfl

/-- The specification with the unit runtime of a specification whose precondition is one level
above its postcondition. -/
def tickFamilyStill (b : Nat) : DepPoly.{0, 0, 1, 0} (Tick.runtime PUnit Empty) :=
  (tickFamily b).still

/-- The evidence of one call for that specification, with the unit runtime. -/
def tickFamilyStillEvidence (b : Nat) (pre : (tickFamily b).Pre ()) :
    FreeDep (tickFamily b).still (Still ((tickFamily b).Post () pre))
      ((Free.call (C := Tick) ()).thread PUnit.unit) :=
  FreeDep.toStill (t := tickFamily b) (Q := (tickFamily b).Post () pre) (Free.call ())
    (FreeDep.call (r := tickFamily b) () pre)

theorem tickFamilyStillCall (b : Nat) (pre : (tickFamily b).Pre ()) (r : Nat) (post : pre.1 r) :
    ((tickFamilyStillEvidence b pre).parts.2 (.inr (r, .unit)) post).result = post := rfl

/-! ### Stopping runtime (`E := Unit`), `PreservesInv.run`, and `congruenceOn_rel` -/

def stopMachine : Machine Tick Nat Unit
  | ((), 0) => .inl ()
  | ((), n + 1) => .inr (n, n)

def stopSpec : DepPoly Tick where
  Pre _ := Unit
  Post _ _ _ := Unit

def stopImpl : Impl Tick Tick := fun _ => .request () fun x => .pure x

def stopProg : Free Tick Nat := .request () fun x => .request () fun y => .pure (x + y)

def stopProgDep : FreeDep stopSpec (fun _ => Unit) stopProg :=
  .request () fun _ _ => .request () fun _ _ => .pure ()

def stopImplDep : ImplDep stopSpec stopSpec stopImpl :=
  fun _ _ => .request () fun _ _ => .pure ()

def stopMachineEv : Evidence (stopSpec.invariant (fun _ => Unit) (fun _ => Unit)) stopMachine
  | ((), 0), _ => .up ()
  | ((), _ + 1), _ => .up ((), ())

theorem stopExecZeroRefl : stopMachine.exec stopProg 0 = .inl () := rfl

theorem stopExecStepZeroRefl : stopMachine.exec (stopProg.subst stopImpl) 1 = .inl () := rfl

theorem stopThreadZeroRunRefl :
    FreeDep.run stopMachineEv (FreeDep.threadSubst stopImplDep.thread (stopProgDep.thread 0 ())) =
      ULift.up () := rfl

theorem stopThreadOneRunRefl :
    FreeDep.run stopMachineEv (FreeDep.threadSubst stopImplDep.thread (stopProgDep.thread 1 ())) =
      ULift.up () := rfl

def nextMachine : Machine Tick Nat Empty
  | ((), s) => .inr (s, s + 1)

def PosNat (s : Nat) : Type := { w : Nat // s = w + 1 }

def nextPreservesPos : nextMachine.PreservesInv PosNat
  | (), _, inv => ⟨inv.1 + 1, congrArg Nat.succ inv.2⟩

theorem nextPreservesRunRefl (a : Nat) :
    (Machine.PreservesInv.run nextPreservesPos twice (s := a + 1) ⟨a, rfl⟩).1 = a + 2 :=
  rfl

def nextEqv (α : Type) : Free.Congruence Tick α :=
  nextMachine.congruenceOn PosNat nextPreservesPos
    (fun o₁ o₂ => o₁ = o₂) (fun _ => rfl) (fun e => e.symm) (fun e₁ e₂ => e₁.trans e₂)

theorem nextCongrTwo :
    (nextEqv Nat).Rel (.request () fun x => .pure x) (.request () fun x => .pure x) :=
  (nextEqv Nat).refl _

theorem nextCongrRelRefl (a : Nat) :
    nextMachine.run (.request () fun x => .pure x) (a + 1) =
      nextMachine.run (.request () fun x => .pure x) (a + 1) :=
  nextMachine.congruenceOn_rel PosNat nextPreservesPos
    (fun o₁ o₂ => o₁ = o₂) (fun _ => rfl) (fun e => e.symm) (fun e₁ e₂ => e₁.trans e₂)
    nextCongrTwo (a + 1) ⟨a, rfl⟩

end PreludeTests.Runtime

/-- info: 'PreludeTests.Runtime.tickStillBack' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.tickStillBack

/-- info: 'PreludeTests.Runtime.tickFamilyStillCall' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.tickFamilyStillCall

/-- info: 'PreludeTests.Runtime.tickOutcomeLast' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.tickOutcomeLast

/-- info: 'PreludeTests.Runtime.tickEvidenceRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.tickEvidenceRefl

/-- info: 'PreludeTests.Runtime.twiceRunBind' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.twiceRunBind

/-- info: 'PreludeTests.Runtime.twiceRunSubst' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.twiceRunSubst

/-- info: 'PreludeTests.Runtime.pairTrans' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.pairTrans

/-- info: 'PreludeTests.Runtime.tickId' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.tickId

/-- info: 'PreludeTests.Runtime.twiceEvidenceRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.twiceEvidenceRefl

/-- info: 'PreludeTests.Runtime.tickGraphRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.tickGraphRefl

/-- info: 'PreludeTests.Runtime.tickBoundLast' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.tickBoundLast

/-- info: 'PreludeTests.Runtime.tickFamilyValue' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.tickFamilyValue

/-- info: 'PreludeTests.Runtime.readFirstLast' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.readFirstLast

/-- info: 'PreludeTests.Runtime.twiceOfSubst' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.twiceOfSubst

/-- info: 'PreludeTests.Runtime.stopThreadZeroRunRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.stopThreadZeroRunRefl

/-- info: 'PreludeTests.Runtime.stopThreadOneRunRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.stopThreadOneRunRefl

/-- info: 'PreludeTests.Runtime.nextPreservesRunRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.nextPreservesRunRefl

/-- info: 'PreludeTests.Runtime.nextCongrRelRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Runtime.nextCongrRelRefl
