import Sonatina.Frontend
import SonatinaExamples.StorageLoop

/-! # Executable storage loops, discarded writes and retained cells -/

set_option autoImplicit false
set_option Elab.async false

namespace Sonatina.Examples.Checks.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Examples.StorageLoop

private def retained : Mem := PMap.single 1 (wordMod + 77)
private def full : Mem := retained.set 0 9

private def sample (n guard : Nat) : Input :=
  ⟨.ofWords 0 0 [n, guard],9,retained,full,
    PMap.singleSep 0 9 retained rfl, (· = .sstore 0),rfl⟩

private def state (q : Nat) := (full q).getD 33

private theorem ready (n b : Nat) : Typed.WordStorage.Refines (sample n b).whole state := by
  intro q v h
  change full q = some v at h
  unfold state
  rw [h]
  rfl

private def preferPair (a : Artifact (Typed.Lower.wordFlag (a := ()))) := if loopReady.val.bytes < a.bytes then 0 else 1
private def twiceCode := compile loopPool preferPair

private def metrics {Γ} {i : Typed.Lower.Input Γ} (a : Artifact i) := ((encode a.code).length,a.peak,a.gas)

/-- Without a reference to exit zero, even a loop needs no destination marker. -/
private def withoutBackEdge (k : Sonatina.Frontend.TCons L T [] [T,T]) := do
  let d := (Sonatina.Frontend.loop (Sonatina.Frontend.const (L := L) (A := T) (.inl .one)) k).closed
  let p ← (Typed.Lower.compileToExceptIn.{_,_,_,_,_,0} compilePure compileEffect ⟨0, by decide⟩
    .empty d.thin d.term (.word,⟨⟩)).toOption
  Typed.assemble p.fragment

theorem noBackEdge :
    withoutBackEdge (Sonatina.Frontend.covar (.there .here)) =
      some [.push ⟨0, by decide⟩ 1, .push0, .mstore, .push ⟨0, by decide⟩ 32, .push0, .ret] ∧
    withoutBackEdge (Sonatina.Frontend.drop (Sonatina.Frontend.perform (.inr .revert)
      Sonatina.Frontend.unit Sonatina.Frontend.absurd)) =
      some [.push ⟨0, by decide⟩ 1, .pop, .push0, .push0, .revert] := by decide +kernel

/-- A captured join pins a word under the aborting code. The handler is
live in the other arm, so the compiler cannot eliminate the capture. -/
private def captured : Command L [T,Bit] [T] :=
  .join (.cut .var (.left .nil)
    (.caseSum (.drop (.cut .unit .nil .covar)) .nil (.left .nil)
      (.drop (.perform (.inr .revert) .unit .nil .absurd))))
    (.right (.left .nil)) (.right .nil) (.drop (.cut .var (.left .nil) .covar))

private def capturedCode :=
  ((Typed.Lower.compileRel.{_,_,_,_,_,0} compilePure compileEffect ⟨0, by decide⟩ Typed.Lower.wordFlag captured).bind
    fun p => Typed.assemble p.fragment).get (by decide +kernel)

theorem noAbortCleanup :
    Machine.run (sample 3 1).cd capturedCode 100 (entry state) =
      some (38,.reverted []) := (rfl)

theorem layouts :
    metrics (Candidate.choose (fun a => a.bytes) loopPool).winner.term = (47,4,none) ∧
    metrics (Candidate.choose preferPair loopPool).winner.term = (70,4,none) := by decide +kernel

set_option backward.match.sparseCases false in
/-- The final two cells are the local counter and the raw, non-normalized
value of the caller's slot. A reverted run returns neither. -/
private def execute (code : List Opcode) (n b : Nat) := do
  let r ← Machine.run (sample n b).cd code (code.length*(n+1)) (entry state)
  match r.2 with
  | .returned data st [] _ _ => some (r.1, some (data, st 0, st 1))
  | .reverted [] => some (r.1, none)
  | _ => none

-- Share the nested equality instance across the suite.
local instance : DecidableEq (Option (Nat × Option (Bytes × Nat × Nat))) := inferInstance

private theorem loopSamples :
    (execute loopCode 0 0 = some (86,some (beBytes 32 0,9,wordMod + 77)) ∧
     execute loopCode 5 0 = some (110841,some (beBytes 32 0,0,wordMod + 77)) ∧
     execute loopCode 10 0 = some (221596,some (beBytes 32 0,0,wordMod + 77))) ∧
    (execute loopCode 0 1 = some (76,none) ∧
     execute loopCode 5 1 = some (110831,none) ∧
     execute loopCode 10 1 = some (221586,none)) := by decide +kernel

theorem runLoop : type_of% loopSamples.1 := loopSamples.1
theorem revertLoop : type_of% loopSamples.2 := loopSamples.2

/-- A real returning run and a rollback after three writes. Both take
the certified two-round implementation. -/
private def dst := Machine.store (Machine.store (Machine.store state 0 2) 0 1) 0 0

private theorem paired :
    Machine.run (sample 3 0).cd twiceCode (twiceCode.length*4) (entry state) =
      some (66539,.returned (beBytes 32 0) dst []) ∧
    Machine.run (sample 3 1).cd twiceCode (twiceCode.length*4) (entry state) =
      some (66529,.reverted []) := ⟨rfl,rfl⟩

theorem pairedLoop :
    execute twiceCode 3 0 = some (66539,some (beBytes 32 0,0,wordMod + 77)) ∧
     execute twiceCode 3 1 = some (66529,none) := by
  unfold execute
  rw [paired.1,paired.2]
  exact ⟨rfl,rfl⟩

private theorem returnedRun :
    Machine.Ends (sample 3 0).cd twiceCode (entry state) 66539 (.returned (beBytes 32 0) dst []) :=
  Machine.run_sound (twiceCode.length*4) _ _ _ paired.1

private theorem revertedRun :
    Machine.Ends (sample 3 1).cd twiceCode (entry state) 66529 (.reverted []) :=
  Machine.run_sound (twiceCode.length*4) _ _ _ paired.2

def returnedTicket : Ticket (sample 3 0) state (.returned (beBytes 32 0) dst []) :=
  receipt loopPool preferPair _ _ (ready 3 0) rfl returnedRun

def revertedTicket : Ticket (sample 3 1) state (.reverted []) :=
  receipt loopPool preferPair _ _ (ready 3 1) rfl revertedRun

/-- Revert exposes no storage. Its terminal postcondition alone cannot
determine how many writes the source performed. -/
theorem otherCount : ∃ r : Ticket (sample 3 1) state (.reverted []), r.writes ≠ 3 :=
  ⟨{ revertedTicket with writes := 4 }, by decide⟩

theorem writeCounts : returnedTicket.writes = 3 ∧ revertedTicket.writes = 3 :=
  ⟨receiptWrites loopPool preferPair _ _ (ready 3 0) rfl returnedRun,
   receiptWrites loopPool preferPair _ _ (ready 3 1) rfl revertedRun⟩

/-- The byte-minimum certified program has a finite worst-case budget. -/
theorem collapseWins :
    metrics (Candidate.choose (fun a => a.bytes) collapsePool).winner.term =
      (33,3,some 22177) := by decide +kernel

private def skipWrite : Term [T,Bit] :=
  .full (.cut .var (.left (.right .nil)) (.drop (.cut .var (.left .nil) finish)))

/-- The same guard and return word cannot conceal a missing final write.
Slot zero starts at nine and the one-trip loop sets it to zero. -/
theorem missingFinalWrite :
    ¬ Contextual.Equivalent (tests Typed.Lower.wordFlag) (.full count) skipWrite := by
  intro h
  let x := sample 1 0
  let v := verify (Heap.PointsTo.single 0 x.old) x.n x.bound x.flag
  obtain ⟨o,path,post⟩ := v.total evidence
  have visible : observes 0 (count.eval relation (Typed.Lower.inputs x.cd) x.sent)
      (finalView x.old x.n x.flag 0) :=
    ⟨o,⟨path⟩,(Receipt.summary post).down 0⟩
  obtain ⟨r,⟨wrong⟩,eq⟩ := ((h (⟨x,rfl⟩,0)).2 _).mp visible
  cases wrong.down.down
  cases eq

theorem deadStore :
    metrics rollbackReady.val = (7,2,some 22109) ∧
    metrics (Candidate.choose (fun a => a.bytes) rollbackPool).winner.term = (3,2,some 4) ∧
     execute rollbackCode 0 0 = some (22109,none) ∧ execute deadCode 0 0 = some (4,none) := by decide +kernel

theorem bothConfined (x : Input) (st : Nat → Nat) (ref : Typed.WordStorage.Refines x.whole st)
    (write : x.grants (.sstore 0)) :
    (∃ g, Machine.EndsIn x.cd rollbackCode x.allowed (entry st) g (.reverted [])) ∧
    (∃ g, Machine.EndsIn x.cd deadCode x.allowed (entry st) g (.reverted [])) := by
  obtain ⟨_,_,g,_,owned⟩ := runRollback [] (fun a => a.bytes) x st ref write
  obtain ⟨_,_,h,_,dead⟩ := runRollback rollbackPool (fun a => a.bytes) x st ref write
  exact ⟨⟨g,owned⟩,⟨h,dead⟩⟩

/-- Static permissions reject the original even when the write will be rolled back. -/
theorem staticRejected (policy : Access → Prop) (readOnly : ∀ k, ¬ policy (.sstore k))
    (cd : CallData) (st : Storage) (g : Nat) (out : Outcome) :
    ¬ Machine.EndsIn cd rollbackCode policy (entry st) g out := by
  have path : Machine.Reaches cd rollbackCode (entry st) 5 ⟨2,[0,1],World.entry st⟩ :=
    .step (m' := ⟨1,[1],World.entry st⟩) (g := 2) rfl (.step (g := 0) rfl (.refl _))
  exact fun run => readOnly 0 (run.atReach path rfl)

/-- A store aimed at the retained slot fails at admission. -/
def rejected {tot : Bool} {Q : Result → Type} :
    Command.VerifyIn ops spec tot abortIn Q (writeAbort .one) ⟨⟩ (sample 0 0).sent → Empty :=
  noFrameWrite rfl

/-- Reject the alternative at the observation on raw commands, before
assembly or a ranking could conceal its unauthorized write. -/
theorem wrongSlotRejected :
    ¬ Contextual.Equivalent (tests .empty) (stopped (writeAbort .zero)) (stopped (writeAbort .one)) := by
  intro eq
  have safe := (verifyWriteAbort (Heap.PointsTo.single 0 9)).weaken
  obtain ⟨h⟩ := (eq (⟨sample 0 0,rfl⟩,1)).1.mp ⟨safe.mapQ (fun _ _ => ())⟩
  exact (rejected h).elim

theorem faultBeforeRollback :
    (writeAbort .one).eval (ElgotModel.fuel machine ops) ⟨⟩ (sample 0 0).sent 0 =
      some (.inl (.inl ())) := (rfl)

theorem unsafeReverts : execute unsafeCode 0 0 = some (22110,none) := by decide +kernel

private def aboutToStore (st : Nat → Nat) : Machine := ⟨2,[1,1],World.entry st⟩

private theorem prefixPath (cd : CallData) (st : Nat → Nat) :
    Machine.Reaches cd unsafeCode (entry st) 6 (aboutToStore st) :=
  .step (m' := ⟨1,[1],World.entry st⟩) (g := 3) rfl (.step (g := 0) rfl (.refl _))

/-- The final rollback hides the mutation, but the prefix already
names the caller's address. No amount of fuel can repair that access. -/
theorem notConfined (x : Input) (st : Nat → Nat) (fuel : Nat) :
    ¬ Machine.Confined x.cd unsafeCode x.allowed fuel (entry st) :=
  fun h => (h.atReach (prefixPath x.cd st) (k := .sstore 1) rfl).1.1 rfl

theorem noEnd (x : Input) (st : Nat → Nat) (g : Nat) (out : Outcome) :
    ¬ Machine.EndsIn x.cd unsafeCode x.allowed (entry st) g out :=
  fun h => (h.atReach (prefixPath x.cd st) (k := .sstore 1) rfl).1.1 rfl

end Sonatina.Examples.Checks.StorageLoop
