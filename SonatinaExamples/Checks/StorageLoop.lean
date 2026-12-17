import SonatinaExamples.StorageLoop

/-! # Executable storage loops, discarded writes and retained cells -/

set_option autoImplicit false
set_option genInjectivity false
set_option Elab.async false

namespace Sonatina.Examples.Checks.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Examples.StorageLoop

private def retained : Mem := PMap.single 1 (wordMod + 77)
private def full : Mem := retained.set 0 9

private def sample (n guard : Nat) : Input :=
  ⟨.ofWords 0 0 [n, guard],9,retained,full,
    PMap.singleSep 0 9 retained rfl⟩

private def state (q : Nat) := (full q).getD 33

private theorem ready (n b : Nat) : Storage.Refines (sample n b).whole state := by
  intro q v h
  change full q = some v at h
  unfold state
  rw [h]
  rfl

private def preferPair (a : Artifact) := if loopReady.val.bytes < a.bytes then 0 else 1
private def twiceCode := compile loopPool preferPair

private def metrics (a : Artifact) := ((encode a.code).length,a.peak,a.gas)

/-- Without a reference to exit zero, even a loop needs no destination marker. -/
private def withoutBackEdge (k : Consumer L T [T,T] []) := do
  let p ← Typed.Lower.compileRel compilePure compileEffect ⟨0, by decide⟩ closed
    (.loop (.const .one) k)
  Typed.assemble p.fragment

theorem noBackEdge :
    withoutBackEdge (.covar (.there .here)) =
      some [.push ⟨0, by decide⟩ 1, .push0, .mstore, .push ⟨0, by decide⟩ 32, .push0, .ret] ∧
    withoutBackEdge (.drop (.perform .revert .unit .nil .absurd)) =
      some [.push ⟨0, by decide⟩ 1, .pop, .push0, .push0, .revert] := by decide +kernel

/-- Materialize the operand to exercise termination above a nonempty stack. -/
private def withWord : Typed.Lower.EffectCompiler runtime
  | _, _, .store, _ => none
  | _, _, .revert, _ => some ⟨.word, .zero⟩

theorem noAbortCleanup :
    ((Typed.Lower.compileRel compilePure withWord ⟨0, by decide⟩ closed abort).bind
      fun p => Typed.assemble p.fragment) = some [.push0,.push0,.push0,.revert] := by decide +kernel

theorem layouts :
    metrics (Candidate.choose Artifact.bytes loopPool).winner.term = (47,4,none) ∧
    metrics (Candidate.choose preferPair loopPool).winner.term = (70,4,none) := by decide +kernel

set_option backward.match.sparseCases false in
/-- The final two cells are the local counter and the raw, non-normalized
value of the caller's slot. A reverted run returns neither. -/
private def execute (code : List Opcode) (n b : Nat) := do
  let r ← Machine.run (sample n b).cd code (code.length*(n+1)) (entry state)
  match r.2 with
  | .returned data st [] => some (r.1, some (data, st 0, st 1))
  | .reverted [] => some (r.1, none)
  | _ => none

theorem runLoop :
    execute loopCode 0 0 = some (86,some (beBytes 32 0,9,wordMod + 77)) ∧
    execute loopCode 5 0 = some (110841,some (beBytes 32 0,0,wordMod + 77)) ∧
    execute loopCode 10 0 = some (221596,some (beBytes 32 0,0,wordMod + 77)) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem revertLoop :
    execute loopCode 0 1 = some (76,none) ∧
    execute loopCode 5 1 = some (110831,none) ∧
    execute loopCode 10 1 = some (221586,none) := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem pairedLoop :
    execute twiceCode 3 0 = some (66539,some (beBytes 32 0,0,wordMod + 77)) ∧
    execute twiceCode 3 1 = some (66529,none) := by decide +kernel

/-- A real returning run and a rollback after three writes. Both take
the certified two-round implementation. -/
private def dst := Machine.store (Machine.store (Machine.store state 0 2) 0 1) 0 0

private theorem returnedRun :
    Machine.Ends (sample 3 0).cd twiceCode (entry state) 66539 (.returned (beBytes 32 0) dst []) :=
  Machine.run_sound (twiceCode.length*4) _ _ _ rfl

private theorem revertedRun :
    Machine.Ends (sample 3 1).cd twiceCode (entry state) 66529 (.reverted []) :=
  Machine.run_sound (twiceCode.length*4) _ _ _ rfl

def returnedTicket : Ticket (sample 3 0) state (.returned (beBytes 32 0) dst []) :=
  receipt loopPool preferPair _ _ (ready 3 0) returnedRun

def revertedTicket : Ticket (sample 3 1) state (.reverted []) :=
  receipt loopPool preferPair _ _ (ready 3 1) revertedRun

/-- Revert exposes no storage. Its terminal postcondition alone cannot
determine how many writes the source performed. -/
theorem otherCount : ∃ r : Ticket (sample 3 1) state (.reverted []), r.writes ≠ 3 :=
  ⟨{ revertedTicket with writes := 4 }, by decide⟩

theorem writeCounts : returnedTicket.writes = 3 ∧ revertedTicket.writes = 3 :=
  ⟨receiptWrites loopPool preferPair _ _ (ready 3 0) returnedRun,
   receiptWrites loopPool preferPair _ _ (ready 3 1) revertedRun⟩

theorem deadStore :
    metrics rollbackReady.val = (7,2,some 22109) ∧
    metrics (Candidate.choose Artifact.bytes rollbackPool).winner.term = (3,2,some 4) ∧
    execute rollbackCode 0 0 = some (22109,none) ∧ execute deadCode 0 0 = some (4,none) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem bothConfined (x : Input) (st : Nat → Nat) (ref : Storage.Refines x.whole st) :
    (∃ g, Machine.EndsIn x.cd rollbackCode x.allowed (entry st) g (.reverted [])) ∧
    (∃ g, Machine.EndsIn x.cd deadCode x.allowed (entry st) g (.reverted [])) := by
  obtain ⟨_,g,_,owned⟩ := runRollback [] Artifact.bytes x st ref
  obtain ⟨_,h,_,dead⟩ := runRollback rollbackPool Artifact.bytes x st ref
  exact ⟨⟨g,owned⟩,⟨h,dead⟩⟩

/-- A store aimed at the retained slot fails at admission. -/
def rejected {Q : Result → Type} :
    Command.Verify ops spec Q (writeAbort .one) ⟨⟩ (sample 0 0).sent → Empty :=
  noFrameWrite rfl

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
  fun h => (h.atReach (prefixPath x.cd st) (k := .sstore 1) rfl).1 rfl

theorem noEnd (x : Input) (st : Nat → Nat) (g : Nat) (out : Outcome) :
    ¬ Machine.EndsIn x.cd unsafeCode x.allowed (entry st) g out :=
  fun h => (h.atReach (prefixPath x.cd st) (k := .sstore 1) rfl).1 rfl

end Sonatina.Examples.Checks.StorageLoop
