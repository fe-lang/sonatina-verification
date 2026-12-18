import Sonatina.Frontend
import SonatinaExamples.Storage

/-!
# Executing the storage candidates

The same calldata words are used by the admission, the alias check and
the compiled bytecode. The caller retains a nonempty disjoint frame.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Sonatina.Examples.Checks.Storage

open Sonatina.Typed.WordStorage (Refines)
open Prelude Sonatina.Sequent Sonatina.Examples.Storage Sonatina.Binding

/-- Both storage candidates require interaction, and both have a finite request tree. -/
theorem storageAcyclic :
    let check := fun d : Term =>
      (@decide _ d.term.val.decidePure, @decide _ d.term.val.decideAcyclic)
    check original = (false, true) ∧ check eliminated = (false, true) := by decide +kernel

private def calldata (a b c : Nat) : CallData :=
  .ofWords 0 0 [a, b, c]

private def frame : Mem := PMap.single 2 19
private def sent : Mem := (PMap.single (A := fun _ : Nat => Nat) 0 13).set 1 (wordMod + 37)
private def whole : Mem := (frame.set 0 13).set 1 (wordMod + 37)

private def sample : Input :=
  ⟨calldata wordMod (wordMod + 1) 0, sent, frame, whole,
   PMap.setSep (PMap.singleSep (A := fun _ : Nat => Nat) 0 13 frame rfl) 1 (wordMod + 37) rfl,rfl⟩

private def admission (ticket : Nat) : Admission sample :=
  ⟨rfl, by decide, 13, wordMod + 37, rfl, rfl, ticket⟩

private def state (q : Nat) := (whole q).getD (wordMod + 7)

private theorem initial : Refines sample.whole state := by
  intro q v h
  change whole q = some v at h
  unfold state
  rw [h]
  rfl

set_option backward.match.sparseCases false in
/-- Measure assembled opcodes and actual machine charges independently of
the lowering bound. The final three entries count reads and writes, then gas. -/
private def metrics (d : Program) := do
  let a ← (prepare d).toOption
  let out ← Machine.run sample.cd a.val.code a.val.code.length (entry state)
  let .returned _ _ [] _ _ := out.2 | none
  let reads := a.val.code.filter fun op => match op with | Opcode.sload => true | _ => false
  let writes := a.val.code.filter fun op => match op with | Opcode.sstore => true | _ => false
  return ((encode a.val.code).length, a.val.peak, a.val.gas, reads.length, writes.length, out.1)

theorem originalCosts : metrics baseline = some (23, 4, 46344, 1, 2, 46344) := by decide +kernel
theorem eliminatedCosts : metrics deletion.term = some (17, 3, 24233, 1, 1, 24233) := by decide +kernel

theorem savings :
    first.gas - (select (fun a => a.gas)).winner.term.gas = 22111 ∧
    first.bytes - (select (fun a => a.gas)).winner.term.bytes = 6 := by decide +kernel

theorem gasChoice : (select (fun a => a.gas)).winner.term.source.val = eliminated := (rfl)
theorem bytesChoice : (select (fun a => a.bytes)).winner.term.source.val = eliminated := (rfl)
/-- Pricing from cached sizes bounds the actual emitted bytes for any pool. -/
theorem minimumBytes (pool : List Eligible) :
    (encode (compile pool (fun a => a.bytes))).length ≤ (encode first.code).length := by
  unfold compile
  rw [Driver.Artifact.encodedBytes, first.encodedBytes]
  exact (Candidate.choose (fun a => a.bytes) pool).least _ .here

theorem keepSource : (select (fun _ => 0)).winner.term.source.val = original := (rfl)

set_option backward.match.sparseCases false in
/-- Gas, returned words, two owned slots, and one retained slot. -/
private def path (cd : CallData) (d : Term) := do
  let code ← (emit d).toOption
  let execution ← Machine.run cd code code.length (entry state)
  let .returned data st [] _ _ := execution.2 | none
  return (execution.1, data, st 0, st 1, st 2)

private def aliasLoad := calldata 0 wordMod 0
private def noOverwrite := calldata 0 1 1

theorem aliasRefuted : ¬ Need aliasLoad :=
  fun h => ((aliasCriterion aliasLoad).mp h).2 rfl

theorem overwriteRefuted : ¬ Need noOverwrite :=
  fun h => (by decide : i noOverwrite ≠ k noOverwrite) ((aliasCriterion noOverwrite).mp h).1

theorem rejectAlias (pool : List Eligible) (cost : Artifact → Nat) :
    compileFor pool cost aliasLoad = none ∧ compileFor pool cost noOverwrite = none :=
  ⟨rfl, rfl⟩

-- Share the nested equality instance across the suite.
local instance : DecidableEq (Option (Nat × Bytes × Nat × Nat × Nat)) := inferInstance

private theorem runs :
    (path sample.cd original = some (46344, beBytes 32 37, 0, wordMod + 37, 19) ∧
     path sample.cd eliminated = some (24233, beBytes 32 37, 0, wordMod + 37, 19)) ∧
    ((path aliasLoad original = some (46344, beBytes 32 1, 0, wordMod + 37, 19) ∧
     path aliasLoad eliminated = some (24233, beBytes 32 13, 0, wordMod + 37, 19)) ∧
    (path noOverwrite original = some (46344, beBytes 32 37, 1, 0, 19) ∧
     path noOverwrite eliminated = some (24233, beBytes 32 37, 13, 0, 19))) := by decide +kernel

theorem originalRun : type_of% runs.1.1 := runs.1.1
theorem eliminatedExec : type_of% runs.1.2 := runs.1.2
theorem aliasDiverges : type_of% runs.2.1 := runs.2.1
theorem overwriteDiverges : type_of% runs.2.2 := runs.2.2

private theorem chosenRun :
    Machine.Ends sample.cd (select (fun a => a.gas)).winner.term.code (entry state)
      24233 (.returned (beBytes 32 37) (Machine.store state 0 0) []) :=
  Machine.run_sound (select (fun a => a.gas)).winner.term.code.length _ _ _ rfl

/-- Vary the admission while keeping the complete EVM run fixed. -/
def actualReceipt (ticket : Nat) : Receipt (admission ticket) 37 :=
  receipt (admit firstSource deletion).toOption.toList (fun a => a.gas) sample (admission ticket) state initial chosenRun

/-- The same postcondition admits a different ticket. Only executing
the verification determines which one is paid. -/
theorem otherTicket (ticket : Nat) :
    ∃ r : Receipt (admission ticket) 37, r.ticket ≠ ticket :=
  ⟨{ actualReceipt ticket with ticket := ticket + 1 }, Nat.succ_ne_self _⟩

theorem paid (ticket : Nat) : (actualReceipt ticket).ticket = ticket :=
  receiptTicket (admit firstSource deletion).toOption.toList (fun a => a.gas) sample (admission ticket) state initial chosenRun

/-- In this command one input supplies both store operands and stays
live across the store. Storing the same payload exercises both DUPs. -/
private def writeSelf : Command L [T] [T] :=
  .perform .store (.pair .var (.both .nil) .var) (.both .nil)
    (.drop (.cut .var (.left .nil) .covar))

private def shared : Term := ⟨[T], .keep (.skip (.skip .nil)), writeSelf, trivial⟩

/-- The join handler must see the write performed by the body. -/
private def resumed : Term :=
  ⟨[T], .keep (.skip (.skip .nil)), .join writeSelf (.right .nil) (.left .nil)
    (.muTilde (.perform .load .var (.left .nil) .covar)), trivial, trivial⟩

theorem sharedKeyValue :
    (emit shared).toOption = some [.push0, .calldataload, .dup ⟨0, by decide⟩, .dup ⟨1, by decide⟩, .sstore,
      .push0, .mstore, .push ⟨0, by decide⟩ 32, .push0, .ret] := by decide +kernel

theorem writeThenRead :
    path (calldata 1 0 0) resumed = some (24224, beBytes 32 1, 13, 1, 19) := by decide +kernel

/-- Both arms return through a local handler. The right arm jumps over
the first copy of the storage computation. -/
private def branched : Term :=
  .full ⟨.join (.cut (.inr .unit) (.allRight _)
    (.caseSum (A := .one) (.drop body) (.both .nil) (.diag _) (.drop body)))
    (.right .nil) (.left (.left (.left .nil))) .covar, ⟨⟨trivial, trivial⟩, trivial⟩⟩

private def third : Candidate tests baseline :=
  ⟨⟨branched, fun x a => baseline.property x a⟩, fun _ => rfl⟩

private def expanded := [deletion, third].filterMap fun c => (admit firstSource c).toOption

/-- Force the larger, branching alternative to exercise its access proof. -/
private def favorBranch (c : Artifact) := if 23 < c.bytes then 0 else 1

theorem branchWins :
    (Candidate.choose favorBranch expanded).winner.term.source.val = branched := (rfl)

theorem branchAccess (x : Input) (a : Admission x) (st : Nat → Nat) (ref : Refines x.whole st)
    {g : Nat} {slot : Access} {m : Machine}
    (path : Machine.Reaches x.cd (compile expanded favorBranch) (entry st) g m)
    (access : m.access (compile expanded favorBranch) = some slot) :
    allowed x slot :=
  selectedAccess expanded favorBranch x a st ref path access

private def readFrame : Term :=
  .full ⟨.perform .load (.const (.literal 2)) (Cover.allRight _)
    (.drop body), trivial⟩

private def flipRestore : Term :=
  .full ⟨.perform .store
    (.pair (.const (.literal 2)) .nil (.const .zero)) (Cover.allRight _)
    (.drop (.perform .store
      (.pair (.const (.literal 2)) .nil (.const (.literal 19))) (Cover.allRight _)
      (.drop body))), trivial⟩

private def Forbidden (d : Term) : Prop :=
  ¬ Safe d ∧
  ∀ ticket, Verification sample (admission ticket) d → False

theorem rejectFrameAccess : Forbidden readFrame ∧ Forbidden flipRestore :=
  ⟨⟨fun safe => safe sample (admission 0) rfl, fun _ proof => nomatch proof.parts.1.down⟩,
   ⟨fun safe => safe sample (admission 0) rfl, fun _ proof => nomatch proof.parts.1.down⟩⟩

private def SameFinal (d : Term) : Prop :=
  ∀ slot, observe slot (machine.run (eval d sample.cd) whole) =
    observe slot (machine.run (eval original sample.cd) whole)

theorem sameWholeResults : SameFinal readFrame ∧ SameFinal flipRestore := by
  refine ⟨fun _ => rfl, fun slot => ?_⟩
  by_cases zero : slot = 0
  · cases zero
    rfl
  by_cases two : slot = 2
  · cases two
    rfl
  have eq : (((whole.set 2 0).set 2 19).set 0 1).set 0 0 slot =
      (whole.set 0 1).set 0 0 slot := by
    rw [PMap.set_other _ zero, PMap.set_other _ zero, PMap.set_other _ two,
        PMap.set_other _ two, PMap.set_other _ zero, PMap.set_other _ zero]
  exact congrArg (fun cell => Sum.inr (37, cell)) eq

theorem hiddenRead :
    path sample.cd readFrame = some (48449, beBytes 32 37, 0, wordMod + 37, 19) := by decide +kernel

theorem hiddenWrite :
    path sample.cd flipRestore = some (90555, beBytes 32 37, 0, wordMod + 37, 19) := by decide +kernel

private def confined (d : Term) (ok : (emit d).toOption.isSome) : Prop :=
  let code := (emit d).toOption.get ok
  Machine.Confined sample.cd code (allowed sample) code.length (entry state)

theorem forbiddenAtMachine :
    ¬ confined readFrame rfl ∧ ¬ confined flipRestore rfl :=
  ⟨(fun safe => nomatch safe.1.2), (fun safe => nomatch safe.1.2)⟩

private def unusedJoin : Term :=
  let b : Sonatina.Frontend.TCmd L [T,T] [T,T,T] := ⟨_, .skip (.keep .nil), _, .id _, body⟩
  let d := Sonatina.Frontend.join b (Sonatina.Frontend.covar .here)
  .full ⟨d.term, trivial⟩

private def unused : Candidate tests baseline :=
  ⟨⟨unusedJoin, fun x a => baseline.property x a⟩, fun _ => rfl⟩

theorem unusedAccepted :
    (admit firstSource unused).toOption.map (fun c => c.term.code) = some first.code :=
  by decide +kernel

private def padded : Nat → Command L [T] [T,T,T]
  | 0 => body
  | n + 1 => .cut (.const (.literal 256)) (.allRight _) (.drop (padded n))

/-- Eight PUSH32/POP pairs in the first arm put the second arm beyond
PUSH1 range. The selected second arm still denotes the original program. -/
private def far : Term :=
  .full ⟨.cut (.inr .unit) (.allRight _)
    (.caseSum (A := .one) (.drop (padded 8)) (.both .nil) (.diag _) (.drop body)), ⟨trivial, trivial⟩⟩

private def overflow : Candidate tests baseline :=
  ⟨⟨far, fun x a => baseline.property x a⟩, fun _ => rfl⟩

theorem widthRejected : (lower far).isSome = true ∧
    admit firstSource overflow = .error ⟨[], .jumpWidthOverflow⟩ :=
  ⟨by decide +kernel, Driver.rejected (by decide +kernel)⟩

theorem widthWidened :
    ((lowerWith ⟨1, by decide⟩ far).bind (fun p => Typed.assemble p.fragment)).isSome = true := by decide +kernel

end Sonatina.Examples.Checks.Storage
