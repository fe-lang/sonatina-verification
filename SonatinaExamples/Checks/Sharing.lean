import Sonatina.Frontend
import SonatinaExamples.Sharing

/-!
# Four combinations of reuse and tail sharing

Gas witnesses run the assembler output with a zero and a nonzero flag.
The bound and refinement for arbitrary calldata come from the lowering.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Sonatina.Examples.Checks.Sharing

open Sonatina.Examples.Sharing

set_option backward.match.sparseCases false in
private def pathCharge (a : Artifact) (flag : Nat) : Option Nat := do
  let cd : CallData := .ofWords 0 0 [41, flag]
  let result ← Machine.run cd a.code 64 ⟨0, [], World.entry (fun _ => 0)⟩
  let .returned _ _ [] _ _ := result.2 | none
  return result.1

/-- Encoded byte count, peak stack, gas bound and two execution witnesses. -/
def metrics (d : Term) :=
  (prepare d).toOption.map fun ⟨a, _⟩ => (bytes a, peak a, worst a, pathCharge a 0, pathCharge a 1)

/-- The named forms serve as structural oracles for a source-only run.
The implicit original precedes these three certified descendants. -/
theorem discovered : alternatives.map Candidate.term = [tailOnly,reuseOnly,shared] := (rfl)

/-- One differing inner symbol and one differing outer symbol. The
recognizer can find neither common boundary despite matching arm types. -/
private def mismatch : Term :=
  let arm (op : Ops T T) : Sequent.Consumer L .one [T] [T] :=
    .drop (.cut (.prim op .var) (.left .nil) .covar)
  ⟨.cut .var (.right (.left .nil)) (.caseSum (arm .g) (.both .nil) (.both .nil) (arm .g')), trivial, trivial⟩

theorem distinctArms :
    Discover.joint tests mismatch sites = [] := (rfl)

theorem unsharedCosts : metrics unshared = some (70, 3, 89, some 86, some 89) := by decide +kernel
theorem reuseCosts : metrics reuseOnly = some (63, 4, 89, some 86, some 89) := by decide +kernel
theorem tailCosts : metrics tailOnly = some (55, 3, 98, some 98, some 90) := by decide +kernel
theorem sharedCosts : metrics shared = some (48, 4, 98, some 98, some 90) := by decide +kernel

private theorem choices :
    (select worst).winner.term.source = unshared ∧
    (select bytes).winner.term.source = shared ∧
    (select peak).winner.term.source = unshared ∧
    (select (fun d => bytes d + 2 * worst d)).winner.term.source = reuseOnly ∧
    (select (fun d => bytes d + 8 * peak d)).winner.term.source = tailOnly := ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Ties keep the first candidate, including the source. -/
theorem gasChoice : (select worst).winner.term.source = unshared := choices.1
theorem byteChoice : (select bytes).winner.term.source = shared := choices.2.1
theorem peakChoice : (select peak).winner.term.source = unshared := choices.2.2.1

/-- Synthetic tradeoffs. Scaling each gas unit by two favors avoiding
an extra jump. Charging eight bytes per peak slot favors the smaller stack. -/
theorem sizeGasChoice :
    (select (fun d => bytes d + 2 * worst d)).winner.term.source = reuseOnly := choices.2.2.2.1

theorem sizeStackChoice :
    (select (fun d => bytes d + 8 * peak d)).winner.term.source = tailOnly := choices.2.2.2.2

/-- Duplicating the left arm in place of the right loses the nonzero path. -/
def wrongArm : Term :=
  let p : Sequent.Producer L T [T] := .prim .f (.prim .g (.prim .h .var))
  let arm : Sequent.Consumer L .one [T] [T] := .drop (.cut p (.left .nil) .covar)
  ⟨.cut .var (.right (.left .nil)) (.caseSum arm (.both .nil) (.diag _) arm), trivial, trivial⟩

/-- The bad term passes the independent stack and address checks. -/
theorem wrongArmAssembles : (emit wrongArm).isOk = true := by decide +kernel

theorem wrongArmRejected : ¬ Contextual.Equivalent tests unshared wrongArm := by
  intro ok
  let ρ : Sequent.Env V [T, Flag] := ((0 : Nat), .inr ⟨⟩, ⟨⟩)
  have h : run unshared ρ = run wrongArm ρ := ok ρ
  exact absurd h (by decide)

theorem wrongArmUnselectable (cost : Artifact → Nat) : (select cost).winner.term.source ≠ wrongArm := by
  intro eq
  have ok : Contextual.Equivalent tests unshared (select cost).winner.term.source :=
    sourceCorrect (select cost).winner
  exact wrongArmRejected (eq ▸ ok)

/-- The head exit is skipped by both arms, so building the join is the identity. -/
def unusedJoin : Term :=
  let d : Frontend.TCmd L [T,T] [T,Flag] := ⟨_, .skip (.keep .nil), _, .id _, unshared.val⟩
  ⟨(Frontend.join d (Frontend.covar .here)).term,unshared.property⟩

def unused : Candidate tests unshared := ⟨unusedJoin, fun _ => rfl⟩

theorem unusedAccepted : (admit baselineSource unused).isOk = true := by decide +kernel

/-- Neither the handler nor a branch to it occupies any bytes. -/
theorem unusedErased : (emit unusedJoin).toOption = some baseline.code := by decide +kernel

end Sonatina.Examples.Checks.Sharing
