import SonatinaExamples.Sharing

/-!
# Four combinations of reuse and tail sharing

Gas witnesses run the assembler output with a zero and a nonzero flag.
The bound and refinement for arbitrary calldata come from the lowering.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.Sharing

open Sonatina.Examples.Sharing

private def pathCharge (d : Term) (flag : Nat) : Option Nat := do
  let code ← emit d
  let cd : CallData := ⟨0, 64, fun i => if i = 0 then 41 else flag⟩
  let result ← Machine.run cd code 64 ⟨0, [], [], 0, fun _ => 0⟩
  let _ ← result.2
  return result.1

/-- Encoded byte count, peak stack, gas bound and two execution witnesses. -/
def metrics (d : Term) :=
  (bytes d, peak d, worst d, pathCharge d 0, pathCharge d 1)

theorem unsharedCosts : metrics unshared = (70, 3, 89, some 86, some 89) := rfl
theorem reuseCosts : metrics reuseOnly = (63, 4, 89, some 86, some 89) := rfl
theorem tailCosts : metrics tailOnly = (58, 3, 101, some 98, some 101) := rfl
theorem sharedCosts : metrics shared = (51, 4, 101, some 98, some 101) := rfl

/-- Ties keep the first candidate, including the source. -/
theorem gasChoice : (select worst).winner.term = unshared := rfl
theorem byteChoice : (select bytes).winner.term = shared := rfl
theorem peakChoice : (select peak).winner.term = unshared := rfl

/-- Synthetic tradeoffs. Scaling each gas unit by two favors avoiding
an extra jump. Charging eight bytes per peak slot favors the smaller stack. -/
theorem sizeGasChoice :
    (select (fun d => bytes d + 2 * worst d)).winner.term = reuseOnly := rfl

theorem sizeStackChoice :
    (select (fun d => bytes d + 8 * peak d)).winner.term = tailOnly := rfl

/-- Duplicating the left arm in place of the right loses the nonzero path. -/
def wrongArm : Term :=
  let p : Sequent.Producer L T [T] := .prim .f (.prim .g (.prim .h .var))
  let arm : Sequent.Consumer L .one [T] [T] := .drop (.cut p (.left .nil) (.covar .here))
  .cut .var (.right (.left .nil)) (.caseSum arm arm)

/-- The bad term passes the independent stack and address checks. -/
theorem wrongArmAssembles : (emit wrongArm).isSome = true := rfl

theorem wrongArmRejected : ¬ Contextual.Equivalent tests unshared wrongArm := by
  intro ok
  have h := ok ((0 : Nat), .inr ⟨⟩, ⟨⟩)
  exact absurd h (by decide)

theorem wrongArmUnselectable (cost : Term → Nat) : (select cost).winner.term ≠ wrongArm := by
  intro eq
  exact wrongArmRejected (eq ▸ (select cost).winner.correct)

end Sonatina.Examples.Checks.Sharing
