import SonatinaExamples.Branch.Source

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.Source

open Prelude Sonatina.Sequent Sonatina.Examples.Branch

theorem initialInputs (s : Source) : inputs (initial s).usesFlag = [bit] := rfl

theorem foldedInputs (p : Program) (h : result p false = result p true) :
    inputs (fold p h).term.usesFlag = [] := rfl

/-- The caller retrieves full literals before applying the byte observer. -/
theorem fullValues (s : Source) :
    (value (initial s) false, value (initial s) true) = (s.onZero, s.onNonzero) := rfl

theorem sameByte (b : Bool) : result (initial ⟨7, 263⟩) b = 7 := by
  cases b <;> rfl

theorem different : result (initial ⟨7, 42⟩) false ≠ result (initial ⟨7, 42⟩) true :=
  fun h => Bool.noConfusion ((show (7 : Nat) = 42 from h) |> congrArg (fun n => n == 7))

/-- Reversing only the arms breaks the source contract at the zero input. -/
theorem swapped : ¬ (∀ b : Bool, Source.eval ⟨0, 1⟩ b =
    lookup ⟨0, 1⟩ (Structural.run (branch nonzeroRef zeroRef) (bindInputs b true)) % 256) :=
  fun h => Nat.noConfusion (h false)

/-- The selected arm supplies the reference before the caller looks it up. -/
theorem routing (lo hi : Producer Structural bit []) :
    let c := branch lo hi
    (Structural.run c (bindInputs false true), Structural.run c (bindInputs true true)) =
      (lo.eval Structural.model.toModel ⟨⟩, hi.eval Structural.model.toModel ⟨⟩) := rfl

/-- The byte observer admits the fold. Observing the whole literal rules it out. -/
theorem observerMatters :
    let s : Source := ⟨7, 263⟩
    ((alternatives s).length, (decideFold zeroRef nonzeroRef (lookup s)).isYes) =
      (1, false) := rfl

theorem noFold : alternatives ⟨7, 42⟩ = [] := rfl

/-- Both arms name the same entry even though the two table entries differ. -/
theorem sameReference :
    (decideFold nonzeroRef nonzeroRef (lookup ⟨7, 42⟩)).isYes = true := rfl

/-- The very same closed command is well typed for both comparisons. -/
theorem acceptsSeven : Contextual.Equivalent tests (initial ⟨7, 263⟩) (returnLiteral 7) :=
  sameByte

theorem rejectsSeven : ¬ Contextual.Equivalent tests (initial ⟨7, 42⟩) (returnLiteral 7) :=
  fun agree => different (agree true).symm

end Sonatina.Examples.Checks.Source
