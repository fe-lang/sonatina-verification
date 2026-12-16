import SonatinaExamples.Branch.Source

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.Source

open Prelude Sonatina.Sequent Sonatina.Examples.Branch
open scoped Prelude

def initialInputs (s : Source) : inputs (initial s).usesFlag ≡ [bit] := .refl

def foldedInputs (p : Program) (h : result p false ≡ result p true) :
    inputs (fold p h).term.usesFlag ≡ [] := .refl

/-- The caller retrieves full literals before applying the byte observer. -/
def fullValues (s : Source) :
    (value (initial s) false, value (initial s) true) ≡ (s.onZero, s.onNonzero) := .refl

def sameByte (b : Bool) : result (initial ⟨7, 263⟩) b ≡ 7 := by
  cases b <;> exact .refl

def different : Refute (result (initial ⟨7, 42⟩) false ≡ result (initial ⟨7, 42⟩) true) :=
  fun h => Bool.noConfusion ((show (7 : Nat) = 42 from h.toEq) |> congrArg (fun n => n == 7))

/-- Reversing only the arms breaks the source contract at the zero input. -/
def swapped : Refute ((b : Bool) → Source.eval ⟨0, 1⟩ b ≡
    lookup ⟨0, 1⟩ ((branch nonzeroRef zeroRef).run (bindInputs b true)) % 256) :=
  fun h => Nat.noConfusion (h false).toEq

/-- The selected arm supplies the reference before the caller looks it up. -/
def routing (lo hi : Producer bit []) :
    let c := branch lo hi
    (c.run (bindInputs false true), c.run (bindInputs true true)) ≡
      (lo.run ⟨⟩, hi.run ⟨⟩) := .refl

/-- The byte observer admits the fold. Observing the whole literal rules it out. -/
def observerMatters :
    let s : Source := ⟨7, 263⟩
    ((alternatives s).length, (decideFold zeroRef nonzeroRef (lookup s)).isYes) ≡
      (1, false) := .refl

def noFold : alternatives ⟨7, 42⟩ ≡ [] := .refl

/-- Both arms name the same entry even though the two table entries differ. -/
def sameReference :
    (decideFold nonzeroRef nonzeroRef (lookup ⟨7, 42⟩)).isYes ≡ true := .refl

/-- The very same closed command is well typed for both comparisons. -/
def acceptsSeven : Contextual.Equivalent tests (initial ⟨7, 263⟩) (returnLiteral 7) :=
  sameByte

def rejectsSeven : Refute (Contextual.Equivalent tests (initial ⟨7, 42⟩) (returnLiteral 7)) :=
  fun agree => different (agree true).symm

end Sonatina.Examples.Checks.Source
