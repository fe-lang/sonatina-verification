import SonatinaExamples.Branch.Source

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.Source

open Prelude Sonatina.Sequent Sonatina.Examples.Branch
open scoped Prelude

def initialInputs (s : Source) : inputs (initial s).usesFlag ≡ [bit] := .refl

def foldedInputs {s : Source} (p : Program s) (h : result p false ≡ result p true) :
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
    lookup ⟨0, 1⟩ ((branch (.inr .unit) (.inl .unit)).run (bindInputs b true)) % 256) :=
  fun h => Nat.noConfusion (h false).toEq

/-- The selected arm supplies the reference before the caller looks it up. -/
def routing (lo hi : Producer bit []) :
    let c := branch lo hi
    (c.run (bindInputs false true), c.run (bindInputs true true)) ≡
      (lo.run ⟨⟩, hi.run ⟨⟩) := .refl

end Sonatina.Examples.Checks.Source
