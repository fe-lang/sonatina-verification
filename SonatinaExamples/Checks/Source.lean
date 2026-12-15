import SonatinaExamples.Branch.Source

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.Source

open Prelude Sonatina.Examples.Branch
open scoped Prelude

/-- Routing the flag and the two references uses three distinct occurrences. -/
def initialInputs (s : Source) :
    inputs (initial s).usesFlag (initial s).staticInputs ≡ [bit, bit, bit] := .refl

def foldedInputs {s : Source} (p : Program s) (h : result p false ≡ result p true) :
    let q := (fold p h).term
    inputs q.usesFlag q.staticInputs ≡ [.one] := .refl

/-- The caller retrieves full literals before applying the byte observer. -/
def fullValues (s : Source) :
    (value (initial s) false, value (initial s) true) ≡ (s.onZero, s.onNonzero) := .refl

def sameByte (b : Bool) : result (initial ⟨7, 263⟩) b ≡ 7 := by
  cases b <;> exact .refl

def different : Refute (result (initial ⟨7, 42⟩) false ≡ result (initial ⟨7, 42⟩) true) :=
  fun h => Bool.noConfusion ((show (7 : Nat) = 42 from h.toEq) |> congrArg (fun n => n == 7))

/-- Reversing only the split breaks the source contract at the zero input. -/
def swapped : Refute ((b : Bool) → Source.eval ⟨0, 1⟩ b ≡
    selectField ⟨0, 1⟩ ((send (.right (.left .nil))).run (bindInputs refs b true)) % 256) :=
  fun h => Nat.noConfusion (h false).toEq

/-- Check the three equal-typed occurrences before the caller looks up a literal. -/
def routing (flag lo hi : Sonatina.Sequent.Val bit) :
    (send (.left (.right .nil))).run ⟨flag, lo, hi, ⟨⟩⟩ ≡ (flag, lo, hi) := .refl

end Sonatina.Examples.Checks.Source
