import SonatinaExamples.Branch.Source

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.Source

open Prelude Sonatina.Examples.Branch
open scoped Prelude

/-- A reduction of the boundary must remove both the flag and the unused word. -/
def initialInputs (s : Source) :
    (initial s).ctx ≡
      [.prd flag, .prd word, .prd word, .cns (.tensor flag (.tensor word word))] := .refl

def foldedInputs {s : Source} (p : Program s) (h : result p false ≡ result p true) :
    (fold p h).term.ctx ≡ [.prd word, .cns word] := .refl

def sameByte (b : Bool) : result (initial ⟨7, 263⟩) b ≡ 7 := by
  cases b <;> exact .refl

def different : Refute (result (initial ⟨7, 42⟩) false ≡ result (initial ⟨7, 42⟩) true) :=
  fun h => Bool.noConfusion ((show (7 : Nat) = 42 from h.toEq) |> congrArg (fun n => n == 7))

/-- Reversing only the split breaks the source contract at the zero input. -/
def swapped : Refute ((b : Bool) → Source.eval ⟨0, 1⟩ b ≡
    (send (.right (.left .nil))).run Value Nat (bindInputs inputs (bindings ⟨0, 1⟩) b) % 256) :=
  fun h => Nat.noConfusion (h false).toEq

end Sonatina.Examples.Checks.Source
