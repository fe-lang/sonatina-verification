import SonatinaExamples.Branch.Source

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Checks.Source

open Prelude Sonatina.Examples.Branch
open scoped Prelude

/-- The two outcomes of the test are the only binding entries.
A literal command needs no label at all. -/
def entries {s : Source} (p : Program s) :=
  (p.view.tree.leaves []).foldl (fun n leaf => n + leaf.1.exports.length) 0

def initialEntries (s : Source) : entries (initial s) ≡ 2 := .refl

def foldedEntries {s : Source} (p : Program s) (h : result p false ≡ result p true) :
    entries (fold p h).term ≡ 0 := .refl

def sameByte (b : Bool) : result (initial ⟨7, 263⟩) b ≡ 7 := by
  cases b <;> exact .refl

def different : Refute (result (initial ⟨7, 42⟩) false ≡ result (initial ⟨7, 42⟩) true) :=
  fun h => Bool.noConfusion ((show (7 : Nat) = 42 from h.toEq) |> congrArg (fun n => n == 7))

def swapped : Refute (result (initial ⟨0, 1⟩) false ≡ result (initial ⟨1, 0⟩) false) :=
  fun h => Nat.noConfusion h.toEq

end Sonatina.Examples.Checks.Source
