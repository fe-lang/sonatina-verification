import SonatinaExamples.Triangle

/-!
# Guarded triangular sums on the assembled EVM bytecode

Machine fuel limits the benchmark only. Execution of a selected candidate
on arbitrary calldata follows from the finite source run.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option Elab.async false

namespace Sonatina.Examples.Checks.Triangle
open Sonatina.Examples.Triangle

private def twice : Artifact := ((prepare alternative.term).get (by decide +kernel)).val

private def execute (a : Artifact) (n flag : Nat) : Option (Nat × Option (List Nat)) := do
  let cd : CallData := ⟨0, 64, fun i => if i = 0 then n else flag⟩
  let out ← Machine.run cd a.code 400 ⟨0, [], [], 0, fun _ => 0⟩
  return (out.1, out.2.map Prod.fst)

private def sample (a : Artifact) : Option Nat := do
  let out ← execute a 10 0
  let _ ← out.2
  return out.1

/-- An incomplete sample ties with the source and cannot displace it. -/
def gasAtTen (a : Artifact) : Nat :=
  (sample a).getD ((sample baseline).get (by decide +kernel))

theorem sizes :
    (baseline.bytes, baseline.peak, twice.bytes, twice.peak) = (44, 4, 66, 4) := by decide +kernel

theorem zero :
    execute baseline 0 0 = some (76, some [0]) ∧
    execute twice 0 0 = some (76, some [0]) := by decide +kernel

theorem three :
    execute baseline 3 0 = some (244, some [6]) ∧
    execute twice 3 0 = some (220, some [6]) := by decide +kernel

theorem five :
    execute baseline 5 0 = some (356, some [15]) ∧
    execute twice 5 0 = some (320, some [15]) := by decide +kernel

theorem ten :
    execute baseline 10 0 = some (636, some [55]) ∧
    execute twice 10 0 = some (576, some [55]) := by decide +kernel

theorem invalid :
    execute baseline 10 1 = some (40, none) ∧
    execute twice 10 1 = some (40, none) := by decide +kernel

theorem byteChoice : some (select Artifact.bytes).winner.term.code = emit original := by
  decide +kernel

theorem gasChoice : some (select gasAtTen).winner.term.code = emit unrolled := by
  decide +kernel

end Sonatina.Examples.Checks.Triangle
