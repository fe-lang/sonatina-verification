import SonatinaExamples.Triangle

/-!
# Guarded triangular sums on the assembled EVM bytecode

Machine fuel limits the benchmark only. Execution of a selected candidate
on arbitrary calldata follows from the finite source run.
-/

set_option autoImplicit false
set_option Elab.async false

namespace Sonatina.Examples.Checks.Triangle
open Sonatina.Examples.Triangle

private def twice : Artifact := ((prepare alternative.term).toOption.get (by decide +kernel)).val

set_option backward.match.sparseCases false in
private def execute (a : Artifact) (n flag : Nat) : Option (Nat × Option Bytes) := do
  let cd : CallData := .ofWords 0 0 [n, flag]
  let out ← Machine.run cd a.code 400 ⟨0, [], World.entry (fun _ => 0)⟩
  match out.2 with
  | .returned data _ [] _ _ => some (out.1, some data)
  | .reverted [] => some (out.1, none)
  | _ => none

private def sample (a : Artifact) : Option Nat := do
  let out ← execute a 10 0
  let _ ← out.2
  return out.1

/-- An incomplete sample ties with the source and cannot displace it. -/
def gasAtTen (a : Artifact) : Nat :=
  (sample a).getD ((sample baseline).get (by decide +kernel))

-- Share the nested equality instance across the suite.
local instance : DecidableEq (Option (Nat × Option Bytes)) := inferInstance

/-- Both alternatives share compilation across the samples and objectives. -/
private theorem measurements :
    (baseline.bytes, baseline.peak, twice.bytes, twice.peak) = (44, 4, 66, 4) ∧
    ((execute baseline 0 0 = some (76, some (beBytes 32 0)) ∧
     execute twice 0 0 = some (76, some (beBytes 32 0))) ∧
    (execute baseline 3 0 = some (244, some (beBytes 32 6)) ∧
     execute twice 3 0 = some (220, some (beBytes 32 6))) ∧
    (execute baseline 5 0 = some (356, some (beBytes 32 15)) ∧
     execute twice 5 0 = some (320, some (beBytes 32 15)))) ∧
    ((execute baseline 10 0 = some (636, some (beBytes 32 55)) ∧
     execute twice 10 0 = some (576, some (beBytes 32 55))) ∧
    (execute baseline 10 1 = some (40, none) ∧
     execute twice 10 1 = some (40, none))) := by decide +kernel

private theorem objectives :
    (some (select (fun a => a.bytes)).winner.term.code = emit original ∧
    some (select gasAtTen).winner.term.code = emit unrolled) := by decide +kernel

theorem sizes : type_of% measurements.1 := measurements.1
theorem zero : type_of% measurements.2.1.1 := measurements.2.1.1
theorem three : type_of% measurements.2.1.2.1 := measurements.2.1.2.1
theorem five : type_of% measurements.2.1.2.2 := measurements.2.1.2.2
theorem ten : type_of% measurements.2.2.1 := measurements.2.2.1
theorem invalid : type_of% measurements.2.2.2 := measurements.2.2.2
theorem byteChoice : type_of% objectives.1 := objectives.1
theorem gasChoice : type_of% objectives.2 := objectives.2

end Sonatina.Examples.Checks.Triangle
