import SonatinaExamples.Branch
import SonatinaExamples.Sharing

/-! Standalone probes for the Lean interpreter and the branch bytecode checker. -/

set_option autoImplicit false

open Sonatina Sonatina.Examples.Branch Sonatina.Examples.BranchCompiler

private def parity : Contextual.Tests Nat Nat := ⟨Unit, fun _ n => n % 2⟩

private def evenCandidate (n : Nat) : Candidate parity 0 :=
  ⟨2 * n, fun _ => (Nat.mul_mod_right 2 n).symm⟩

private def rank (count : Nat) : IO Unit := do
  let pool := (List.range count).map evenCandidate
  let first := (Candidate.choose id pool).winner.term
  unless first == 0 do throw (IO.userError s!"Expected 0, got {first}")
  let last := (Candidate.choose (fun x => 2 * count - x) pool).winner.term
  let expected := 2 * (count - 1)
  unless last == expected do throw (IO.userError s!"Expected {expected}, got {last}")
  IO.println s!"{count} alternatives, increasing costs chose {first}, decreasing costs chose {last}"

private def headerByte (n : Nat) : IO UInt8 := do
  if n >= 256 then throw (IO.userError s!"Header value {n} exceeds one byte")
  return n.toUInt8

/-- One binary record per objective. Length and both path gas bounds precede the code. -/
private def branchBytes : IO Unit := do
  let out ← IO.getStdout
  for lo in [:256] do
    for hi in [:256] do
      let s : Source := ⟨lo + 256, hi + 2 ^ 256⟩
      for o in [Objective.bytes, Objective.gas] do
        let p := chosen o s
        let code := bytes o s
        let header ← [code.length, gas o p false, gas o p true].mapM headerByte
        out.write (ByteArray.mk (header ++ code).toArray)

private def runtimeBytes : IO Unit := do
  let out ← IO.getStdout
  let sources : List Examples.Runtime.Source := [⟨.x, .y⟩, ⟨.y, .x⟩, ⟨.x, .x⟩, ⟨.y, .y⟩]
  for s in sources do
    for o in [Objective.bytes, Objective.gas] do
      let code := encode (Examples.Runtime.compile o s)
      let g := Examples.Runtime.pathGas (Examples.Runtime.share o) (Examples.Runtime.chosen o s)
      let header ← [code.length, g false, g true].mapM headerByte
      out.write (ByteArray.mk (header ++ code).toArray)

namespace Stress

open Sonatina.Examples.Sharing Sonatina.Sequent

/-- Exercise both binder depth and expression depth on the default interpreter
stack. A two-byte label leaves room for a body beyond the deployment limit. -/
private def check (kind : String) (count : Nat) (d : Term) : IO Unit := do
  let some p := Typed.Lower.compile (L := L) (ops := ops) compilePure ⟨1, by decide⟩ d
      (d.pureOf noEff) | throw (IO.userError "Lowering failed")
  let some code := Typed.assemble p.fragment | throw (IO.userError "Assembly failed")
  let size := (encode code).length
  let last := code.length - 1
  unless code.length == 44 + 2 * count && size == 71 + 3 * count &&
      size == codeSize code && size == p.fragment.byteSize && p.fragment.maxStack == 3 &&
      indexAt code (offset code last) == some last do
    throw (IO.userError s!"Incorrect layout for {kind} at depth {count}")
  IO.println s!"{kind} depth {count}, {code.length} opcodes, {size} bytes"

def lower (n : Nat) : IO Unit := do
  let d : Term := Nat.repeat (fun k =>
    .cut (.prim .g .var) (.left (.right .nil)) (.muTilde k)) n unshared
  check "ANF" n d
  let p : Producer L T [T] := Nat.repeat (fun x => .prim .g x) n .var
  check "producer" n (.cut p (.left (.right .nil)) (.muTilde unshared))

end Stress

def main : List String → IO Unit
  | ["bytes"] => branchBytes
  | ["runtime"] => runtimeBytes
  | ["lower", n] => do
    let some count := n.toNat? | throw (IO.userError "Expected a natural number")
    Stress.lower count
  | ["rank", n] => do
    let some count := n.toNat? | throw (IO.userError "Expected a natural number")
    rank count
  | _ => throw (IO.userError "Usage  lake env lean --run scripts/prototype_audit.lean (rank N|lower N|bytes|runtime)")
