import Sonatina.Checks.HSub
import SonatinaExamples.Erc20
import SonatinaExamples.Sharing
import SonatinaExamples.Storage
import SonatinaExamples.StorageLoop
import SonatinaExamples.Triangle

/-! Default-stack probes and bytecode input for the independent EVM checker. -/

set_option autoImplicit false

open Sonatina

private def parity : Contextual.Tests Nat Nat := .ofEq Unit fun _ n => n % 2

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

/-- Emit a JSON array of bytes per program. Failure to lower or assemble
any input fails the sweep before the interpreter runs. -/
private def output (program : Option (List Opcode)) : IO Unit := do
  let some code := program | throw (IO.userError "Lowering or assembly failed")
  IO.println s!"{encode code}"

/-- Run the assembled artifact on both execution paths with a concrete
interpretation of the mapping function. The byte sweep uses Keccak vectors. -/
private def transfer : IO Unit := do
  let st : Storage := fun i => if i == 10 then 100 else 5
  for (dest,amount,gas) in [(20,30,50606),(10,30,4179),(20,101,2342)] do
    let cd : CallData := ⟨10,0,beBytes 4 0xa9059cbb ++ beBytes 32 dest ++ beBytes 32 amount,
      readBE 32⟩
    let code := Examples.Erc20.code
    let some (g,out) := Machine.run cd code code.length ⟨0,[],World.entry st⟩
      | throw (IO.userError "transfer execution failed")
    unless g == gas do throw (IO.userError s!"Unexpected transfer gas {g}")
    match out with
    | .returned data dst [event] =>
      unless amount ≤ 100 && data == beBytes 32 1 &&
          event.topics == [Examples.Erc20.topic,10,dest] && event.data == beBytes 32 amount &&
          dst 10 == (if dest == 10 then 100 else 70) &&
          dst 20 == (if dest == 10 then 5 else 35) do
        throw (IO.userError "Unexpected transfer outcome")
    | .reverted [] => unless amount > 100 do throw (IO.userError "Unexpected transfer revert")
    | _ => throw (IO.userError "Unexpected event or revert data")

open Sonatina.Examples in
private def programs : IO Unit := do
  for d in [Sharing.unshared, Sharing.reuseOnly, Sharing.tailOnly, Sharing.shared] do
    output (Sharing.emit d)
  for d in [Storage.original, Storage.eliminated] do
    output (Storage.emit d)
  for d in [Triangle.original, Triangle.unrolled] do
    output (Triangle.emit d)
  output (some StorageLoop.loopCode)
  output ((StorageLoop.prepare StorageLoop.unrolled).map fun p => p.val.code)
  for code in [StorageLoop.rollbackCode, StorageLoop.deadCode, StorageLoop.unsafeCode] do
    output (some code)
  transfer
  output (some Erc20.code)

namespace Stress

open Sonatina.Examples.Sharing Sonatina.Sequent

/-- Exercise both binder depth and expression depth on the default interpreter
stack. A two-byte label leaves room for a body beyond the deployment limit. -/
private def check (kind : String) (count : Nat) (d : Term) : IO Unit := do
  let some p := Typed.Lower.compile (L := L) (ops := ops) compilePure ⟨1, by decide⟩ d.val
      (d.val.straightOf noEff d.property) | throw (IO.userError "Lowering failed")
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
    ⟨.cut (.prim .g .var) (.left (.right .nil)) (.muTilde k.val), k.property⟩) n unshared
  check "ANF" n d
  let p : Producer L T [T] := Nat.repeat (fun x => .prim .g x) n .var
  check "producer" n ⟨.cut p (.left (.right .nil)) (.muTilde unshared.val), unshared.property⟩

open Sonatina.Checks.Substitution

/-- Time the transformation only. Guard allocation, since elapsed time
varies with the host and other build processes. -/
@[noinline] private def measure {α β : Type} (label : String) (limit : Nat)
    (f : α → β) (x : α) : IO β := do
  let src ← IO.mkRef x
  let start ← IO.monoNanosNow
  let before ← IO.getNumHeartbeats
  let out ← IO.mkRef (f (← src.get))
  let cost := (← IO.getNumHeartbeats) - before
  let ns := (← IO.monoNanosNow) - start
  IO.println s!"{label} {ns} ns, {cost} small allocations"
  unless cost < limit do throw (IO.userError s!"Excessive allocation in {label}")
  out.get

def substitution : IO Unit := do
  for n in [128, 256, 512] do
    let Γ := inputsOf n
    let s := HSub.identity (L := Structural) Γ
    let d := chain n Γ
    let r ← measure s!"identity {n}" 128 (fun d => hsubC d s) d
    unless r.supp == Γ do throw (IO.userError "Lost a passive input")
  for n in [1000, 2000, 4000] do
    let r ← measure s!"reduce {n}" 50000 Command.reduce (band 32 n)
    unless r.supp == inputsOf 32 do throw (IO.userError "Incorrect residual support")

end Stress

def main : List String → IO Unit
  | ["bytes"] => programs
  | ["hsub"] => Stress.substitution
  | ["lower", n] => do
    let some count := n.toNat? | throw (IO.userError "Expected a natural number")
    Stress.lower count
  | ["rank", n] => do
    let some count := n.toNat? | throw (IO.userError "Expected a natural number")
    rank count
  | _ => throw (IO.userError "Usage  lake env lean --run scripts/prototype_audit.lean (rank N|lower N|hsub|bytes)")
