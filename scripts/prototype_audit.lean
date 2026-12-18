import Sonatina.Checks.HSub
import SonatinaExamples.Checks.Stele
import SonatinaExamples.Erc20
import SonatinaExamples.Pressure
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
    let cd : CallData := CallData.basic 10 0
      (beBytes 4 0xa9059cbb ++ beBytes 32 dest ++ beBytes 32 amount) (readBE 32)
    let code := Examples.Erc20.code
    let some (g,out) := Machine.run cd code code.length ⟨0,[],World.entry st⟩
      | throw (IO.userError "transfer execution failed")
    unless g == gas do throw (IO.userError s!"Unexpected transfer gas {g}")
    match out with
    | .returned data dst [event] _ _ =>
      unless amount ≤ 100 && data == beBytes 32 1 &&
          event.topics == [Examples.Erc20.topic,10,dest] && event.data == beBytes 32 amount &&
          dst 10 == (if dest == 10 then 100 else 70) &&
          dst 20 == (if dest == 10 then 5 else 35) do
        throw (IO.userError "Unexpected transfer outcome")
    | .reverted [] => unless amount > 100 do throw (IO.userError "Unexpected transfer revert")
    | _ => throw (IO.userError "Unexpected event or revert data")

open Sonatina.Examples in
private def programs : IO Unit := do
  for cost in [Sharing.worst, fun a => a.bytes + 2 * a.gas,
      fun a => a.bytes + 8 * a.peak, Sharing.bytes] do
    output (some (Sharing.compile cost))
  for d in [Storage.original, Storage.eliminated] do
    output (Storage.emit d).toOption
  for d in [Triangle.original, Triangle.unrolled] do
    output (Triangle.emit d)
  output (some StorageLoop.loopCode)
  output ((StorageLoop.prepare StorageLoop.unrolled).toOption.map fun p => p.val.code)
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
    unless r.suppG == inputsOf 32 do throw (IO.userError "Incorrect residual support")

end Stress

namespace Discovery
open Sonatina.Examples

private def guards : IO Unit := do
  let st := fun q : Nat => if q == 0 then 13 else 37
  let base := Storage.first
  let alt := Storage.guardArtifact
  let others := (Storage.admit Storage.firstSource Storage.deletion).toOption.toList
  let gas : Storage.Artifact → Nat := fun d => d.gas
  let host := (Storage.select gas).winner.term
  for a in [base,host] do
    IO.println s!"storage {a.bytes}B peak={a.peak} bound={a.gas}"
  IO.println s!"guard {alt.bytes}B peak={alt.peak} bound={alt.gas}"
  for (j,k,expected) in [(1,0,24298),(0,0,46403),(1,1,46411),(0,1,46411)] do
    let cd := CallData.ofWords 0 0 [0,j,k]
    let run := fun code => Machine.run cd code code.length (Storage.entry st)
    let some (g,.returned x s [] _ _) := run base.code | throw (IO.userError "source failed")
    let some (h,.returned y t [] _ _) := run alt.code | throw (IO.userError "guard failed")
    unless x == y && s 0 == t 0 && s 1 == t 1 && h == expected && g == 46344 do
      throw (IO.userError "wrong guarded outcome or gas")
    let admitted := Storage.compileFor others gas cd
    if j == 1 && k == 0 then
      let some (24233,.returned z u [] _ _) := admitted.bind run | throw (IO.userError "host deletion failed")
      unless x == z && s 0 == u 0 && s 1 == u 1 do throw (IO.userError "wrong deletion")
    else unless admitted.isNone do throw (IO.userError "unsafe deletion admitted")
    IO.println s!"keys 0,{j},{k} host={admitted.isSome} gas={g} guarded={h}"

private def collapse : IO Unit := do
  for c in ((Candidate.original _ _ : StorageLoop.Eligible StorageLoop.loopReady.val) ::
      StorageLoop.collapsePool) do
    let a := c.term
    let mut gs := #[]
    for n in [0,1,5,10] do
      for flag in [0,1] do
        let some (g,result) := Machine.run (.ofWords 0 0 [n,flag]) a.code (a.code.length * (n+2))
            (StorageLoop.entry (fun _ => 9)) | throw (IO.userError "loop execution failed")
        match result with
        | .returned data s [] _ _ =>
          unless flag == 0 && data == beBytes 32 0 && s 0 == StorageLoop.finalWord 9 n && s 1 == 9 do
            throw (IO.userError "wrong count result or frame")
        | .reverted [] => unless flag == 1 do throw (IO.userError "unexpected rollback")
        | _ => throw (IO.userError "unexpected log or revert data")
        gs := gs.push g
    IO.println s!"count {a.bytes}B peak={a.peak} gas[n=0,1,5,10; return/revert]={gs}"
    if a.bytes == 33 then
      unless gs == #[63,53,22177,22167,22177,22167,22177,22167] do
        throw (IO.userError "collapsed writes")

private def sharing : IO Unit := do
  for (cost,want) in ([(Sharing.bytes,48), (Sharing.peak,70), (Sharing.worst,70),
       (fun a => Sharing.bytes a + 2 * Sharing.worst a,63),
       (fun a => Sharing.bytes a + 8 * Sharing.peak a,55)] : List ((Sharing.Artifact → Nat) × Nat)) do
    let g := Discover.greedy Sharing.target.asTarget Sharing.tests cost Sharing.baseline Sharing.sites 3
    let j := Sharing.select cost
    let dfs := Discover.exhaustive Sharing.tests Sharing.unshared Sharing.sites
    let x := Candidate.choose cost (dfs.filterMap fun c => (Sharing.admit Sharing.baselineSource c).toOption)
    unless Sharing.feasible.length == 3 && g.term.bytes == want && j.winner.term.bytes == want &&
        x.winner.term.bytes == want do throw (IO.userError "incorrect discovered fork")
    IO.println s!"fork winner={want}B greedy/joint/exhaustive={cost g.term}"

/-- Warm up, then time repeated calls with dynamic inputs. Charge the
initial preparation to all strategies. Report the mean in microseconds. -/
private def time {X : Type} (label : String) (f : X → Option Nat) (x : X) : IO Nat := do
  let arg ← IO.mkRef x
  let some want := f (← arg.get) | throw (IO.userError s!"{label} failed")
  let rounds := 50
  let start ← IO.monoNanosNow
  for _ in [:rounds] do
    unless f (← arg.get) == some want do throw (IO.userError "unstable search")
  let ns := (← IO.monoNanosNow) - start
  IO.println s!"{label} {ns / rounds / 1000} us, cost={want}"
  return want

open Examples.Pressure in
private def pressure (a b : Nat) (limits : List Nat) : IO Unit := do
  let n := 11
  let x := (15,source n a b)
  let moves := schedule n a b limits
  let T := (target n).asTarget
  let obs := tests n
  let .ok base := T.prepare x | throw (IO.userError "pressure baseline failed")
  let pool := Discover.prepare T obs base.val (Discover.joint obs base.val.source moves)
  let all := base.val :: pool.map (·.term)
  let budget := all.length - 1
  IO.println s!"{moves.length} sites, {all.length} artifacts including baseline, {budget} new compilations allowed"
  let some (_, .returned ref _ [] _ _) := executed base.val | throw (IO.userError "invalid baseline")
  unless all.length == 2 ^ moves.length do throw (IO.userError "incomplete pressure pool")
  for y in all do
    let some (g,.returned out _ [] _ _) := executed y | throw (IO.userError "invalid placement")
    unless out == ref && g ≤ y.gas.1 do throw (IO.userError "wrong result or charge")
    IO.println s!"chains={a},{b} limit={y.source.1} {y.bytes}B peak={y.peak} slots={y.gas.2} gas={g}/{y.gas.1}"
  let costs : List (String × (Artifact n → Nat)) :=
    [("bytes",fun d => d.bytes), ("gas",actual), ("peak",fun d => d.peak),
     ("2*bytes+gas",fun d => 2*d.bytes + actual d)]
  -- Isolate lowering, checked assembly and measurement from search and execution.
  let _ ← time "all preparations" (fun (inputs : List (Config n)) => do
    let results ← inputs.mapM (fun x => (T.prepare x).toOption.map Subtype.val)
    return (results.map (fun y => y.bytes)).foldl Nat.add 0) (all.map (·.source))
  for (name,cost) in costs do
    let greedy ← time s!"{name} greedy" (fun x => do
      let p ← (T.prepare x).toOption
      return cost (Discover.greedy T obs cost p.val moves budget).term) x
    let joint ← time s!"{name} joint" (fun x => do
      let p ← (T.prepare x).toOption
      return cost (Discover.select T obs cost p.val moves budget).winner.term) x
    let oracle ← time s!"{name} exhaustive" (fun x => do
      let p ← (T.prepare x).toOption
      let ys := Discover.prepare T obs p.val (Discover.exhaustive obs p.val.source moves)
      return cost (Candidate.choose cost ys).winner.term) x
    unless joint == oracle && joint ≤ greedy do throw (IO.userError "incorrect joint minimum")
    if limits.isEmpty then
      -- Both policies now try exactly two new lowerings. The breadth-first
      -- policy sees the two individual edits and cannot test their composition.
      let capped ← time s!"{name} joint cap=2" (fun x => do
        let p ← (T.prepare x).toOption
        return cost (Discover.select T obs cost p.val moves 2).winner.term) x
      let localCost := cost (Discover.greedy T obs cost base.val moves 2).term
      unless localCost == greedy && joint ≤ capped do throw (IO.userError "incorrect budget")
      if name == "2*bytes+gas" then
        unless greedy == 896 && joint == 893 && capped == joint do
          throw (IO.userError "two-site counterexample")
      if name == "gas" then
        unless greedy == 492 && capped == 495 do throw (IO.userError "missing search regression")
    if !limits.isEmpty && name == "bytes" then
      unless greedy == 186 && joint == 146 do throw (IO.userError "placement counterexample")

def sweep : IO Unit := do
  guards
  collapse
  sharing
  pressure 3 1 [14]
  pressure 4 2 []

end Discovery

def main : List String → IO Unit
  | ["stele"] => do
    unless SonatinaExamples.Checks.Stele.sweep do throw (IO.userError "Stele runtime regression")
    output (some SonatinaExamples.Stele.Truth.artifact.val.code)
    output (some SonatinaExamples.Stele.Pow.artifact.val.code)
    output (some SonatinaExamples.Stele.Reuse.artifact.val.code)
  | ["discover"] => Discovery.sweep
  | ["bytes"] => programs
  | ["hsub"] => Stress.substitution
  | ["stack"] => do
    rank 1000
    rank 10000
    Stress.lower 9000
    Stress.lower 15000
  | ["lower", n] => do
    let some count := n.toNat? | throw (IO.userError "Expected a natural number")
    Stress.lower count
  | ["rank", n] => do
    let some count := n.toNat? | throw (IO.userError "Expected a natural number")
    rank count
  | _ => throw (IO.userError "Usage  lake env lean --run scripts/prototype_audit.lean (stack|rank N|lower N|hsub|discover|stele|bytes)")
