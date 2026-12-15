import SonatinaExamples.Branch

/-! Command-line frontend and runner for the conditional byte-return fragment. -/

set_option autoImplicit false

open Sonatina Sonatina.Examples Sonatina.Examples.Branch Sonatina.Examples.BranchCompiler

/-- The frontend accepts one conditional over word zero and two decimal literals. -/
def parse : List String → Option Source
  | ["if", "word0", "then", "return", hi, "else", "return", lo] => do
    let a ← lo.toNat?
    let b ← hi.toNat?
    return ⟨a, b⟩
  | _ => none

private def hexDigit (n : Nat) : Char :=
  Char.ofNat (if n < 10 then 48 + n else 87 + n)

private def hexCode (bs : List UInt8) : String :=
  "0x" ++ String.ofList (bs.flatMap fun b => [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

private def usage : IO UInt32 := do
  IO.eprintln "Usage  lake env lean --run scripts/branch.lean (bytes|gas) WORD if word0 then return N else return M"
  IO.eprintln "Use decimal natural numbers. WORD is reduced modulo 2^256 and the literals modulo 256."
  return 2

private def describe {s : Source} (p : Program s) : String :=
  if constant p then s!"return {result p false}"
  else s!"if flag then return {value p true} else return {value p false}"

private def runBranch (o : Objective) (word : Nat) (s : Source) : IO UInt32 := do
  let cd : CallData := ⟨0, 32, fun i => if i = 0 then word else 0⟩
  let p := chosen o s
  let code := compile o s
  let expected := s.eval (BranchCode.flag cd)
  IO.println s!"if word0 then return {s.onNonzero} else return {s.onZero}"
  IO.println s!"IR       {describe (initial s)}"
  if constant p then
    IO.println s!"folded   {describe p}"
    IO.println s!"straight  {codeSize code} bytes  gas bound {gas o p false} *"
  else
    for shared in [false, true] do
      let name := if shared then "shared" else "duplicated"
      let mark := if share o == shared then " *" else ""
      IO.println s!"{name}  {price .bytes shared} bytes  worst gas bound {worst shared}{mark}"
  IO.println s!"runtime  {hexCode (encode code)}"
  let ir := result p (BranchCode.flag cd)
  match Machine.run cd code 16 ⟨0, [], [], 0, fun _ => 0⟩ with
  | some (g, some ([result], _)) =>
    IO.println s!"word0 {wrap256 word}  source {expected}  IR {ir}  EVM model {result}  path gas bound {g}"
    if ir == expected && result == ir && g == gas o p (BranchCode.flag cd) then
      return 0
    IO.eprintln "Source, IR, or model disagree."
    return 1
  | _ =>
    IO.eprintln "The model did not return one word within 16 steps."
    return 1

def main : List String → IO UInt32
  | objective :: inputWord :: tokens => do
    let some word := inputWord.toNat? | usage
    let some s := parse tokens | usage
    match objective with
    | "bytes" => runBranch .bytes word s
    | "gas" => runBranch .gas word s
    | _ => usage
  | _ => usage
