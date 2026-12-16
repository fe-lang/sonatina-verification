import SonatinaExamples.Branch

/-! Command-line frontend and runner for conditional byte and word returns. -/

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
  IO.eprintln "   or  lake env lean --run scripts/branch.lean (bytes|gas) WORD X Y if word0 then return word2 else return word1"
  IO.eprintln "Either arm may select word1 (X) or word2 (Y). Use decimal inputs. Words wrap at 256 bits and literals at 8 bits."
  return 2

private def describe (p : Program) : String :=
  if constant p then s!"return {result p false}"
  else s!"if flag then return {value p true} else return {value p false}"

private def checkRun (code : List Opcode) (cd : CallData) (expected ir bound : Nat) :
    IO UInt32 := do
  IO.println s!"runtime  {hexCode (encode code)}"
  match Machine.run cd code 16 ⟨0, [], [], 0, fun _ => 0⟩ with
  | some (g, some ([value], _)) =>
    IO.println s!"word0 {wrap256 (cd.word 0)}  source {expected}  IR {ir}  EVM model {value}  path gas bound {g}"
    if ir == expected && value == ir && g == bound then return 0
    IO.eprintln "Source, IR, or model disagree."
    return 1
  | _ =>
    IO.eprintln "The model did not return one word within 16 steps."
    return 1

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
  checkRun code cd expected (result p (BranchCode.flag cd)) (gas o p (BranchCode.flag cd))

private def slot : String → Option Runtime.Input
  | "word1" => some .x
  | "word2" => some .y
  | _ => none

private def runWords (o : Objective) (s : Runtime.Source) (word x y : Nat) : IO UInt32 := do
  let p := Runtime.chosen o s
  let code := Runtime.compile o s
  let a := (Runtime.operands p).val
  IO.println s!"operand offsets  zero {a.1.val}  nonzero {a.2.val}  {codeSize code} bytes"
  let cd : CallData := ⟨0, 96, fun | 0 => word | 32 => x | 64 => y | _ => 0⟩
  checkRun code cd (s.eval cd) (Runtime.result p cd)
    (Runtime.pathGas (Runtime.share o) p (BranchCode.flag cd))

def main : List String → IO UInt32
  | objective :: inputWord :: tokens => do
    let some word := inputWord.toNat? | usage
    let o : Objective ← match objective with
      | "bytes" => pure .bytes
      | "gas" => pure .gas
      | _ => return ← usage
    match tokens with
    | [a, b, "if", "word0", "then", "return", hi, "else", "return", lo] =>
      let some x := a.toNat? | usage
      let some y := b.toNat? | usage
      let some onZero := slot lo | usage
      let some onNonzero := slot hi | usage
      runWords o ⟨onZero, onNonzero⟩ word x y
    | _ =>
      let some s := parse tokens | usage
      runBranch o word s
  | _ => usage
