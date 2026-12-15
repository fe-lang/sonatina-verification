import SonatinaExamples.Branch.Code
import SonatinaExamples.Branch.Source

/-!
# Compiling a conditional byte return to EVM opcodes

The calling convention tests the first calldata word. The model starts at
PC zero with an empty stack and memory. The result is a single word and
unchanged storage. The gas bound is a cost, outside the source observer.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.BranchCompiler

open Prelude Branch
open scoped Prelude

inductive Objective where
  | bytes
  | gas

variable {s : Source}

/-- A command with no flag port receives the same environment for both inputs. -/
def constant? : (p : Program s) → Option ((b : Bool) → result p false ≡ result p b)
  | ⟨.prd (.atom .flag) :: _, _, _, _⟩ => none
  | ⟨[], _, _, _⟩ => some fun _ => .refl
  | ⟨.cns _ :: _, _, _, _⟩ => some fun _ => .refl
  | ⟨.prd (.atom .word) :: _, _, _, _⟩ => some fun _ => .refl
  | ⟨.prd (.tensor _ _) :: _, _, _, _⟩ => some fun _ => .refl

def constant (p : Program s) := (constant? p).isSome

def worst (shared : Bool) :=
  max (BranchCode.gas shared false) (BranchCode.gas shared true)

/-- The two jump layouts differ only in the placement of the return suffix.
PUSH1 gives both operands a fixed width. -/
def price : Objective → Bool → Nat
  | .bytes => fun shared => codeSize (BranchCode.emit shared 0 0)
  | .gas => worst

def share (o : Objective) := decide (price o true < price o false)

def emit (o : Objective) (p : Program s) : List Opcode :=
  if constant p then BranchCode.plain (value p false)
  else BranchCode.emit (share o) (value p false) (value p true)

def gas (o : Objective) (p : Program s) (b : Bool) :=
  if constant p then 16 else BranchCode.gas (share o) b

def cost (o : Objective) (p : Program s) : Nat :=
  match o with
  | .bytes => codeSize (emit .bytes p)
  | .gas => max (gas .gas p false) (gas .gas p true)

def chosen (o : Objective) (s : Source) := (select s (cost o)).winner.term

def compile (o : Objective) (s : Source) := emit o (chosen o s)

def bytes (o : Objective) (s : Source) := encode (compile o s)

def byteCount (o : Objective) (s : Source) :
    (bytes o s).length ≡ if constant (chosen o s) then 8 else price .bytes (share o) := by
  unfold bytes compile emit
  cases constant (chosen o s) <;> cases o <;> exact .refl

private def literal (p : Program s) (b : Bool) :
    (if b then value p true else value p false) % 256 ≡ result p b := by
  cases b <;> exact .refl

/-- Execution for any admitted IR term, including both forms of lowering. -/
def run (o : Objective) (p : Program s) (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (emit o p) 16 ⟨0, [], [], 0, st⟩ ≡
      some (gas o p (BranchCode.flag cd), some ([result p (BranchCode.flag cd)], st)) := by
  let b := BranchCode.flag cd
  unfold emit gas
  cases h : constant p with
  | true =>
    exact (BranchCode.plainRun (value p false) cd st).trans
      (Identity.cong (fun v => some (16, some ([v], st))) ((constant? p).get h b))
  | false =>
    exact (BranchCode.run (share o) (value p false) (value p true) cd st).trans
      (Identity.cong (fun v => some (BranchCode.gas (share o) b, some ([v], st))) (literal p b))

def correct (o : Objective) (s : Source) (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (compile o s) 16 ⟨0, [], [], 0, st⟩ ≡
      some (gas o (chosen o s) (BranchCode.flag cd), some ([s.eval (BranchCode.flag cd)], st)) :=
  let b := BranchCode.flag cd
  let same := (implements (initial s) b).trans ((select s (cost o)).winner.correct b)
  (run o (chosen o s) cd st).trans
    (Identity.cong (fun v => some (gas o (chosen o s) b, some ([v], st))) same.symm)

end Sonatina.Examples.BranchCompiler
