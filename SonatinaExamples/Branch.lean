import SonatinaExamples.Branch.Code
import SonatinaExamples.Branch.Runtime
import SonatinaExamples.Branch.Source

/-!
# Compiling conditional byte and word returns to EVM opcodes

The calling convention tests the first calldata word. The model starts at
PC zero with an empty stack and memory. The result is a single word and
unchanged storage. The gas bound is a cost, outside the source observer.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.BranchCompiler

open Prelude Branch

inductive Objective where
  | bytes
  | gas

/-- Omitting the flag gives the same environment for either calldata input. -/
def constant : Program → Bool
  | ⟨true, _, _, _⟩ => false
  | ⟨false, _, _, _⟩ => true

theorem constant_sound : ∀ (p : Program), constant p = true → ∀ b : Bool, result p false = result p b
  | ⟨false, _, _, _⟩, _, _ => rfl
  | ⟨true, _, _, _⟩, h, _ => nomatch h

def worst (shared : Bool) :=
  max (BranchCode.gas shared false) (BranchCode.gas shared true)

/-- The two jump layouts differ only in the placement of the return suffix.
PUSH1 gives both operands a fixed width. -/
def price : Objective → Bool → Nat
  | .bytes => fun shared => codeSize (BranchCode.emit shared 0 0)
  | .gas => worst

def share (o : Objective) := decide (price o true < price o false)

def emit (o : Objective) (p : Program) : List Opcode :=
  if constant p then BranchCode.plain (value p false)
  else BranchCode.emit (share o) (value p false) (value p true)

def gas (o : Objective) (p : Program) (b : Bool) :=
  if constant p then 16 else BranchCode.gas (share o) b

def cost (o : Objective) (p : Program) : Nat :=
  match o with
  | .bytes => codeSize (emit .bytes p)
  | .gas => max (gas .gas p false) (gas .gas p true)

def chosen (o : Objective) (s : Source) := (select s (cost o)).winner.term

def compile (o : Objective) (s : Source) := emit o (chosen o s)

def bytes (o : Objective) (s : Source) := encode (compile o s)

theorem byteCount (o : Objective) (s : Source) :
    (bytes o s).length = if constant (chosen o s) then 8 else price .bytes (share o) := by
  unfold bytes compile emit
  cases constant (chosen o s) <;> cases o <;> rfl

private theorem literal (p : Program) (b : Bool) :
    (if b then value p true else value p false) % 256 = result p b := by
  cases b <;> rfl

/-- Emission implements the byte observation of the given term. -/
theorem run (o : Objective) (p : Program) (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (emit o p) 16 ⟨0, [], [], 0, st⟩ =
      some (gas o p (BranchCode.flag cd), some ([result p (BranchCode.flag cd)], st)) := by
  let b := BranchCode.flag cd
  unfold emit gas
  cases h : constant p with
  | true =>
    exact (BranchCode.plainRun (value p false) cd st).trans
      (congrArg (fun v => some (16, some ([v], st))) (constant_sound p h b))
  | false =>
    exact (BranchCode.run (share o) (value p false) (value p true) cd st).trans
      (congrArg (fun v => some (BranchCode.gas (share o) b, some ([v], st))) (literal p b))

/-- Transfer the input certificate through any certified rewrite and its emission. -/
theorem runCandidate {s : Source} {p : Program} (o : Objective)
    (input : ∀ b : Bool, s.eval b = result p b) (q : Candidate tests p)
    (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (emit o q.term) 16 ⟨0, [], [], 0, st⟩ =
      some (gas o q.term (BranchCode.flag cd), some ([s.eval (BranchCode.flag cd)], st)) :=
  let b := BranchCode.flag cd
  let same := (input b).trans (q.correct b)
  (run o q.term cd st).trans
    (congrArg (fun v => some (gas o q.term b, some ([v], st))) same.symm)

theorem correct (o : Objective) (s : Source) (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (compile o s) 16 ⟨0, [], [], 0, st⟩ =
      some (gas o (chosen o s) (BranchCode.flag cd), some ([s.eval (BranchCode.flag cd)], st)) :=
  runCandidate o (initialCorrect s) (select s (cost o)).winner cd st

end Sonatina.Examples.BranchCompiler

namespace Sonatina.Examples.Runtime

open BranchCode
open BranchCompiler (Objective)

/-- PUSH1 has fixed width for every supported load offset. -/
def price (o : Objective) (shared : Bool) : Nat :=
  match o with
  | .bytes => codeSize (emitLoads shared xSlot ySlot)
  | .gas => max (loadGas shared false) (loadGas shared true)

def share (o : Objective) : Bool := decide (price o true < price o false)

def cost (o : Objective) (p : Program) : Nat :=
  match o with
  | .bytes => codeSize (emit (share o) p)
  | .gas => max (pathGas (share o) p false) (pathGas (share o) p true)

def chosen (o : Objective) (s : Source) := (select s (cost o)).winner.term

def compile (o : Objective) (s : Source) := emit (share o) (chosen o s)

theorem correct (o : Objective) (s : Source) (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (compile o s) 16 ⟨0, [], [], 0, st⟩ =
      some (pathGas (share o) (chosen o s) (flag cd), some ([s.eval cd], st)) :=
  runSelected (share o) s (cost o) [reduced s] cd st

/-- The byte size is bounded for either layout, including a folded branch.
Every encoded jump operand fits and names an instruction boundary. -/
theorem layout (o : Objective) (s : Source) :
    ValidTargets (compile o s) ∧ (encode (compile o s)).length ≤ 24 := by
  refine ⟨targets _ _, ?_⟩
  unfold compile
  rw [byteCount]
  split
  · decide
  · split <;> decide

end Sonatina.Examples.Runtime
