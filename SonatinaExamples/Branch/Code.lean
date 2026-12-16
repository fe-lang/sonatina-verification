import Prelude
import Backend.Evm

/-!
# Branches with a shared or duplicated return

The first calldata word selects one of two literals or calldata loads.
A shared return uses a jump from the zero arm and fallthrough from the
nonzero arm. PUSH1 gives placeholders and resolved jumps the same size.
-/

set_option autoImplicit false

namespace Sonatina.Examples.BranchCode

open Prelude

private def push1 := Opcode.push ⟨0, by decide⟩

private def header (dest : Nat) : List Opcode :=
  [.push0, .calldataload, push1 dest, .jumpi]

private def suffix : List Opcode :=
  [.push0, .mstore, push1 32, .push0, .ret]

/-- Jump operands are byte offsets of JUMPDEST instructions. -/
private def layout (shared : Bool) (onZero onNonzero : List Opcode) : List Opcode :=
  let other := .jumpdest :: onNonzero
  if shared then
    let first := fun dest => onZero ++ [push1 dest, .jump]
    let dest := codeSize (header 0 ++ first 0)
    let common := codeSize (header 0 ++ first 0 ++ other)
    header dest ++ first common ++ other ++ [.jumpdest] ++ suffix
  else
    let first := onZero ++ suffix
    let dest := codeSize (header 0 ++ first)
    header dest ++ first ++ other ++ suffix

def emit (shared : Bool) (onZero onNonzero : Nat) : List Opcode :=
  layout shared [push1 onZero] [push1 onNonzero]

def flag (cd : CallData) : Bool := wrap256 (cd.word 0) != 0

/-- Sum of the machine's gas bounds along the selected path. -/
def gas (shared flag : Bool) : Nat :=
  if shared then (if flag then 36 else 46) else (if flag then 35 else 34)

private abbrev Result := Option (Nat × Option (List Nat × (Nat → Nat)))

private def charge (g : Nat) (r : Result) : Result :=
  r.map fun p => (g + p.1, p.2)

private def fromArm (shared b : Bool) (onZero onNonzero : Nat) (cd : CallData)
    (storage : Nat → Nat) : Result :=
  let pc := if b then (if shared then 7 else 10) else 4
  Machine.run cd (emit shared onZero onNonzero) 12 ⟨pc, [], [], 0, storage⟩

private def arm (shared b : Bool) (onZero onNonzero : Nat) (cd : CallData)
    (storage : Nat → Nat) : Prop :=
  fromArm shared b onZero onNonzero cd storage =
    some (gas shared b - 18, some ([(if b then onNonzero else onZero) % 256], storage))

private theorem dupZero (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    arm false false onZero onNonzero cd storage := by
  with_unfolding_all rfl

private theorem dupNonzero (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    arm false true onZero onNonzero cd storage := by
  with_unfolding_all rfl

private theorem sharedZero (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    arm true false onZero onNonzero cd storage := by
  with_unfolding_all rfl

private theorem sharedNonzero (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    arm true true onZero onNonzero cd storage := by
  with_unfolding_all rfl

private def headCost (out : Result) : Result :=
  charge 2 (charge 3 (charge 3 (charge 10 out)))

/-- The loaded word selects the successor PC of JUMPI. -/
private theorem dispatch (shared : Bool) (onZero onNonzero : Nat) (cd : CallData)
    (storage : Nat → Nat) (word : Nat) :
    charge 2 (charge 3 (Machine.run cd (emit shared onZero onNonzero)
      14 ⟨2,[word],[],0,storage⟩)) =
    headCost (fromArm shared (word != 0) onZero onNonzero cd storage) := by
  cases shared <;> cases word <;> with_unfolding_all rfl

private theorem bothArms (shared b : Bool) (onZero onNonzero : Nat) (cd : CallData)
    (storage : Nat → Nat) :
    headCost (fromArm shared b onZero onNonzero cd storage) =
    some (gas shared b, some ([(if b then onNonzero else onZero) % 256], storage)) := by
  cases shared <;> cases b
  · exact congrArg headCost (dupZero onZero onNonzero cd storage)
  · exact congrArg headCost (dupNonzero onZero onNonzero cd storage)
  · exact congrArg headCost (sharedZero onZero onNonzero cd storage)
  · exact congrArg headCost (sharedNonzero onZero onNonzero cd storage)

/-- Both layouts terminate within sixteen steps and preserve all storage. -/
theorem run (shared : Bool) (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    Machine.run cd (emit shared onZero onNonzero) 16 ⟨0,[],[],0,storage⟩ =
      some (gas shared (flag cd), some ([(if flag cd then onNonzero else onZero) % 256], storage)) := by
  cases shared
  · with_unfolding_all
      exact (dispatch false onZero onNonzero cd storage (wrap256 (cd.word 0))).trans
        (bothArms false (flag cd) onZero onNonzero cd storage)
  · with_unfolding_all
      exact (dispatch true onZero onNonzero cd storage (wrap256 (cd.word 0))).trans
        (bothArms true (flag cd) onZero onNonzero cd storage)

/-- Return one literal without reading calldata. -/
def plain (n : Nat) := push1 n :: suffix

theorem plainRun (n : Nat) (cd : CallData) (storage : Nat → Nat) :
    Machine.run cd (plain n) 16 ⟨0,[],[],0,storage⟩ =
      some (16, some ([n % 256], storage)) := by
  with_unfolding_all rfl

/-! ## Runtime calldata operands -/

/-- The bytecode starts at PC zero, with an empty stack and memory. -/
theorem entryWellFormed (st : Nat → Nat) (h : ∀ k, st k < wordMod) :
    Machine.WellFormed ⟨0, [], [], 0, st⟩ where
  stack_len := Nat.zero_le _
  mem_len := Nat.le_refl _
  stack_lt := fun _ hx => nomatch hx
  mem_lt := fun _ hx => nomatch hx
  storage_lt := h

/-- PUSH1 encodes a byte offset. CALLDATALOAD returns the full word. -/
def load (cd : CallData) (a : Fin 256) : Nat := wrap256 (cd.word a.val)

private def readWord (a : Fin 256) : List Opcode := [push1 a.val, .calldataload]

def emitLoads (shared : Bool) (lo hi : Fin 256) : List Opcode :=
  layout shared (readWord lo) (readWord hi)

def plainLoad (a : Fin 256) : List Opcode := readWord a ++ suffix

def loadGas (shared b : Bool) := gas shared b + 3

def plainLoadGas := 19

theorem loadByteCount (shared : Bool) (lo hi : Fin 256) :
    (encode (emitLoads shared lo hi)).length = if shared then 22 else 24 := by
  cases shared <;> rfl

theorem plainLoadByteCount (a : Fin 256) : (encode (plainLoad a)).length = 9 := rfl

set_option backward.match.sparseCases false in
/-- Every jump immediately follows a PUSH1 with an in-range byte offset
that resolves to a JUMPDEST in the same program. -/
def ValidTargets (code : List Opcode) : Prop :=
  let rec check (prev : Option Opcode) : List Opcode → Prop
    | [] => True
    | op :: ops =>
      let rest := check (some op) ops
      match op with
      | .jump | .jumpi =>
        (∃ a k, prev = some (push1 a) ∧ a < 256 ∧ jumpTarget code a = some k) ∧ rest
      | _ => rest
  check none code

theorem loadTargets (shared : Bool) (lo hi : Fin 256) : ValidTargets (emitLoads shared lo hi) := by
  cases shared
  · exact ⟨⟨14, 11, rfl, by decide, rfl⟩, True.intro⟩
  · exact ⟨⟨11, 8, rfl, by decide, rfl⟩, ⟨15, 11, rfl, by decide, rfl⟩, True.intro⟩

theorem plainLoadTargets (a : Fin 256) : ValidTargets (plainLoad a) := True.intro

private theorem smallOffset (n : Nat) (h : n < 256) : n % 256 = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 256 ≤ n.succ then n.succ.modCore 256 else n.succ) = n.succ
    exact if_neg (Nat.not_le_of_gt h)

private theorem operand (a : Fin 256) (cd : CallData) :
    wrap256 (cd.word (a.val % 256)) = load cd a :=
  congrArg (fun x => wrap256 (cd.word x)) (smallOffset a.val a.isLt)

theorem plainLoadRun (a : Fin 256) (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (plainLoad a) 16 ⟨0, [], [], 0, st⟩ =
      some (plainLoadGas, some ([load cd a], st)) := by
  with_unfolding_all
    exact congrArg (fun x => some (plainLoadGas, some ([x], st))) (operand a cd)

private def fromLoad (shared b : Bool) (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat) :
    Result :=
  let pc := if b then (if shared then 8 else 11) else 4
  Machine.run cd (emitLoads shared lo hi) 12 ⟨pc, [], [], 0, st⟩

private theorem dispatchLoads (shared : Bool) (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat)
    (word : Nat) :
    charge 2 (charge 3 (Machine.run cd (emitLoads shared lo hi) 14 ⟨2, [word], [], 0, st⟩)) =
      headCost (fromLoad shared (word != 0) lo hi cd st) := by
  cases shared <;> cases word <;> with_unfolding_all rfl

private def loadArm (shared b : Bool) (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat) : Prop :=
  fromLoad shared b lo hi cd st =
    some (loadGas shared b - 18, some ([wrap256 (cd.word ((if b then hi else lo).val % 256))], st))

private theorem dupLoadZero (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat) :
    loadArm false false lo hi cd st := by
  with_unfolding_all rfl

private theorem dupLoadNonzero (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat) :
    loadArm false true lo hi cd st := by
  with_unfolding_all rfl

private theorem sharedLoadZero (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat) :
    loadArm true false lo hi cd st := by
  with_unfolding_all rfl

private theorem sharedLoadNonzero (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat) :
    loadArm true true lo hi cd st := by
  with_unfolding_all rfl

private theorem bothLoads (shared b : Bool) (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat) :
    headCost (fromLoad shared b lo hi cd st) =
      some (loadGas shared b, some ([load cd (if b then hi else lo)], st)) := by
  refine Eq.trans ?_ (congrArg (fun x => some (loadGas shared b, some ([x], st)))
    (operand (if b then hi else lo) cd))
  cases shared <;> cases b
  · exact congrArg headCost (dupLoadZero lo hi cd st)
  · exact congrArg headCost (dupLoadNonzero lo hi cd st)
  · exact congrArg headCost (sharedLoadZero lo hi cd st)
  · exact congrArg headCost (sharedLoadNonzero lo hi cd st)

/-- Dispatch reads the flag at offset zero, then the chosen operand.
Both layouts use at most sixteen steps and leave storage unchanged. -/
theorem runLoads (shared : Bool) (lo hi : Fin 256) (cd : CallData) (st : Nat → Nat) :
    Machine.run cd (emitLoads shared lo hi) 16 ⟨0, [], [], 0, st⟩ =
      some (loadGas shared (flag cd), some ([load cd (if flag cd then hi else lo)], st)) := by
  cases shared
  · with_unfolding_all
      exact (dispatchLoads false lo hi cd st (wrap256 (cd.word 0))).trans
        (bothLoads false (flag cd) lo hi cd st)
  · with_unfolding_all
      exact (dispatchLoads true lo hi cd st (wrap256 (cd.word 0))).trans
        (bothLoads true (flag cd) lo hi cd st)

end Sonatina.Examples.BranchCode
