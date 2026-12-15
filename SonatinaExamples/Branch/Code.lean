import Prelude
import Backend.Evm

/-!
# Branches with a shared or duplicated return

The first calldata word selects one of two one-byte literals. A shared return
uses a jump from the zero arm and fallthrough from the nonzero arm. Every
destination uses PUSH1, so placeholders have the same size as resolved code.
-/

set_option autoImplicit false

namespace Sonatina.Examples.BranchCode

open Prelude
open scoped Prelude

private def push1 := Opcode.push ⟨0, by decide⟩

private def header (dest : Nat) : List Opcode :=
  [.push0, .calldataload, push1 dest, .jumpi]

private def suffix : List Opcode :=
  [.push0, .mstore, push1 32, .push0, .ret]

/-- Jump operands are byte offsets of JUMPDEST instructions. -/
def emit (shared : Bool) (onZero onNonzero : Nat) : List Opcode :=
  let other := [Opcode.jumpdest, push1 onNonzero]
  if shared then
    let first := fun dest => [push1 onZero, push1 dest, Opcode.jump]
    let dest := codeSize (header 0 ++ first 0)
    let common := codeSize (header 0 ++ first 0 ++ other)
    header dest ++ first common ++ other ++ [.jumpdest] ++ suffix
  else
    let first := [push1 onZero] ++ suffix
    let dest := codeSize (header 0 ++ first)
    header dest ++ first ++ other ++ suffix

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
    (storage : Nat → Nat) :=
  fromArm shared b onZero onNonzero cd storage ≡
    some (gas shared b - 18, some ([(if b then onNonzero else onZero) % 256], storage))

private def dupZero (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    arm false false onZero onNonzero cd storage := by
  with_unfolding_all exact .refl

private def dupNonzero (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    arm false true onZero onNonzero cd storage := by
  with_unfolding_all exact .refl

private def sharedZero (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    arm true false onZero onNonzero cd storage := by
  with_unfolding_all exact .refl

private def sharedNonzero (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    arm true true onZero onNonzero cd storage := by
  with_unfolding_all exact .refl

private def headCost (out : Result) : Result :=
  charge 2 (charge 3 (charge 3 (charge 10 out)))

/-- The loaded word selects the successor PC of JUMPI. -/
private def dispatch (shared : Bool) (onZero onNonzero : Nat) (cd : CallData)
    (storage : Nat → Nat) (word : Nat) :
    charge 2 (charge 3 (Machine.run cd (emit shared onZero onNonzero)
      14 ⟨2,[word],[],0,storage⟩)) ≡
    headCost (fromArm shared (word != 0) onZero onNonzero cd storage) := by
  cases shared <;> cases word <;> with_unfolding_all exact .refl

private def bothArms (shared b : Bool) (onZero onNonzero : Nat) (cd : CallData)
    (storage : Nat → Nat) :
    headCost (fromArm shared b onZero onNonzero cd storage) ≡
    some (gas shared b, some ([(if b then onNonzero else onZero) % 256], storage)) := by
  cases shared <;> cases b
  · exact Identity.cong headCost (dupZero onZero onNonzero cd storage)
  · exact Identity.cong headCost (dupNonzero onZero onNonzero cd storage)
  · exact Identity.cong headCost (sharedZero onZero onNonzero cd storage)
  · exact Identity.cong headCost (sharedNonzero onZero onNonzero cd storage)

/-- Both layouts terminate within sixteen steps and preserve all storage. -/
def run (shared : Bool) (onZero onNonzero : Nat) (cd : CallData) (storage : Nat → Nat) :
    Machine.run cd (emit shared onZero onNonzero) 16 ⟨0,[],[],0,storage⟩ ≡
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

def plainRun (n : Nat) (cd : CallData) (storage : Nat → Nat) :
    Machine.run cd (plain n) 16 ⟨0,[],[],0,storage⟩ ≡
      some (16, some ([n % 256], storage)) := by
  with_unfolding_all exact .refl

end Sonatina.Examples.BranchCode
