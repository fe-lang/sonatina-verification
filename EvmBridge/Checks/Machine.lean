import EvmBridge.Machine
import Sonatina.Checks.EvmMachine
import Sonatina.KernelCompare

/-!
# Checks of the run of the EVM on the bytes of programs

The programs are those of `Sonatina.Checks.EvmMachine`.

1. Instances of the run theorem `Xi_ends_of_gas`. On each account map with the account of the
   contract, in each execution environment with the bytes of the program and the permission to
   write the storage, and with a gas of at least the bound of the run, the code execution
   function `Ξ` of EVMLean ends with the returned words and the storage of the run, or with a
   revert. The instance for the storage write has `SLOAD` and `SSTORE` in its bound. The kernel
   compares the two sides of the equality of each run.
2. Runs of `Ξ` of EVMLean on the bytes of the programs (`evmRun`) against the runs of the
   machine from the first configuration of the same call (`entryRun`): equal returned words and
   storage slots, or a revert in both. The gas that `Ξ` uses is the bound of the machine for
   each run with no `SLOAD` and no `SSTORE`, and is below the bound for the others. With one
   unit of gas below its use, `Ξ` has no gas left. These checks are compiled observations.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmBridge

open Ethereum Ethereum.EVM
open Sonatina.Checks.EvmMachine (sum increment refuse triangle arithmetic memorySlice)

/-! ### Instances of the run theorem

The bound of the gas of a run from a state with variables is a term of the arithmetic of
natural numbers with free variables, and `kernel_rfl` gives the equality of the run to the
kernel. -/

/-- The sum: a success with the word `12` and with the storage of the contract. -/
example {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}
    (hcode : I.code = codeBytes sum) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc) (hgas : 22 ≤ g.toNat) :
    ∃ (σ' : AccountMap) (g' : UInt256) (A' : Substate) (out : ByteArray),
      Ξ σ σ₀ g A I = .ok (.success (σ', g', A') out)
        ∧ Returned I [12] (storageOf σ I.codeOwner) σ' out :=
  Xi_ends_of_gas (r := some ([12], storageOf σ I.codeOwner)) (by decide) hcode hperm hacc
    (Machine.run_sound 8 _ _ _ (by kernel_rfl)) hgas

/-- The storage write: a success with no word, and with the storage of the contract where the
slot `0` has the sum of its word and of the word of the data of the call from the position
`4`. -/
example {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}
    (hcode : I.code = codeBytes increment) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc) (hgas : 24213 ≤ g.toNat) :
    ∃ (σ' : AccountMap) (g' : UInt256) (A' : Substate) (out : ByteArray),
      Ξ σ σ₀ g A I = .ok (.success (σ', g', A') out)
        ∧ Returned I []
            (fun j =>
              if j = 0 then
                wrap256 (storageOf σ I.codeOwner 0
                  + wrap256 (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat)
              else storageOf σ I.codeOwner j)
            σ' out :=
  Xi_ends_of_gas
    (r := some ([], fun j =>
      if j = 0 then
        wrap256 (storageOf σ I.codeOwner 0
          + wrap256 (uInt256OfByteArray (I.calldata.readBytes 4 32)).toNat)
      else storageOf σ I.codeOwner j))
    (by decide) hcode hperm hacc (Machine.run_sound 8 _ _ _ (by kernel_rfl)) hgas

/-- The revert: a revert with no output. -/
example {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {g : UInt256}
    (hcode : I.code = codeBytes refuse) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc) (hgas : 4 ≤ g.toNat) :
    ∃ g', Ξ σ σ₀ g A I = .ok (.revert g' ByteArray.empty) :=
  Xi_ends_of_gas (r := none) (by decide) hcode hperm hacc
    (Machine.run_sound 3 _ _ _ (by kernel_rfl)) hgas

/-! ### Runs of the EVM -/

/-- The account of the contract. -/
def owner : AccountAddress := .ofNat 256

/-- An account map with the account of the contract, with the words `slots` at its first
storage slots. -/
def accounts (slots : List Nat) : AccountMap :=
  (∅ : AccountMap).insert owner
    { (default : Account) with
      storage := ((List.range slots.length).zip slots).foldl
        (fun m (k, v) => m.insert (.ofNat k) (.ofNat v)) ∅ }

/-- The execution environment of a call of the contract with the value `cv` and with the data
of four bytes and the argument words `args`. -/
def env (code : List Opcode) (cv : Nat) (args : List Nat) : ExecutionEnv :=
  { (default : ExecutionEnv) with
    codeOwner := owner
    perm := true
    weiValue := .ofNat cv
    calldata := ⟨#[0, 0, 0, 0]⟩ ++ wordsBytes (args.map UInt256.ofNat)
    code := codeBytes code }

/-- An observation of a run: a gas with the returned words and the first storage slots, a gas
with a revert, a run with no gas left, or another end. -/
inductive Observation where
  | returned (gas : Nat) (words slots : List Nat)
  | reverted (gas : Nat)
  | outOfGas
  | other
  deriving DecidableEq

/-- The words of an output of a whole number of words. -/
def wordsOf (out : ByteArray) : Option (List Nat) :=
  if out.size % 32 = 0 then
    some ((List.range (out.size / 32)).map fun i =>
      (uInt256OfByteArray (out.extract (32 * i) (32 * i + 32))).toNat)
  else none

/-- The run of the code execution function `Ξ` of EVMLean on the bytes of a program with the
gas `gas`, from the first `slots.length` storage slots `slots`. The gas of the observation is
the gas that the run uses. -/
def evmRun (code : List Opcode) (gas cv : Nat) (args slots : List Nat) : Observation :=
  match Ξ (accounts slots) (accounts slots) (.ofNat gas) default (env code cv args) with
  | .ok (.success (σ', g', _) out) =>
      match wordsOf out with
      | some ws =>
          .returned (gas - g'.toNat) ws ((List.range slots.length).map (storageOf σ' owner))
      | none => .other
  | .ok (.revert g' out) => if out.size = 0 then .reverted (gas - g'.toNat) else .other
  | .error .OutOfGass => .outOfGas
  | .error _ => .other

/-- The run of the machine from the first configuration of the same call (`entry`,
`callDataOf`). The gas of the observation is the bound of the gas of the run. -/
def entryRun (code : List Opcode) (fuel cv : Nat) (args slots : List Nat) : Observation :=
  match Machine.run (callDataOf (env code cv args)) code fuel
      (entry (accounts slots) (env code cv args)) with
  | some (bound, some (data, storage)) =>
      .returned bound data ((List.range slots.length).map storage)
  | some (bound, none) => .reverted bound
  | none => .other

/-! #### The sum -/

#guard evmRun sum 100 0 [] [] = .returned 22 [12] []
#guard entryRun sum 8 0 [] [] = .returned 22 [12] []
#guard evmRun sum 22 0 [] [] = .returned 22 [12] []
#guard evmRun sum 21 0 [] [] = .outOfGas

/-! #### The storage write

A write of a word that is not zero to a slot with a word that is not zero uses the gas 5013. A
write to a slot with the word zero uses the gas 22113. The bound of the machine is 24213 for
both. -/

#guard evmRun increment 30000 0 [5] [10] = .returned 5013 [] [15]
#guard entryRun increment 8 0 [5] [10] = .returned 24213 [] [15]
#guard evmRun increment 5013 0 [5] [10] = .returned 5013 [] [15]
#guard evmRun increment 5012 0 [5] [10] = .outOfGas

#guard evmRun increment 30000 0 [5] [0] = .returned 22113 [] [5]
#guard entryRun increment 8 0 [5] [0] = .returned 24213 [] [5]
#guard evmRun increment 22113 0 [5] [0] = .returned 22113 [] [5]
#guard evmRun increment 22112 0 [5] [0] = .outOfGas

#guard evmRun increment 30000 0 [2] [2 ^ 256 - 1, 7] = .returned 5013 [] [1, 7]
#guard entryRun increment 8 0 [2] [2 ^ 256 - 1, 7] = .returned 24213 [] [1, 7]

/-! #### The revert -/

#guard evmRun refuse 100 0 [] [] = .reverted 4
#guard entryRun refuse 3 0 [] [] = .reverted 4
#guard evmRun refuse 3 0 [] [] = .outOfGas

/-! #### The loop -/

#guard evmRun triangle 100000 0 [0] [] = .returned 59 [0] []
#guard entryRun triangle 1000 0 [0] [] = .returned 59 [0] []

#guard evmRun triangle 100000 0 [3] [] = .returned 215 [6] []
#guard entryRun triangle 1000 0 [3] [] = .returned 215 [6] []
#guard evmRun triangle 215 0 [3] [] = .returned 215 [6] []
#guard evmRun triangle 214 0 [3] [] = .outOfGas

#guard evmRun triangle 100000 0 [100] [] = .returned 5259 [5050] []
#guard entryRun triangle 10000 0 [100] [] = .returned 5259 [5050] []

#guard evmRun triangle 100000 1 [3] [] = .reverted 20
#guard entryRun triangle 1000 1 [3] [] = .reverted 20

/-! #### The arithmetic operations -/

#guard evmRun arithmetic 100000 0 [3] [] =
  .returned 148 [5, 2, 0, 0, 2 ^ 256 - 1, 2 ^ 256 - 2, 36, 1] []
#guard entryRun arithmetic 100 0 [3] [] =
  .returned 148 [5, 2, 0, 0, 2 ^ 256 - 1, 2 ^ 256 - 2, 36, 1] []

/-! #### Random-access `MLOAD`, `MSTORE`, and slice `RETURN` -/

#guard evmRun memorySlice 100000 0 [] [] = .returned 55 [11, 22] []
#guard entryRun memorySlice 100 0 [] [] = .returned 55 [11, 22] []
#guard evmRun memorySlice 55 0 [] [] = .returned 55 [11, 22] []
#guard evmRun memorySlice 54 0 [] [] = .outOfGas

/-! ### Axioms -/

/--
info: 'Sonatina.Xi_ends' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Sonatina.Xi_ends

/--
info: 'Sonatina.Xi_ends_of_gas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Sonatina.Xi_ends_of_gas

end Sonatina.Checks.EvmBridge
