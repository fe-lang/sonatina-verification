import EvmBridge.Machine
import Sonatina.EvmFunctionSound

/-!
# The machine code of a function and the EVM

The bytes of the machine code of a MiniStele function (`compileFunction`) run the calls of the
function by the code execution function `Ethereum.EVM.Ξ` of EVMLean.

The call is in an execution environment `I` whose code is the bytes of the function and which
can write the storage, on an account map `σ` with the account of the contract. The value of
the call is `I.weiValue`, and the arguments are the words of the data `I.calldata` after the
four bytes of the selector (`callDataOf`, `CallData.args`). `Ξ` starts at the first opcode
with no word on the stack and no word in the memory.

- `XiRuns I σ σ₀ A c r`: `Ξ` comes to the end `r` with each gas of at least `c`
  (`XiRuns.of_gas`), and with a gas below `c` it comes to `r` or has no gas left. The bound
  `c` is the bound of the gas of the run of the machine, with the bounds of `SLOAD` and
  `SSTORE` (`Machine.gasBound`).
- `function_Xi_returns`: a call of the function with returned words is a success of `Ξ` whose
  output is the bytes of these words (`XiEnds`, `Returned`). The storage of the account at the
  end is in the relation of the layout to the storage of the result (`Layout.Rel`), and it has
  the word of the storage of the account before the call at each key that the layout does not
  own (`Layout.Owns`).
- `function_Xi_reverts`: a call of the function that reverts is a revert of `Ξ` with no
  output.
- `function_Xi_short`: a call with data shorter than the selector and the arguments is a
  revert of `Ξ` with no output.

The theorems are `compileFunction_returns`, `compileFunction_reverts`, and
`compileFunction_short` with the run theorem `Xi_ends` of the machine.

References: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Section 9. The EVM semantics: EVMLean (`Ethereum.Semantics`).
-/

set_option autoImplicit false

open Ethereum Ethereum.EVM

namespace Sonatina

/-- `XiRuns I σ σ₀ A c r`: the code execution function `Ξ` comes to the end `r` with each gas
of at least `c`, and with a gas below `c` it comes to `r` or has no gas left. -/
def XiRuns (I : ExecutionEnv) (σ σ₀ : AccountMap) (A : Substate) (c : Nat)
    (r : Option (List Nat × (Nat → Nat))) : Prop :=
  ∀ g : UInt256, (g.toNat < c ∧ Ξ σ σ₀ g A I = .error .OutOfGass) ∨ XiEnds I σ σ₀ g A r

section Runs

variable {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv} {c : Nat}
  {r : Option (List Nat × (Nat → Nat))}

/-- Gas sufficiency: with a gas of at least the bound, `Ξ` comes to the end. -/
theorem XiRuns.of_gas (h : XiRuns I σ σ₀ A c r) {g : UInt256} (hg : c ≤ g.toNat) :
    XiEnds I σ σ₀ g A r := by
  rcases h g with ⟨hlt, _⟩ | hend
  · omega
  · exact hend

/-- A run of the machine from the first configuration of a call to its end, with the bound `c`
of its gas, is a run of `Ξ` on the bytes of the program. -/
theorem XiRuns.of_ends {code : List Opcode} (hsize : codeSize code < 2 ^ 64)
    (hcode : I.code = codeBytes code) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc)
    (h : Machine.Ends (callDataOf I) code (entry σ I) c r) : XiRuns I σ σ₀ A c r :=
  fun _ => Xi_ends hsize hcode hperm hacc h

end Runs

section Function

variable {L : Layout} {f : MiniStele.SFun} {code : List Opcode} {σ σ₀ : AccountMap}
  {A : Substate} {I : ExecutionEnv}

/-- The machine code of a function has less than `2 ^ 64` bytes. -/
theorem compileFunction_codeSize_evm (hc : compileFunction f = some code) :
    codeSize code < 2 ^ 64 :=
  Nat.lt_trans (compileFunction_codeSize hc) (by decide)

/-- A call of the bytes of a function with data shorter than the selector and the arguments:
`Ξ` ends with a revert. -/
theorem function_Xi_short (hc : compileFunction f = some code)
    (hcode : I.code = codeBytes code) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc)
    (hshort : I.calldata.size < 4 + 32 * f.params) :
    ∃ c, XiRuns I σ σ₀ A c none := by
  have hs : wrap256 (callDataOf I).size < 4 + 32 * f.params :=
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) hshort
  obtain ⟨c, hends⟩ := compileFunction_short hc hs (storageOf σ I.codeOwner)
  exact ⟨c, .of_ends (compileFunction_codeSize_evm hc) hcode hperm hacc hends⟩

/-- The data of a call of at least the selector and the arguments, below `2 ^ 256` bytes, is
not shorter than the selector and the arguments for the test of the code. -/
theorem not_short (hsize : I.calldata.size < 2 ^ 256) {n : Nat}
    (hdata : 4 + 32 * n ≤ I.calldata.size) : ¬ wrap256 (callDataOf I).size < 4 + 32 * n := by
  have he : wrap256 (callDataOf I).size = I.calldata.size := Nat.mod_eq_of_lt hsize
  rw [he]
  omega

/-- Semantic preservation of the compilation of a function to the EVM, for a call with a
result. The account of the contract has the bytes of the function, the execution environment
can write the storage, the layout of the storage is a checked layout that covers the function,
and the data of the call has the selector and the arguments. A call of the function with the
value of the call, on the argument words of the data, from a storage in the relation of the
layout to the storage of the account, with the returned words `out`: `Ξ` ends with a success
whose output is the bytes of `out`. The storage `st` of the account at the end is in the
relation of the layout to the storage of the result, and it has the word of the storage of the
account before the call at each key that the layout does not own. -/
theorem function_Xi_returns (hc : compileFunction f = some code) (hok : L.ok = true)
    (hcov : L.coversFunction f = true) (hcode : I.code = codeBytes code)
    (hperm : I.perm = true) (hacc : ∃ acc, σ.get? I.codeOwner = some acc)
    (hsize : I.calldata.size < 2 ^ 256) (hdata : 4 + 32 * f.params ≤ I.calldata.size)
    {store store' : MiniStele.Store} {out : List Nat}
    (hexec : f.Exec I.weiValue.toNat ((callDataOf I).args f.params) store
      (some (out, store')))
    (hrel : L.Rel (MiniStele.stateOf store) (storageOf σ I.codeOwner)) :
    ∃ c st, L.Rel (MiniStele.stateOf store') st ∧
      (∀ k, ¬ L.Owns k → st k = storageOf σ I.codeOwner k) ∧
      XiRuns I σ σ₀ A c (some (out, st)) := by
  obtain ⟨st, c, hrel', hframe, hends⟩ := compileFunction_returns (cd := callDataOf I) hc hok
    hcov (not_short hsize hdata) hexec hrel
  exact ⟨c, st, hrel', hframe,
    .of_ends (compileFunction_codeSize_evm hc) hcode hperm hacc hends⟩

/-- Semantic preservation of the compilation of a function to the EVM, for a call that
reverts: `Ξ` ends with a revert. -/
theorem function_Xi_reverts (hc : compileFunction f = some code) (hok : L.ok = true)
    (hcov : L.coversFunction f = true) (hcode : I.code = codeBytes code)
    (hperm : I.perm = true) (hacc : ∃ acc, σ.get? I.codeOwner = some acc)
    (hsize : I.calldata.size < 2 ^ 256) (hdata : 4 + 32 * f.params ≤ I.calldata.size)
    {store : MiniStele.Store}
    (hexec : f.Exec I.weiValue.toNat ((callDataOf I).args f.params) store none)
    (hrel : L.Rel (MiniStele.stateOf store) (storageOf σ I.codeOwner)) :
    ∃ c, XiRuns I σ σ₀ A c none := by
  obtain ⟨c, hends⟩ := compileFunction_reverts (cd := callDataOf I) hc hok hcov
    (not_short hsize hdata) hexec hrel
  exact ⟨c, .of_ends (compileFunction_codeSize_evm hc) hcode hperm hacc hends⟩

end Function

end Sonatina
