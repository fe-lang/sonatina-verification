import EvmBridge.Function
import Frontend.Compile

/-!
# The machine code of a transition of a Stele contract and the EVM

The bytes of the machine code of a transition of a Stele contract (`compileTransition`) run
the calls of the MiniStele function of the transition by the code execution function
`Ethereum.EVM.Ξ` of EVMLean.

- `transition_Xi_returns`: a call of the function with returned words is a success of `Ξ`
  whose output is the bytes of these words. The storage of the account at the end is in the
  relation of the layout of the contract to the storage of the result, and it has the word of
  the storage of the account before the call at each key that the layout does not own
  (`Layout.Owns`): the theorem gives the word of the storage at the end at each key.
- `transition_Xi_reverts`: a call of the function that reverts is a revert of `Ξ` with no
  output.
- `transition_Xi_short`: a call with data shorter than the selector and the arguments is a
  revert of `Ξ` with no output.

Each end is with a bound of the gas (`XiRuns`): with a gas of at least the bound `Ξ` comes to
the end, and with a gas below the bound it comes to the end or has no gas left.

The theorems are `function_Xi_returns`, `function_Xi_reverts`, and `function_Xi_short` for
the parts of the machine code (`compileTransition_eq_ok`): the layout of the storage of the
contract is a checked layout that covers the function.
-/

set_option autoImplicit false

open Ethereum Ethereum.EVM

namespace Frontend

open Sonatina Sonatina.MiniStele

variable {contract : Stele.ContractDecl} {name : String} {c : Compiled} {σ σ₀ : AccountMap}
  {A : Substate} {I : ExecutionEnv}

/-- A call of the bytes of a transition with data shorter than the selector and the arguments:
`Ξ` ends with a revert. -/
theorem transition_Xi_short (h : compileTransition contract name = .ok c)
    (hcode : I.code = codeBytes c.code) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc)
    (hshort : I.calldata.size < 4 + 32 * c.function.params) :
    ∃ gas, XiRuns I σ σ₀ A gas none :=
  function_Xi_short (compileTransition_eq_ok h).2.2.2.2 hcode hperm hacc hshort

/-- Semantic preservation of the compilation of a transition to the EVM, for a call with a
result. The account of the contract has the bytes of the transition, the execution environment
can write the storage, and the data of the call has the selector and the arguments. A call of
the function of the transition with the value of the call, on the argument words of the data,
from a storage in the relation of the layout to the storage of the account, with the returned
words `out`: `Ξ` ends with a success whose output is the bytes of `out`. The storage `st` of
the account at the end is in the relation of the layout to the storage of the result, and it
has the word of the storage of the account before the call at each key that the layout does
not own. -/
theorem transition_Xi_returns (h : compileTransition contract name = .ok c)
    (hcode : I.code = codeBytes c.code) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc) (hsize : I.calldata.size < 2 ^ 256)
    (hdata : 4 + 32 * c.function.params ≤ I.calldata.size)
    {store store' : Store} {out : List Nat}
    (hexec : c.function.Exec I.weiValue.toNat ((callDataOf I).args c.function.params) store
      (some (out, store')))
    (hrel : c.layout.Rel (stateOf store) (storageOf σ I.codeOwner)) :
    ∃ gas st, c.layout.Rel (stateOf store') st ∧
      (∀ k, ¬ c.layout.Owns k → st k = storageOf σ I.codeOwner k) ∧
      XiRuns I σ σ₀ A gas (some (out, st)) :=
  have hc := compileTransition_eq_ok h
  function_Xi_returns hc.2.2.2.2 hc.2.2.1 hc.2.2.2.1 hcode hperm hacc hsize hdata hexec hrel

/-- Semantic preservation of the compilation of a transition to the EVM, for a call that
reverts: `Ξ` ends with a revert. -/
theorem transition_Xi_reverts (h : compileTransition contract name = .ok c)
    (hcode : I.code = codeBytes c.code) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc) (hsize : I.calldata.size < 2 ^ 256)
    (hdata : 4 + 32 * c.function.params ≤ I.calldata.size)
    {store : Store}
    (hexec : c.function.Exec I.weiValue.toNat ((callDataOf I).args c.function.params) store
      none)
    (hrel : c.layout.Rel (stateOf store) (storageOf σ I.codeOwner)) :
    ∃ gas, XiRuns I σ σ₀ A gas none :=
  have hc := compileTransition_eq_ok h
  function_Xi_reverts hc.2.2.2.2 hc.2.2.1 hc.2.2.2.1 hcode hperm hacc hsize hdata hexec hrel

end Frontend
