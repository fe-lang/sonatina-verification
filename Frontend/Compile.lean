import Frontend.StorageLayout
import Sonatina.EvmFunctionSound

/-!
# The machine code of a transition of a Stele contract

`compileTransition contract name` is the machine code of a transition of a contract of the
fragment: the MiniStele function of the transition (`elabFunction`), the layout of the storage
of the contract (`elabLayout` from the slot `0`, `layoutOf`), and the opcodes of the function
(`compileFunction`). `transitionBytes` is the bytes of the opcodes.

There is no code, with the reason, when the translation rejects the transition or the storage
of the contract, when the storage does not end below `2 ^ 256`, when an operation of the
function is on storage that the layout does not have, and when the function has no code.

- `compileTransition_eq_ok`: the parts of a machine code. The layout is a checked layout
  (`Layout.ok`, from `elabLayout_ok`) that covers the function (`Layout.coversFunction`).
- `transition_returns`, `transition_reverts`, `transition_short`: the run theorems of the
  code of a function (`compileFunction_returns`, `compileFunction_reverts`,
  `compileFunction_short`) for the machine code of a transition, with no condition on the
  layout. A call that returns keeps the word of the storage at each key that the layout does
  not own (`Layout.Owns`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Frontend

open Sonatina Sonatina.MiniStele

/-- The reasons for which a transition of a contract has no machine code. -/
inductive CompileError where
  /-- The translation rejects the transition or the storage of the contract. -/
  | rejected (reason : Error)
  /-- The storage of the contract does not end below `2 ^ 256`. -/
  | storageSize
  /-- An operation of the function is on a slot or an array that the layout does not have. -/
  | uncovered
  /-- The function has no code: a stack out of the reach of the code, or `2 ^ 16` bytes or
  more. -/
  | noCode
  deriving BEq

/-- The machine code of a transition: the MiniStele function, the layout of the storage, and
the opcodes. -/
structure Compiled where
  function : SFun
  layout : Layout
  code : List Opcode

/-- The machine code of the function `f` of a contract with the storage variables at
`places`. -/
def compileWith (f : SFun) (places : List (String × Place)) : Except CompileError Compiled :=
  if 0 + placesSize places < wordMod then
    match (layoutOf places).coversFunction f with
    | false => .error .uncovered
    | true =>
        match compileFunction f with
        | none => .error .noCode
        | some code => .ok ⟨f, layoutOf places, code⟩
  else .error .storageSize

/-- The machine code of the transition of a contract with a name. The storage variables are
at the slots from `0`, in the order of their declarations. -/
def compileTransition (contract : Stele.ContractDecl) (name : String) :
    Except CompileError Compiled :=
  match elabFunction contract name with
  | .error reason => .error (.rejected reason)
  | .ok f =>
      match elabLayout 0 contract.storage with
      | .error reason => .error (.rejected reason)
      | .ok places => compileWith f places

/-- The bytes of the machine code of the transition of a contract with a name. -/
def transitionBytes (contract : Stele.ContractDecl) (name : String) :
    Except CompileError (List UInt8) :=
  match compileTransition contract name with
  | .error e => .error e
  | .ok c => .ok (encode c.code)

/-- The parts of the machine code of a function: the storage ends below `2 ^ 256`, the layout
covers the function, and the opcodes are the code of the function. -/
theorem compileWith_eq_ok {f : SFun} {places : List (String × Place)} {c : Compiled}
    (h : compileWith f places = .ok c) :
    0 + placesSize places < wordMod ∧ (layoutOf places).coversFunction f = true ∧
      compileFunction f = some c.code ∧ c.function = f ∧ c.layout = layoutOf places := by
  unfold compileWith at h
  split at h
  · next hend =>
    split at h
    · cases h
    · next hcov =>
      split at h
      · cases h
      · next code hc =>
        cases h
        exact ⟨hend, hcov, hc, rfl, rfl⟩
  · cases h

/-- The parts of the machine code of a transition: the function of the transition, the layout
of the storage of the contract, which is a checked layout that covers the function, and the
opcodes of the function. -/
theorem compileTransition_eq_ok {contract : Stele.ContractDecl} {name : String} {c : Compiled}
    (h : compileTransition contract name = .ok c) :
    elabFunction contract name = .ok c.function ∧
      (∃ places, elabLayout 0 contract.storage = .ok places ∧ c.layout = layoutOf places) ∧
      c.layout.ok = true ∧ c.layout.coversFunction c.function = true ∧
      compileFunction c.function = some c.code := by
  unfold compileTransition at h
  split at h
  · cases h
  · next f hf =>
    split at h
    · cases h
    · next places hp =>
      obtain ⟨hend, hcov, hc, hfun, hlay⟩ := compileWith_eq_ok h
      subst hfun
      rw [hlay]
      exact ⟨hf, ⟨places, hp, rfl⟩, elabLayout_ok hp hend, hcov, hc⟩

section Runs

variable {contract : Stele.ContractDecl} {name : String} {c : Compiled} {cd : CallData}

/-- A call of the machine code of a transition with data shorter than the selector and the
arguments reverts. -/
theorem transition_short (h : compileTransition contract name = .ok c)
    (hshort : wrap256 cd.size < 4 + 32 * c.function.params) (σ : Nat → Nat) :
    ∃ g, Machine.Ends cd c.code ⟨0, [], [], 0, σ⟩ g none :=
  compileFunction_short (compileTransition_eq_ok h).2.2.2.2 hshort σ

/-- A call of the function of a transition with returned words is a run of the machine code
of the transition that returns these words. The storage at the end is in the relation of the
layout to the storage of the result, and it has the word of the storage before the call at
each key that the layout does not own. -/
theorem transition_returns (h : compileTransition contract name = .ok c)
    (hlong : ¬ wrap256 cd.size < 4 + 32 * c.function.params)
    {store store' : Store} {out : List Nat} {σ : Nat → Nat}
    (hexec : c.function.Exec cd.callvalue (cd.args c.function.params) store
      (some (out, store')))
    (hrel : c.layout.Rel (stateOf store) σ) :
    ∃ σ' g, c.layout.Rel (stateOf store') σ' ∧ (∀ k, ¬ c.layout.Owns k → σ' k = σ k) ∧
      Machine.Ends cd c.code ⟨0, [], [], 0, σ⟩ g (some (out, σ')) :=
  have hc := compileTransition_eq_ok h
  compileFunction_returns hc.2.2.2.2 hc.2.2.1 hc.2.2.2.1 hlong hexec hrel

/-- A call of the function of a transition that reverts is a run of the machine code of the
transition that ends with a revert. -/
theorem transition_reverts (h : compileTransition contract name = .ok c)
    (hlong : ¬ wrap256 cd.size < 4 + 32 * c.function.params)
    {store : Store} {σ : Nat → Nat}
    (hexec : c.function.Exec cd.callvalue (cd.args c.function.params) store none)
    (hrel : c.layout.Rel (stateOf store) σ) :
    ∃ g, Machine.Ends cd c.code ⟨0, [], [], 0, σ⟩ g none :=
  have hc := compileTransition_eq_ok h
  compileFunction_reverts hc.2.2.2.2 hc.2.2.1 hc.2.2.2.1 hlong hexec hrel

end Runs

end Frontend

/-- info: 'Frontend.instBEqCompileError' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.instBEqCompileError

/-- info: 'Frontend.compileWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.compileWith

/-- info: 'Frontend.compileTransition' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.compileTransition

/-- info: 'Frontend.transitionBytes' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.transitionBytes
