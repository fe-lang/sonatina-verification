import Stele.Refine
import EvmBridge.Exact
import SteleBridge.Bodies
import SteleBridge.ABI

/-! # A budgeted refinement of one fresh Cancun frame

The successful branch carries a source derivation and the pinned observation
relation. The other branch records a strict shortfall against a *proved*
bound, so the unconditional refinement cannot hide divergence. -/

set_option autoImplicit false

namespace SteleBridge
open Sonatina EvmBridge Stele

/-- Scalar storage execution needs an account, with no constraint on its contents. -/
def ownerPresent : StorageWF := fun σ I => ∃ acc, σ.get? I.codeOwner = some acc

/-- The five shared inputs of Stele execution and Cancun Ξ, in oracle order. -/
noncomputable abbrev Tx := Ethereum.AccountMap × Ethereum.AccountMap ×
  Ethereum.UInt256 × Ethereum.Substate × Ethereum.ExecutionEnv

namespace Tx

noncomputable abbrev σ (x : Tx) := x.1
noncomputable abbrev σ₀ (x : Tx) := x.2.1
noncomputable abbrev gas (x : Tx) := x.2.2.1
noncomputable abbrev A (x : Tx) := x.2.2.2.1
noncomputable abbrev I (x : Tx) := x.2.2.2.2

noncomputable def state (x : Tx) : EVM.State :=
  { (default : EVM.State) with
    accountMap := x.σ, σ₀ := x.σ₀,
    executionEnv := x.I, substate := x.A, machineState.gasAvailable := .ofUInt256 x.gas }

noncomputable abbrev result (x : Tx) := Ethereum.EVM.Ξ x.σ x.σ₀ x.gas x.A x.I

def Matched (x : Tx) (cfg : Config) (c : ContractDecl) : Prop :=
  ∃ r abi, steleExec cfg c ∅ x.σ x.σ₀ x.gas x.A x.I r abi ∧
    execResultsEquiv x.result r abi

def Bounded (x : Tx) (cfg : Config) (c : ContractDecl) (bound : Nat) : Prop :=
  (x.gas.toNat < bound ∧ x.result = .error .OutOfGass) ∨ x.Matched cfg c

variable {x : Tx} {cfg : Config} {c : ContractDecl} {bound : Nat}

theorem Bounded.refinement (h : x.Bounded cfg c bound) :
    runtimeRefinementFor cfg c x.σ x.σ₀ x.gas x.A x.I := by
  rcases h with ⟨_,low⟩ | ⟨_,_,run,eq⟩
  · exact .outOfGas low
  · exact .execution rfl run eq

theorem Bounded.enough (h : x.Bounded cfg c bound) (gas : bound ≤ x.gas.toNat) :
    x.Matched cfg c ∧ x.result ≠ .error .OutOfGass := by
  have ok := h.resolve_left (fun low => (Nat.not_lt_of_ge gas) low.1)
  refine ⟨ok, fun bad => ?_⟩
  obtain ⟨_,_,_,same⟩ := ok
  rw [bad] at same
  cases same <;> first | contradiction | (rename_i h _; cases h)

theorem size (x : Tx) (h : x.I.calldata.size < Ethereum.UInt256.size) :
    (frameData x.I).size < wordMod := by
  change x.I.calldata.data.toList.length < wordMod
  rw [Array.length_toList]
  exact h

theorem value (x : Tx) :
    wrap256 (frameData x.I).callvalue = x.I.weiValue.toNat :=
  (frameData_rel x.I).2.1

/-- No fallback and no receive handler: a successful dispatch came from
the selector table, including for a payable transaction. -/
theorem selected {t : TransitionDecl} (fb : c.fallback = none) (rc : c.receive = none)
    (h : dispatchMsg c x.I.calldata = some t) : selectorDispatchMsg c x.I.calldata = some t := by
  unfold dispatchMsg at h
  cases eq : selectorDispatchMsg c x.I.calldata with
  | some a => rw [eq] at h; exact h
  | none =>
    simp [eq, receiveDispatchMsg, rc, fb] at h

theorem passive {code : List Opcode} {st : Sonatina.Storage} {g : Nat} {out : Outcome}
    (len : (encode code).length < wordMod) (bytes : x.I.code = EvmBridge.codeBytes code)
    (path : Machine.EndsIn (frameData x.I) code (fun _ => False) ⟨0, [], World.entry st⟩ g out)
    (cost : g ≤ bound)
    (ok : ReadOnlyMatches x.σ x.gas g out x.result → x.Matched cfg c) :
    x.Bounded cfg c bound := by
  rcases endsIn_to_Ξ_readOnly x.σ x.σ₀ x.gas x.A x.I len bytes (frameData_rel x.I) path with
    ⟨low,err⟩ | done
  · exact .inl ⟨low.trans_le cost,err⟩
  · exact .inr (ok done)

end Tx
end SteleBridge
