import EvmBridge.Bridge
import EvmBridge.FullStep
import EvmBridge.FullRun

/-! Every confined terminating execution of the emitted opcode language
refines a fresh Cancun frame. Storage charges are upper bounds, including
the effect of access warming and the SSTORE stipend check. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

def FullMatches (owner : AccountAddress) (σ : AccountMap) (init : LogSeries)
    (available : UInt256) (g : Nat) (out : Outcome) (result : FrameResult) : Prop :=
  match out with
  | .returned data st logs =>
    ∃ σ' gas' A', result = .ok (.success (σ', gas', A') ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat ∧
      StorageRel owner st σ' ∧ Others owner σ σ' ∧ LogsRel owner init logs A'
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat

variable {cd : CallData} {code : List Opcode} {allowed : Access → Prop}
  {st : Sonatina.Storage} {g : Nat} {out : Outcome}

/-- The executing owner must exist. A static frame requires an access policy
excluding stores and logs. Unreached instructions are unrestricted. -/
theorem endsIn_to_Ξ_full (σ σ₀ : AccountMap) (gasAvail : UInt256) (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I) (store : StorageRel I.codeOwner st σ) (perm : PermRel allowed I)
    (path : Machine.EndsIn cd code allowed ⟨0, [], World.entry st⟩ g out) :
    (gasAvail.toNat < g ∧ Ξ σ σ₀ gasAvail A I = .error .OutOfGass) ∨
    FullMatches I.codeOwner σ A.logSeries gasAvail g out (Ξ σ σ₀ gasAvail A I) := by
  have rel : FullStateRel cd code allowed σ A.logSeries ⟨0, [], World.entry st⟩ (fresh σ σ₀ gasAvail A I) :=
    ⟨entry_rel σ σ₀ gasAvail A I bytes, env, perm, store, fun _ _ => rfl,
      show LogsRel I.codeOwner A.logSeries [] A from by simp [LogsRel]⟩
  have run := endsIn_sim_full (fun {_ _ _} => step_sim_full len) rel path
    (fuel := gasAvail.toNat + 1) (Nat.lt_succ_self gasAvail.toNat)
  unfold runX at run
  rw [← bytes] at run
  unfold fresh at run
  rw [Ξ.eq_1]
  rcases run with ⟨low, oog⟩ | ⟨last, bound, le, final, done⟩
  · rw [oog]
    exact .inl ⟨low, rfl⟩
  · rw [done]
    right
    cases out with
    | returned => exact ⟨last.accountMap, last.machineState.gasAvailable.toUInt256,
        last.substate, rfl, bound, le, final⟩
    | reverted => exact ⟨last.machineState.gasAvailable.toUInt256, rfl, bound, le⟩

theorem endsIn_to_Ξ_full_of_gas (σ σ₀ : AccountMap) (gasAvail : UInt256) (A : Substate)
    (I : ExecutionEnv) (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I) (store : StorageRel I.codeOwner st σ) (perm : PermRel allowed I)
    (path : Machine.EndsIn cd code allowed ⟨0, [], World.entry st⟩ g out)
    (enough : g ≤ gasAvail.toNat) :
    FullMatches I.codeOwner σ A.logSeries gasAvail g out (Ξ σ σ₀ gasAvail A I) :=
  (endsIn_to_Ξ_full σ σ₀ gasAvail A I len bytes env store perm path).resolve_left
    (fun h => Nat.not_lt_of_ge enough h.1)

end EvmBridge
