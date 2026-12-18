import Ethereum.Theory.AccountLocality
import EvmBridge.Step

/-!
# Fresh Cancun frames

Only the code and supplied gas are observed on this instruction subset.
Return bytes, revert bytes and gas are compared exactly. There is no claim
here about account changes, a transaction wrapper or exceptional source runs.
-/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

noncomputable abbrev FrameResult := Except ExecutionException (ExecutionResult (AccountMap × UInt256 × Substate))

/-- Exact accounting avoids interpreting a subtraction truncated at zero. -/
def Matches (available : UInt256) (g : Nat) (out : Outcome) (result : FrameResult) : Prop :=
  match out with
  | .returned data _ _ _ _ =>
    ∃ σ' gas' A', result = .ok (.success (σ', gas', A') ⟨data.toArray⟩) ∧
      gas'.toNat + g = available.toNat
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧ gas'.toNat + g = available.toNat

noncomputable def fresh (σ σ₀ : AccountMap) (gas : UInt256) (A : Substate) (I : ExecutionEnv) : State :=
  { (default : State) with
    accountMap := σ
    σ₀ := σ₀
    executionEnv := I
    substate := A
    machineState.gasAvailable := .ofUInt256 gas }

variable {cd : CallData} {code : List Opcode} {allowed : Access → Prop}
  {st : Sonatina.Storage} {g : Nat} {out : Outcome}

theorem entry_rel (σ σ₀ : AccountMap) (gas : UInt256) (A : Substate) (I : ExecutionEnv)
    (bytes : I.code = codeBytes code) :
    StateRel code ⟨0, [], World.entry st⟩ (fresh σ σ₀ gas A I) := by
  refine ⟨Machine.Ranged.entry st, bytes, ?_, rfl, ?_, rfl⟩
  · change _ = UInt256.ofNat (offset code 0)
    rw [offset_zero]
    rfl
  · intro i
    change (#[] : Array UInt8)[i]?.getD 0 = 0
    simp

/-- Every confined terminating core execution refines one fresh Cancun frame.
The oracle can only fail for insufficient gas. -/
theorem endsIn_to_Ξ (σ σ₀ : AccountMap) (gasAvail : UInt256) (A : Substate) (I : ExecutionEnv)
    (core : Core code) (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (path : Machine.EndsIn cd code allowed ⟨0, [], World.entry st⟩ g out) :
    (gasAvail.toNat < g ∧ Ξ σ σ₀ gasAvail A I = .error .OutOfGass) ∨
    Matches gasAvail g out (Ξ σ σ₀ gasAvail A I) := by
  have rel := entry_rel (st := st) σ σ₀ gasAvail A I bytes
  have sim : Simulates cd code := fun {_ _ _} => step_sim core len
  have run := endsIn_sim sim rel path (fuel := gasAvail.toNat + 1) (Nat.lt_succ_self gasAvail.toNat)
  unfold runX at run
  rw [← bytes] at run
  unfold fresh at run
  rw [Ξ.eq_1]
  rcases run with ⟨low, oog⟩ | ⟨last, charge, done⟩
  · rw [oog]
    exact .inl ⟨low, rfl⟩
  · rw [done]
    right
    cases out with
    | returned => exact ⟨last.accountMap, last.machineState.gasAvailable.toUInt256,
        last.substate, rfl, charge⟩
    | reverted => exact ⟨last.machineState.gasAvailable.toUInt256, rfl, charge⟩

theorem endsIn_to_Ξ_of_gas (σ σ₀ : AccountMap) (gasAvail : UInt256) (A : Substate)
    (I : ExecutionEnv) (core : Core code) (len : (encode code).length < wordMod)
    (bytes : I.code = codeBytes code)
    (path : Machine.EndsIn cd code allowed ⟨0, [], World.entry st⟩ g out)
    (enough : g ≤ gasAvail.toNat) : Matches gasAvail g out (Ξ σ σ₀ gasAvail A I) :=
  (endsIn_to_Ξ σ σ₀ gasAvail A I core len bytes path).resolve_left
    (fun h => Nat.not_lt_of_ge enough h.1)

/-- In the core fragment the source gas annotation is exact on the given
trace, so even the first failing gas budget can be characterized. -/
theorem endsIn_outOfGas_iff (σ σ₀ : AccountMap) (gasAvail : UInt256) (A : Substate)
    (I : ExecutionEnv) (core : Core code) (len : (encode code).length < wordMod)
    (bytes : I.code = codeBytes code)
    (path : Machine.EndsIn cd code allowed ⟨0, [], World.entry st⟩ g out) :
    Ξ σ σ₀ gasAvail A I = .error .OutOfGass ↔ gasAvail.toNat < g := by
  rcases endsIn_to_Ξ σ σ₀ gasAvail A I core len bytes path with ⟨low, err⟩ | ok
  · exact iff_of_true err low
  · cases out with
    | returned =>
      obtain ⟨_, _, _, eq, gas⟩ := ok
      rw [eq]
      exact iff_of_false (by intro h; cases h) (by omega)
    | reverted =>
      obtain ⟨_, eq, gas⟩ := ok
      rw [eq]
      exact iff_of_false (by intro h; cases h) (by omega)

end EvmBridge
