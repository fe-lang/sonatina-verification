import EvmBridge.Prefix

/-! Exact account-map refinement for arbitrary storage reads and writes. -/

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

variable {cd : CallData} {code : List Opcode} {P : Access → Prop}
  {m : Machine} {g : Nat} {out : Outcome} {st : Sonatina.Storage}

private theorem haltPrefix (path : Machine.EndsIn cd code P m g out) :
    ∃ n cost, Machine.ReachesIn cd code P m cost n ∧
      n.step cd code = some (.halt out) ∧ g = cost + n.gasBound code := by
  induction path with
  | halt step _ => exact ⟨_, 0, .refl _, step, (Nat.zero_add _).symm⟩
  | step step ok _ ih =>
    obtain ⟨n, _, prefixRun, halt, rfl⟩ := ih
    exact ⟨n, _, .step step ok prefixRun, halt, (Nat.add_assoc ..).symm⟩

private theorem haltShape {s : State} (len : (encode code).length < wordMod)
    (rel : StateRel code m s) (step : m.step cd code = some (.halt out)) :
    (∀ k, m.access code = some k → False) ∧
    (∀ data final logs, out = .returned data final logs →
      final = m.world.storage ∧ logs = m.world.logs) := by
  obtain ⟨o, a⟩ := atStep len rel step
  rw [Machine.access, a.atPC]
  have exec := a.exec
  cases out with
  | reverted =>
    obtain rfl := Machine.exec_reverted exec
    exact ⟨fun _ h => (nomatch h), fun _ _ _ h => by cases h⟩
  | returned =>
    rcases Machine.exec_returned exec with rfl | rfl
    · cases exec
      exact ⟨fun _ h => (nomatch h), fun _ _ _ h => by cases h; exact ⟨rfl,rfl⟩⟩
    · rw [Machine.exec] at exec
      split at exec <;> cases exec
      exact ⟨fun _ h => (nomatch h), fun _ _ _ h => by cases h; exact ⟨rfl,rfl⟩⟩

def ExactMatches (owner : AccountAddress) (σ : AccountMap) (init : LogSeries)
    (available : UInt256) (g : Nat) (out : Outcome) (result : FrameResult) : Prop :=
  match out with
  | .returned data st logs =>
    ∃ σ' gas' A', result = .ok (.success (σ', gas', A') ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat ∧
      ExactStorage owner σ st σ' ∧ LogsRel owner init logs A'
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat

/-- Use `ExactStorage.entry` at frame entry. `ExactStorage.unique` identifies
the returned account map with any map implementing the same slot updates,
including deletion of zero and preservation of untouched explicit zeros. -/
theorem endsIn_to_Ξ_exact (σ σ₀ : AccountMap) (gasAvail : UInt256)
    (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I) (store : ExactStorage I.codeOwner σ st σ) (perm : PermRel P I)
    (path : Machine.EndsIn cd code P ⟨0, [], World.entry st⟩ g out) :
    (gasAvail.toNat < g ∧ Ξ σ σ₀ gasAvail A I = .error .OutOfGass) ∨
    ExactMatches I.codeOwner σ A.logSeries gasAvail g out (Ξ σ σ₀ gasAvail A I) := by
  have rel : FullStateRel cd code P σ A.logSeries ⟨0, [], World.entry st⟩ (fresh σ σ₀ gasAvail A I) :=
    ⟨entry_rel σ σ₀ gasAvail A I bytes, env, perm, store.toStorageRel, fun _ _ => rfl,
      show LogsRel I.codeOwner A.logSeries [] A from by simp [LogsRel]⟩
  obtain ⟨n, cost, prefixRun, halt, rfl⟩ := haltPrefix path
  have run := reachesIn_sim_full len rel prefixRun (fuel := gasAvail.toNat + 1)
    (Nat.lt_succ_self gasAvail.toNat)
  rw [Ξ.eq_1]
  rcases run with ⟨low, oog⟩ | ⟨f, current, lr, same, lf, upper, lower, update, nextX⟩
  · unfold runX at oog
    rw [← bytes] at oog
    unfold fresh at oog
    rw [oog]
    exact .inl ⟨Nat.lt_add_right _ low, rfl⟩
  · obtain _ | f := f
    · exact False.elim (Nat.not_lt_zero _ lf)
    have bound : gasAvail.toNat ≤ current.machineState.gasAvailable.toNat + cost := upper
    have left : 22100 * current.machineState.gasAvailable.toNat + cost ≤ 22100 * gasAvail.toNat := lower
    obtain ⟨deny, shape⟩ := haltShape len lr.1 halt
    unfold runX at nextX
    rw [← bytes] at nextX
    unfold fresh at nextX
    rw [nextX, bytes]
    rcases passive_sim len lr.1 lr.2.1 halt deny with
      ⟨low, oog⟩ | ⟨last, h, he, charge, _, map, logs, final⟩
    · rw [lr.1.code_eq] at oog
      rw [Xstep_X_X_except f _ _ _ oog]
      exact .inl ⟨by omega, rfl⟩
    obtain rfl := final
    rw [lr.1.code_eq] at he
    have debit : gasAvail.toNat ≤ last.machineState.gasAvailable.toUInt256.toNat +
        (cost + n.gasBound code) ∧ last.machineState.gasAvailable.toUInt256.toNat ≤ gasAvail.toNat := by
      change gasAvail.toNat ≤ last.machineState.gasAvailable.toNat + _ ∧
        last.machineState.gasAvailable.toNat ≤ gasAvail.toNat
      omega
    right
    cases out with
    | returned data final entries =>
      obtain ⟨rfl, rfl⟩ := shape data final entries rfl
      rw [Xstep_X_X_halt_success f _ _ _ _ he]
      refine ⟨last.accountMap, last.machineState.gasAvailable.toUInt256,
        last.substate, rfl, debit.1, debit.2, ?_, ?_⟩
      · rw [map]
        exact update store
      · have h := lr.2.2.2.2.2
        rw [same] at h
        exact logs.trans h
    | reverted =>
      rw [Xstep_X_X_halt_revert f _ _ _ _ he]
      exact ⟨last.machineState.gasAvailable.toUInt256, rfl, debit⟩

end EvmBridge
