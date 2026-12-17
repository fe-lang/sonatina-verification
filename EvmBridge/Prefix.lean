import Backend.Evm.Steps
import EvmBridge.Exact
import EvmBridge.Slots

/-!
# Productive prefixes and exact storage

Storage tariffs in the local machine are upper bounds. Every continuing
instruction pays at least one unit in Cancun, and the largest *inexact*
local tariff is 22100. Thus an arbitrarily costly local prefix suffices to
exhaust any fixed frame budget, even with warm reads or writes. For a
prefix without accesses the cost is exact.
-/

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

variable {cd : CallData} {code : List Opcode} {P : Access → Prop}
  {m n : Machine} {s next : State} {g fuel : Nat} {out : Outcome} {st : Sonatina.Storage}
  {σ : AccountMap} {init : LogSeries}

private theorem same_step (step : m.step cd code = some (.next n))
    (denied : ∀ k, m.access code ≠ some (.sstore k))
    (same : next.accountMap = s.accountMap)
    (h : ExactStorage s.executionEnv.codeOwner σ m.world.storage s.accountMap) :
    ExactStorage s.executionEnv.codeOwner σ n.world.storage next.accountMap := by
  have run := Machine.ReachesIn.step (allowed := fun a => m.access code = some a)
    step (fun _ h => h) (.refl n)
  rw [same, show n.world.storage = m.world.storage from funext fun k => run.rawFrame.1 k (denied k)]
  exact h

private theorem sstore_exact (a : AtStep cd code m s .sstore (.next n))
    (ok : Xstep (D_J s.executionEnv.code 0) s = .ok (next, none))
    (h : ExactStorage s.executionEnv.codeOwner σ m.world.storage s.accountMap) :
    ExactStorage s.executionEnv.codeOwner σ n.world.storage next.accountMap := by
  have exec := a.exec
  rw [Machine.exec] at exec
  split at exec <;> try contradiction
  rename_i k v rest stack
  cases exec
  obtain ⟨acc, present, _⟩ := h.toStorageRel
  have hop := step_sstore s a.decoded
  rw [a.rel.stack, stack, List.map_cons, List.map_cons] at hop
  dsimp only at hop
  split at hop <;> try (rw [hop] at ok; contradiction)
  split at hop <;> try (rw [hop] at ok; contradiction)
  split at hop <;> try (rw [hop] at ok; contradiction)
  split at hop <;> try (rw [hop] at ok; contradiction)
  rw [present] at hop
  rw [hop] at ok
  cases ok
  exact h.write present k v

private theorem sload_same (a : AtStep cd code m s .sload (.next n))
    (ok : Xstep (D_J s.executionEnv.code 0) s = .ok (next, none)) :
    next.accountMap = s.accountMap := by
  have hop := step_sload s a.decoded
  cases stack : s.machineState.stack <;> rw [stack] at hop
  · rw [hop] at ok; contradiction
  dsimp only at hop
  split at hop <;> try (rw [hop] at ok; contradiction)
  split at hop <;> try (rw [hop] at ok; contradiction)
  rw [hop] at ok
  cases ok
  rfl

/-- Compare local and oracle debit at the same step, retaining the exact
finite map update as well as the zero-defaulted lookup relation. -/
private theorem paid_step (len : (encode code).length < wordMod)
    (rel : FullStateRel cd code P σ init m s)
    (step : m.step cd code = some (.next n)) (ok : ∀ k, m.access code = some k → P k)
    (he : Xstep (D_J s.executionEnv.code 0) s = .ok (next, none)) {δ : Nat}
    (pos : 0 < δ)
    (paid : next.machineState.gasAvailable.toNat + δ = s.machineState.gasAvailable.toNat) :
    m.gasBound code ≤ 22100 * δ ∧
    (ExactStorage s.executionEnv.codeOwner σ m.world.storage s.accountMap →
      ExactStorage s.executionEnv.codeOwner σ n.world.storage next.accountMap) := by
  obtain ⟨base, env, perm, sr, _, lr⟩ := rel
  by_cases no : m.access code = none
  · rcases passive_sim len base env step (fun _ eq => by rw [no] at eq; cases eq) with
      ⟨_, oog⟩ | ⟨last,h,hx,charge,_,same,_⟩
    · rw [oog] at he; cases he
    rw [hx] at he
    cases he
    exact ⟨by omega, same_step step (fun _ eq => by rw [no] at eq; cases eq) same⟩
  obtain ⟨o, a⟩ := atStep len base step
  delta Machine.gasBound; rw [a.atPC]
  cases o with
  | sstore => exact ⟨by change 22100 ≤ _; omega, sstore_exact a he⟩
  | sload =>
    refine ⟨by change 2100 ≤ _; omega, same_step step ?_ (sload_same a he)⟩
    intro k
    delta Machine.access; rw [a.atPC]
    cases m.stack <;> intro eq <;> cases eq
  | log t =>
    obtain ⟨same,charge⟩ := (log_sim_debit a (perm.2 (ok .log (by delta Machine.access; rw [a.atPC]; rfl)))
      sr lr).2 _ he
    refine ⟨?_, same_step step ?_ same⟩
    · change (Opcode.log t).gasBound m.world.activeWords m.stack ≤ _
      omega
    intro k
    delta Machine.access; rw [a.atPC]
    intro eq
    cases eq
  | _ => exact False.elim (no (by delta Machine.access; rw [a.atPC]; rfl))

/-- A confined prefix either exhausts the oracle budget or advances to a
related state with enough iterator fuel for an arbitrary continuation. -/
theorem reachesIn_sim_full (len : (encode code).length < wordMod)
    (rel : FullStateRel cd code P σ init m s) (path : Machine.ReachesIn cd code P m g n)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    (s.machineState.gasAvailable.toNat < g ∧ runX code fuel s = .error .OutOfGass) ∨
    ∃ f last, FullStateRel cd code P σ init n last ∧ last.executionEnv = s.executionEnv ∧
      last.machineState.gasAvailable.toNat < f ∧
      s.machineState.gasAvailable.toNat ≤ last.machineState.gasAvailable.toNat + g ∧
      22100 * last.machineState.gasAvailable.toNat + g ≤ 22100 * s.machineState.gasAvailable.toNat ∧
      (ExactStorage s.executionEnv.codeOwner σ m.world.storage s.accountMap →
        ExactStorage s.executionEnv.codeOwner σ n.world.storage last.accountMap) ∧
      runX code fuel s = runX code f last := by
  induction path generalizing s fuel with
  | refl =>
    exact .inr ⟨_, _, rel, rfl, enough, Nat.le_refl _, Nat.le_refl _, id, rfl⟩
  | @step m mid n g step ok _ ih =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases step_sim_full len rel step ok with ⟨low, oog⟩ | ⟨next, h, δ, he, cap, paid, env, others, tail⟩
    · rw [rel.1.code_eq] at oog
      exact .inl ⟨Nat.lt_add_right _ low, Xstep_X_X_except f _ _ _ oog⟩
    obtain ⟨rfl, pos, nr, store, logs⟩ := tail
    obtain ⟨debit, update⟩ := paid_step len rel step ok he pos paid
    rw [rel.1.code_eq] at he
    have nextX : runX code (f+1) s = runX code f next :=
      Xstep_X_X_continue f _ _ _ _ he rfl
    have invariant : FullStateRel cd code P σ init mid next := by
      refine ⟨nr, ?_⟩
      rw [env]
      exact ⟨rel.2.1, rel.2.2.1, store, rel.2.2.2.2.1.trans others, logs⟩
    rcases ih invariant (fuel := f) (by omega) with
      ⟨low, oog⟩ | ⟨f', last, lr, same, lf, upper, lower, exactMap, hx⟩
    · exact .inl ⟨by omega, nextX.trans oog⟩
    rw [env] at exactMap
    exact .inr ⟨f', last, lr, same.trans env, lf, by omega, by omega, exactMap ∘ update,
      nextX.trans hx⟩

/-- Even a path of warm storage operations consumes gas unboundedly.
The factor only bounds the gap between conservative and actual debits. -/
theorem reachesIn_to_Ξ_oog (σ σ₀ : AccountMap) (gasAvail : UInt256)
    (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I) (store : StorageRel I.codeOwner st σ) (perm : PermRel P I)
    (path : Machine.ReachesIn cd code P ⟨0, [], World.entry st⟩ g n)
    (low : 22100 * gasAvail.toNat < g) : Ξ σ σ₀ gasAvail A I = .error .OutOfGass := by
  have rel : FullStateRel cd code P σ A.logSeries ⟨0, [], World.entry st⟩ (fresh σ σ₀ gasAvail A I) :=
    ⟨entry_rel σ σ₀ gasAvail A I bytes, env, perm, store, fun _ _ => rfl,
      show LogsRel I.codeOwner A.logSeries [] A from by simp [LogsRel]⟩
  rcases reachesIn_sim_full len rel path (fuel := gasAvail.toNat + 1)
    (Nat.lt_succ_self gasAvail.toNat) with ⟨_, oog⟩ | ⟨_, _, _, _, _, _, debit, _⟩
  · unfold runX at oog
    rw [← bytes] at oog
    unfold fresh at oog
    rw [Ξ.eq_1, oog]
    rfl
  · exact False.elim (Nat.not_le_of_lt low (le_trans (Nat.le_add_left _ _) debit))

private theorem account_prefix (len : (encode code).length < wordMod)
    (rel : StateRel code m s) (env : EnvRel cd s.executionEnv)
    (policy : ∀ a, P a → a = .log ∧ s.executionEnv.perm = true)
    (path : Machine.ReachesIn cd code P m g n)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    runX code fuel s = .error .OutOfGass ∨
    ∃ f last, StateRel code n last ∧ last.executionEnv = s.executionEnv ∧
      last.machineState.gasAvailable.toNat < f ∧
      last.machineState.gasAvailable.toNat + g = s.machineState.gasAvailable.toNat ∧
      runX code fuel s = runX code f last := by
  induction path generalizing s fuel with
  | refl => exact .inr ⟨_, _, rel, rfl, enough, rfl, rfl⟩
  | @step m mid n g step ok _ ih =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases account_sim len rel env step (fun a h => policy a (ok a h)) with
      ⟨_, oog⟩ | ⟨next,h,he,paid,same,_,tail⟩
    · rw [rel.code_eq] at oog
      exact .inl (Xstep_X_X_except f _ _ _ oog)
    · obtain ⟨rfl, pos, nr⟩ := tail
      rw [rel.code_eq] at he
      have nextX : runX code (f+1) s = runX code f next :=
        Xstep_X_X_continue f _ _ _ _ he rfl
      rcases ih nr (same.symm ▸ env) (same.symm ▸ policy) (fuel := f) (by omega) with
        oog | ⟨f', last, lr, same', lf, debit, hx⟩
      · exact .inl (nextX.trans oog)
      exact .inr ⟨f', last, lr, same'.trans same, lf, by omega, nextX.trans hx⟩

private theorem account_oog (σ σ₀ : AccountMap) (gasAvail : UInt256)
    (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I)
    (policy : ∀ a, P a → a = .log ∧ I.perm = true)
    (path : Machine.ReachesIn cd code P ⟨0, [], World.entry st⟩ g n)
    (low : gasAvail.toNat < g) : Ξ σ σ₀ gasAvail A I = .error .OutOfGass := by
  have rel := entry_rel (st := st) σ σ₀ gasAvail A I bytes
  rcases account_prefix len rel env policy path (fuel := gasAvail.toNat+1) (Nat.lt_succ_self _)
    with oog | ⟨_, _, _, _, _, paid, _⟩
  · unfold runX at oog
    rw [← bytes] at oog
    unfold fresh at oog
    rw [Ξ.eq_1, oog]
    rfl
  · exact False.elim (Nat.not_le_of_lt low (le_trans (Nat.le_add_left _ _) (Nat.le_of_eq paid)))

/-- Without state accesses every prefix debit is exact, irrespective of
frame permission or the presence of an executing account. -/
theorem reachesIn_to_Ξ_oog_readOnly (σ σ₀ : AccountMap) (gasAvail : UInt256)
    (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I)
    (path : Machine.ReachesIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g n)
    (low : gasAvail.toNat < g) : Ξ σ σ₀ gasAvail A I = .error .OutOfGass :=
  account_oog σ σ₀ gasAvail A I len bytes env (fun _ h => h.elim) path low

/-- Logging without storage also has exact costs in mutable frames. -/
theorem reachesIn_to_Ξ_oog_logs (σ σ₀ : AccountMap) (gasAvail : UInt256)
    (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I) (perm : I.perm = true)
    (path : Machine.ReachesIn cd code (fun a => a = .log) ⟨0, [], World.entry st⟩ g n)
    (low : gasAvail.toNat < g) : Ξ σ σ₀ gasAvail A I = .error .OutOfGass :=
  account_oog σ σ₀ gasAvail A I len bytes env (fun _ h => ⟨h, perm⟩) path low

private theorem static_store (len : (encode code).length < wordMod)
    (rel : StateRel code n s) (static : s.executionEnv.perm = false)
    (step : n.step cd code = some (.next m)) {k : Nat} (hit : n.access code = some (.sstore k)) :
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass ∨
    Xstep (D_J s.executionEnv.code 0) s = .error .StaticModeViolation := by
  obtain ⟨o, a⟩ := atStep len rel step
  delta Machine.access at hit; rw [a.atPC] at hit
  have isStore : o = .sstore := by
    cases o with
    | sstore => rfl
    | sload => cases h : n.stack <;> rw [h] at hit <;> cases hit
    | _ => cases hit
  subst o
  have exec := a.exec
  rw [Machine.exec] at exec
  split at exec <;> try contradiction
  rename_i key v rest hs
  have bound : ¬ s.machineState.stack.length - 2 + 0 > 1024 := by
    rw [rel.stack, List.length_map]
    have := rel.ranged.stack_len
    omega
  have hop := step_sstore s a.decoded
  rw [rel.stack, hs, List.map_cons, List.map_cons] at hop bound
  dsimp only at hop
  rw [if_neg bound, if_pos (by simp [static] : ¬ s.executionEnv.perm)] at hop
  split at hop
  · exact .inl hop
  · exact .inr hop

private theorem static_forbidden (len : (encode code).length < wordMod)
    (rel : StateRel code n s) (static : s.executionEnv.perm = false)
    (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log) :
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass ∨
    Xstep (D_J s.executionEnv.code 0) s = .error .StaticModeViolation := by
  rcases hit with ⟨_, store⟩ | log
  · exact static_store len rel static step store
  obtain ⟨_, a⟩ := atLog len rel step log
  rcases log_step a with ⟨_,oog⟩ | trap
  · exact .inl oog
  rw [if_neg (by simp [static])] at trap
  exact .inr trap

private theorem static_finish (σ σ₀ : AccountMap) (gasAvail : UInt256)
    (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (static : I.perm = false) (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log)
    (run : runX code (gasAvail.toNat + 1) (fresh σ σ₀ gasAvail A I) = .error .OutOfGass ∨
      ∃ f last, StateRel code n last ∧ last.executionEnv = I ∧
        last.machineState.gasAvailable.toNat < f ∧
        runX code (gasAvail.toNat + 1) (fresh σ σ₀ gasAvail A I) = runX code f last) :
    Ξ σ σ₀ gasAvail A I = .error .OutOfGass ∨
    Ξ σ σ₀ gasAvail A I = .error .StaticModeViolation := by
  rw [Ξ.eq_1]
  rcases run with oog | ⟨f, last, lr, same, lf, nextX⟩
  · unfold runX at oog
    rw [← bytes] at oog
    unfold fresh at oog
    rw [oog]
    exact .inl rfl
  · obtain _ | f := f
    · exact False.elim (Nat.not_lt_zero _ lf)
    have block := static_forbidden len lr (by rw [same]; exact static) step hit
    rw [lr.code_eq] at block
    unfold runX at nextX
    rw [← bytes] at nextX
    unfold fresh at nextX
    rw [nextX, bytes]
    rcases block with oog | invalid
    · rw [Xstep_X_X_except f _ _ _ oog]
      exact .inl rfl
    · rw [Xstep_X_X_except f _ _ _ invalid]
      exact .inr rfl

/-- A well-formed store or log after any permitted prefix of a static frame
(including arbitrarily many reads) either runs out of gas or violates
static mode. The EIP-2200 stipend check follows the permission check. -/
theorem reachesIn_to_Ξ_static (σ σ₀ : AccountMap) (gasAvail : UInt256)
    (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I) (store : StorageRel I.codeOwner st σ) (perm : PermRel P I)
    (static : I.perm = false)
    (path : Machine.ReachesIn cd code P ⟨0, [], World.entry st⟩ g n)
    (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log) :
    Ξ σ σ₀ gasAvail A I = .error .OutOfGass ∨
    Ξ σ σ₀ gasAvail A I = .error .StaticModeViolation := by
  have rel : FullStateRel cd code P σ A.logSeries ⟨0, [], World.entry st⟩ (fresh σ σ₀ gasAvail A I) :=
    ⟨entry_rel σ σ₀ gasAvail A I bytes, env, perm, store, fun _ _ => rfl,
      show LogsRel I.codeOwner A.logSeries [] A from by simp [LogsRel]⟩
  have run := reachesIn_sim_full len rel path (fuel := gasAvail.toNat + 1)
    (Nat.lt_succ_self gasAvail.toNat)
  apply static_finish σ σ₀ gasAvail A I len bytes static step hit
  rcases run with ⟨_, oog⟩ | ⟨f, last, lr, same, lf, _, _, _, nextX⟩
  · exact .inl oog
  exact .inr ⟨_, _, lr.1, same, lf, nextX⟩

/-- With no preceding accesses a static violation does not depend on the
existence of the executing account. -/
theorem reachesIn_to_Ξ_static_readOnly (σ σ₀ : AccountMap) (gasAvail : UInt256)
    (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I)
    (static : I.perm = false)
    (path : Machine.ReachesIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g n)
    (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log) :
    Ξ σ σ₀ gasAvail A I = .error .OutOfGass ∨
    Ξ σ σ₀ gasAvail A I = .error .StaticModeViolation := by
  have rel := entry_rel (st := st) σ σ₀ gasAvail A I bytes
  apply static_finish σ σ₀ gasAvail A I len bytes static step hit
  rcases account_prefix len rel env (fun _ h => h.elim) path
      (fuel := gasAvail.toNat + 1) (Nat.lt_succ_self _) with
    oog | ⟨f, last, lr, same, lf, _, nextX⟩
  · exact .inl oog
  exact .inr ⟨_, _, lr, same, lf, nextX⟩

end EvmBridge
