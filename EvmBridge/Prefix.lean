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
  {σ : AccountMap} {init : LogSeries} {tr : Sonatina.Storage} {view : Observation}

/-- A confined prefix either exhausts the oracle budget or advances to a
related state with enough iterator fuel for an arbitrary continuation. -/
theorem reachesIn_sim_full (len : (encode code).length < wordMod)
    (rel : FullStateRel cd code P σ init m s view) (path : Machine.ReachesIn cd code P m g n)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    (s.machineState.gasAvailable.toNat < g ∧ runImage code cd.codeTail fuel s = .error .OutOfGass) ∨
    ∃ f last, FullStateRel cd code P σ init n last view ∧ last.executionEnv = s.executionEnv ∧
      last.machineState.gasAvailable.toNat < f ∧
      s.machineState.gasAvailable.toNat ≤ last.machineState.gasAvailable.toNat + g ∧
      22100 * last.machineState.gasAvailable.toNat + g ≤ 22100 * s.machineState.gasAvailable.toNat ∧
      runImage code cd.codeTail fuel s = runImage code cd.codeTail f last := by
  induction path generalizing s fuel with
  | refl =>
    exact .inr ⟨_, _, rel, rfl, enough, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | @step m mid n g step ok _ ih =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases step_sim_full ⟨view,cd,code,P,σ,init⟩ len rel step ok with ⟨low, oog⟩ | ⟨next, h, δ, he, cap, paid, env, tail⟩
    · rw [rel.1.code_eq] at oog
      exact .inl ⟨Nat.lt_add_right _ low, Xstep_X_X_except f _ _ _ oog⟩
    obtain ⟨rfl, pos, debit, nr, store, logs⟩ := tail
    dsimp only at cap debit
    rw [rel.1.code_eq] at he
    have nextX : runImage code cd.codeTail (f+1) s = runImage code cd.codeTail f next :=
      Xstep_X_X_continue f _ _ _ _ he rfl
    have invariant : FullStateRel cd code P σ init mid next view := by
      refine ⟨nr, ?_⟩
      rw [env]
      exact ⟨rel.2.1, rel.2.2.1, store, logs⟩
    rcases ih invariant (fuel := f) (by omega) with
      ⟨low, oog⟩ | ⟨f', last, lr, same, lf, upper, lower, hx⟩
    · exact .inl ⟨by omega, nextX.trans oog⟩
    exact .inr ⟨f', last, lr, same.trans env, lf, by omega, by omega,
      nextX.trans hx⟩

/-- Even a path of warm storage operations consumes gas unboundedly.
The factor only bounds the gap between conservative and actual debits. -/
theorem reachesIn_to_Ξ_oog (x : OracleEntry) (load : x.Loaded cd code cd.codeTail)
    (store : AccountRel view cd P x.σ x.I.codeOwner st tr x.σ) (perm : PermRel P x.I)
    (path : Machine.ReachesIn cd code P ⟨0, [], { World.entry st with transient := tr }⟩ g n)
    (low : 22100 * x.gas.toNat < g) : x.result = .error .OutOfGass := by
  have rel := frame_entry x load store perm
  rcases reachesIn_sim_full load.1 rel path (fuel := x.gas.toNat + 1)
    (Nat.lt_succ_self x.gas.toNat) with ⟨_, oog⟩ | ⟨_, _, _, _, _, _, debit, _⟩
  · unfold runImage at oog
    rw [← load.2.1] at oog
    unfold fresh at oog
    rw [OracleEntry.result, Ξ.eq_1, oog]
    rfl
  · exact False.elim (Nat.not_le_of_lt low (le_trans (Nat.le_add_left _ _) debit))


theorem reachesIn_to_Ξ_oog_image (x : OracleEntry) (load : x.Loaded cd code cd.codeTail)
    (store : ExactAccount x.I.codeOwner x.σ cd.present st tr x.σ)
    (balance : BalanceRel cd x.I.codeOwner x.σ) (perm : PermRel P x.I)
    (path : Machine.ReachesIn cd code P ⟨0, [], { World.entry st with transient := tr }⟩ g n)
    (low : 22100 * x.gas.toNat < g) : x.result = .error .OutOfGass :=
  reachesIn_to_Ξ_oog (view := .account) x load ⟨store,balance⟩ perm path low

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

private theorem account_oog (x : OracleEntry) (load : x.Loaded cd code)
    (policy : ∀ a, P a → a = .log ∧ x.I.perm = true)
    (path : Machine.ReachesIn cd code P ⟨0, [], World.entry st⟩ g n)
    (low : x.gas.toNat < g) : x.result = .error .OutOfGass := by
  obtain ⟨len,bytes,env⟩ := load
  change x.I.code = codeBytes code at bytes
  have rel := entry_rel (st := st) x.σ x.σ₀ x.gas x.A x.I bytes
  rcases account_prefix len rel env policy path (fuel := x.gas.toNat+1) (Nat.lt_succ_self _)
    with oog | ⟨_, _, _, _, _, paid, _⟩
  · unfold runX at oog
    rw [← bytes] at oog
    unfold fresh at oog
    rw [OracleEntry.result, Ξ.eq_1, oog]
    rfl
  · exact False.elim (Nat.not_le_of_lt low (le_trans (Nat.le_add_left _ _) (Nat.le_of_eq paid)))

/-- Without state accesses every prefix debit is exact, irrespective of
frame permission or the presence of an executing account. -/
theorem reachesIn_to_Ξ_oog_readOnly (x : OracleEntry) (load : x.Loaded cd code)
    (path : Machine.ReachesIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g n)
    (low : x.gas.toNat < g) : x.result = .error .OutOfGass :=
  account_oog x load (fun _ h => h.elim) path low

/-- Logging without storage also has exact costs in mutable frames. -/
theorem reachesIn_to_Ξ_oog_logs (x : OracleEntry) (load : x.Loaded cd code)
    (perm : x.I.perm = true)
    (path : Machine.ReachesIn cd code (fun a => a = .log) ⟨0, [], World.entry st⟩ g n)
    (low : x.gas.toNat < g) : x.result = .error .OutOfGass :=
  account_oog x load (fun _ h => ⟨h, perm⟩) path low

variable {suffix : Sonatina.Bytes}

private theorem static_store (len : (encode code).length < wordMod)
    (rel : StateRel code n s suffix) (static : s.executionEnv.perm = false)
    (step : n.step cd code = some (.next m)) {k : Nat} (hit : n.access code = some (.sstore k)) :
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass ∨
    Xstep (D_J s.executionEnv.code 0) s = .error .StaticModeViolation := by
  obtain ⟨o, a⟩ := atStep len rel step
  delta Machine.access at hit; rw [a.atPC] at hit
  have isStore : o = .sstore := by
    cases o with
    | sstore => rfl
    | sload | tload | tstore => cases h : n.stack <;> rw [h] at hit <;> cases hit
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

theorem static_tstore (len : (encode code).length < wordMod)
    (rel : StateRel code n s suffix) (static : s.executionEnv.perm = false)
    (step : n.step cd code = some (.next m)) {k : Nat} (hit : n.access code = some (.tstore k)) :
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass ∨
    Xstep (D_J s.executionEnv.code 0) s = .error .StaticModeViolation := by
  obtain ⟨o, a⟩ := atStep len rel step
  delta Machine.access at hit; rw [a.atPC] at hit
  have isStore : o = .tstore := by
    cases o with
    | tstore => rfl
    | sload | tload | sstore => cases h : n.stack <;> rw [h] at hit <;> cases hit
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
  have hop := step_tstore s a.decoded
  rw [rel.stack, hs, List.map_cons, List.map_cons] at hop bound
  dsimp only at hop
  rw [if_neg bound, if_pos (by simp [static] : ¬ s.executionEnv.perm)] at hop
  split at hop
  · exact .inl hop
  · exact .inr hop

private theorem static_forbidden (len : (encode code).length < wordMod)
    (rel : StateRel code n s suffix) (static : s.executionEnv.perm = false)
    (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log ∨
      ∃ k, n.access code = some (.tstore k)) :
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass ∨
    Xstep (D_J s.executionEnv.code 0) s = .error .StaticModeViolation := by
  rcases hit with ⟨_, store⟩ | log | ⟨_, transient⟩
  · exact static_store len rel static step store
  case inr.inr => exact static_tstore len rel static step transient
  obtain ⟨_, a⟩ := atLog len rel step log
  rcases log_step a with ⟨_,oog⟩ | trap
  · exact .inl oog
  rw [if_neg (by simp [static])] at trap
  exact .inr trap

private theorem static_finish (x : OracleEntry)
    (len : (encode code).length < wordMod) (bytes : x.I.code = image code suffix)
    (static : x.I.perm = false) (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log ∨
      ∃ k, n.access code = some (.tstore k))
    (run : runImage code suffix (x.gas.toNat + 1) (fresh x.σ x.σ₀ x.gas x.A x.I) = .error .OutOfGass ∨
      ∃ f last, StateRel code n last suffix ∧ last.executionEnv = x.I ∧
        last.machineState.gasAvailable.toNat < f ∧
        runImage code suffix (x.gas.toNat + 1) (fresh x.σ x.σ₀ x.gas x.A x.I) = runImage code suffix f last) :
    x.result = .error .OutOfGass ∨
    x.result = .error .StaticModeViolation := by
  rw [OracleEntry.result, Ξ.eq_1]
  rcases run with oog | ⟨f, last, lr, same, lf, nextX⟩
  · unfold runImage at oog
    rw [← bytes] at oog
    unfold fresh at oog
    rw [oog]
    exact .inl rfl
  · obtain _ | f := f
    · exact False.elim (Nat.not_lt_zero _ lf)
    have block := static_forbidden len lr (by rw [same]; exact static) step hit
    rw [lr.code_eq] at block
    unfold runImage at nextX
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
theorem reachesIn_to_Ξ_static (x : OracleEntry) (load : x.Loaded cd code cd.codeTail)
    (store : AccountRel view cd P x.σ x.I.codeOwner st tr x.σ) (perm : PermRel P x.I)
    (static : x.I.perm = false)
    (path : Machine.ReachesIn cd code P ⟨0, [], { World.entry st with transient := tr }⟩ g n)
    (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log ∨
      ∃ k, n.access code = some (.tstore k)) :
    x.result = .error .OutOfGass ∨
    x.result = .error .StaticModeViolation := by
  have rel := frame_entry x load store perm
  have run := reachesIn_sim_full load.1 rel path (fuel := x.gas.toNat + 1)
    (Nat.lt_succ_self x.gas.toNat)
  apply static_finish x load.1 load.2.1 static step hit
  rcases run with ⟨_, oog⟩ | ⟨f, last, lr, same, lf, _, _, nextX⟩
  · exact .inl oog
  exact .inr ⟨_, _, lr.1, same, lf, nextX⟩

theorem reachesIn_to_Ξ_static_image (x : OracleEntry) (load : x.Loaded cd code cd.codeTail)
    (store : ExactAccount x.I.codeOwner x.σ cd.present st tr x.σ)
    (balance : BalanceRel cd x.I.codeOwner x.σ) (perm : PermRel P x.I)
    (static : x.I.perm = false)
    (path : Machine.ReachesIn cd code P ⟨0, [], { World.entry st with transient := tr }⟩ g n)
    (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log ∨
      ∃ k, n.access code = some (.tstore k)) :
    x.result = .error .OutOfGass ∨
    x.result = .error .StaticModeViolation :=
  reachesIn_to_Ξ_static (view := .account) x load
    ⟨store,balance⟩ perm static path step hit

/-- With no preceding accesses a static violation does not depend on the
existence of the executing account. -/
theorem reachesIn_to_Ξ_static_readOnly (x : OracleEntry) (load : x.Loaded cd code)
    (static : x.I.perm = false)
    (path : Machine.ReachesIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g n)
    (step : n.step cd code = some (.next m))
    (hit : (∃ k, n.access code = some (.sstore k)) ∨ n.access code = some .log ∨
      ∃ k, n.access code = some (.tstore k)) :
    x.result = .error .OutOfGass ∨
    x.result = .error .StaticModeViolation := by
  obtain ⟨len,bytes,env⟩ := load
  change x.I.code = codeBytes code at bytes
  have rel := entry_rel (st := st) x.σ x.σ₀ x.gas x.A x.I bytes
  apply static_finish (suffix := []) x len bytes static step hit
  rcases account_prefix len rel env (fun _ h => h.elim) path
      (fuel := x.gas.toNat + 1) (Nat.lt_succ_self _) with
    oog | ⟨f, last, lr, same, lf, _, nextX⟩
  · exact .inl oog
  exact .inr ⟨_, _, lr, same, lf, nextX⟩

end EvmBridge
