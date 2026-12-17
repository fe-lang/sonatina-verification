import EvmBridge.Step
import EvmBridge.Passive
import EvmBridge.Call
import EvmBridge.Storage
import EvmBridge.HashLog

/-! Forward simulation at the current program counter, including operations
that read or update the execution environment, account storage and logs. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

theorem step_sim_full {cd : CallData} {code : List Opcode} {allowed : Access → Prop}
    {σ : AccountMap} {init : LogSeries} {m : Machine} {s : State} {t : Sonatina.Step}
    (len : (encode code).length < wordMod)
    (rel : FullStateRel cd code allowed σ init m s)
    (step : m.step cd code = some t)
    (ok : ∀ k, m.access code = some k → allowed k) :
    WorldSim init code s (m.gasBound code) t := by
  obtain ⟨base, env, perm, store, _, logs⟩ := rel
  obtain ⟨o, a⟩ := atStep len base step
  delta Machine.gasBound Machine.access at *
  rw [a.atPC] at ok ⊢
  by_cases b : B1 o
  · exact (core_sim len b a).toWorld a (by rintro rfl; exact b)
      (by rintro n rfl; exact b) store logs
  cases o with
  | plain op =>
    have h : op = .caller ∨ op = .callvalue ∨ op = .calldatasize ∨ op = .calldataload := by
      cases op <;> first | exact False.elim (b True.intro) | simp
    exact (call_sim a env h).toWorld a (by intro h; cases h) (by intro n h; cases h) store logs
  | keccak256 =>
    exact (keccak_sim a env.2.2.2).toWorld a (by intro h; cases h) (by intro n h; cases h) store logs
  | log => exact log_sim a (perm.2 (ok .log rfl)) store logs
  | sload => exact sload_sim a store logs
  | sstore =>
    refine sstore_sim a store ?_ logs
    cases hs : m.stack with
    | nil =>
      have he := a.exec
      rw [Machine.exec, hs] at he
      contradiction
    | cons k xs =>
      rw [hs] at ok
      exact perm.1 _ (ok (.sstore (wrap256 k)) rfl)
  | _ => exact False.elim (b True.intro)

end EvmBridge
