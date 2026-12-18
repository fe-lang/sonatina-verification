import EvmBridge.Step
import EvmBridge.Passive
import EvmBridge.Call
import EvmBridge.CodeCopy
import EvmBridge.Transient
import EvmBridge.HashLog

/-! Forward simulation at the current program counter, including operations
that read or update the execution environment, account storage and logs. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

theorem step_sim_full (ctx : FrameCtx) {m : Machine} {s : State} {t : Sonatina.Step}
    (len : (encode ctx.code).length < wordMod)
    (rel : FullStateRel ctx.cd ctx.code ctx.allowed ctx.initial ctx.logs m s ctx.view)
    (step : m.step ctx.cd ctx.code = some t)
    (ok : ∀ k, m.access ctx.code = some k → ctx.allowed k) :
    WorldSim ctx.view ctx.cd ctx.allowed ctx.initial ctx.logs ctx.code s (m.gasBound ctx.code) t := by
  obtain ⟨view, cd, code, allowed, σ, init⟩ := ctx
  obtain ⟨base, env, perm, store, logs⟩ := rel
  obtain ⟨o, a⟩ := atStep len base step
  delta Machine.gasBound Machine.access at *
  rw [a.atPC] at ok ⊢
  by_cases b : B1 o
  · exact (core_sim len b a).toWorld a (by rintro rfl; exact b)
      (by rintro rfl; exact b) (by rintro n rfl; exact b) store logs
  have pass : ∀ {g : Nat} (q : Sim code s g t cd.codeTail) (ns : o ≠ .sstore)
      (nt : o ≠ .tstore) (nl : ∀ n, o ≠ .log n),
      WorldSim view cd allowed σ init code s g t :=
    fun q ns nt nl => q.toWorld a ns nt nl store logs
  cases o with
  | plain =>
    exact pass (ambient_sim a env b) (by nofun) (by nofun) (by nofun)
  | pushSymbol => exact pass (symbol_sim a env.2.2.2.2.imm) (by nofun) (by nofun) (by nofun)
  | codesize => exact pass (codesize_sim a env) (by nofun) (by nofun) (by nofun)
  | codecopy => exact pass (codecopy_sim a env) (by nofun) (by nofun) (by nofun)
  | selfbalance =>
    exact pass (selfbalance_sim a (store.balance (ok .selfbalance rfl))) (by nofun) (by nofun) (by nofun)
  | tload =>
    apply pass (tload_sim a (store.readTransient ?_)) (by nofun) (by nofun) (by nofun)
    cases hs : m.stack with
    | nil =>
      have he := a.exec
      rw [Machine.exec, hs] at he
      contradiction
    | cons k xs =>
      rw [hs] at ok
      exact ⟨_, ok (.tload (wrap256 k)) rfl⟩
  | tstore =>
    have auth : ∀ k xs, m.stack = k :: xs → allowed (.tstore (wrap256 k)) := by
      intro k xs h
      rw [h] at ok
      exact ok _ rfl
    refine tstore_sim a store auth ?_ logs
    cases hs : m.stack with
    | nil =>
      have he := a.exec
      rw [Machine.exec, hs] at he
      contradiction
    | cons k xs => exact perm.2.2 _ (auth _ _ hs)
  | keccak256 => exact pass (keccak_sim a env.2.2.2.1) (by nofun) (by nofun) (by nofun)
  | log => exact log_sim a (perm.2.1 (ok .log rfl)) store logs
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
