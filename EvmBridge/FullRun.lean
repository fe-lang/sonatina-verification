import EvmBridge.FullStep
import EvmBridge.Run

/-! Every continuing instruction consumes positive gas. An upper bound on
each debit therefore suffices for both the frame budget and the fuel proof. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

noncomputable abbrev runImage (code : List Opcode) (suffix : Sonatina.Bytes) (fuel : Nat) (s : State) :=
  X fuel (D_J (image code suffix) 0) s

def FullSimulates (view : Observation) (cd : CallData) (code : List Opcode) (allowed : Access → Prop)
    (σ : AccountMap) (init : LogSeries) : Prop :=
  ∀ {m s t}, FullStateRel cd code allowed σ init m s view → m.step cd code = some t →
    (∀ k, m.access code = some k → allowed k) → WorldSim view cd allowed σ (some init) code s (m.gasBound code) t

def FinalWorld (view : Observation) (cd : CallData) (P : Access → Prop) (owner : AccountAddress) (σ : AccountMap) (init : LogSeries)
    (out : Outcome) (last : State) : Prop :=
  match out with
  | .returned _ st logs tr _ => AccountRel view cd P σ owner st tr last.accountMap ∧
      LogsRel owner init logs last.substate
  | .reverted _ => True

/-- Terminal bytes and residual state before Ξ projects the frame result. -/
noncomputable def terminal (last : State) : Outcome → ExecutionResult State
  | .returned data _ _ _ _ => .success last ⟨data.toArray⟩
  | .reverted data => .revert last.machineState.gasAvailable.toUInt256 ⟨data.toArray⟩

/-- The original account map and initial log prefix are fixed throughout the
induction. The warm access set may change at each step. -/
theorem endsIn_sim_full (ctx : FrameCtx) {m : Machine} {s : State} {g fuel : Nat} {out : Outcome}
    (sim : FullSimulates ctx.view ctx.cd ctx.code ctx.allowed ctx.initial ctx.logs)
    (rel : FullStateRel ctx.cd ctx.code ctx.allowed ctx.initial ctx.logs m s ctx.view)
    (path : Machine.EndsIn ctx.cd ctx.code ctx.allowed m g out)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    (s.machineState.gasAvailable.toNat < g ∧ runImage ctx.code ctx.cd.codeTail fuel s = .error .OutOfGass) ∨
    ∃ last : State, s.machineState.gasAvailable.toNat ≤ last.machineState.gasAvailable.toNat + g ∧
      last.machineState.gasAvailable.toNat ≤ s.machineState.gasAvailable.toNat ∧
      FinalWorld ctx.view ctx.cd ctx.allowed s.executionEnv.codeOwner ctx.initial ctx.logs out last ∧
      runImage ctx.code ctx.cd.codeTail fuel s = .ok (terminal last out) := by
  induction path generalizing s fuel with
  | @halt m out step ok =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases sim rel step ok with ⟨low, oog⟩ | ⟨last, h, δ, he, cap, paid, _, halt⟩
    · rw [rel.1.code_eq] at oog
      exact .inl ⟨low, Xstep_X_X_except f _ _ _ oog⟩
    · obtain ⟨rfl, final⟩ := halt
      rw [rel.1.code_eq] at he
      refine .inr ⟨last, by omega, by omega, ?_⟩
      cases out with
      | returned =>
        exact ⟨⟨final.1,final.2.exact⟩, Xstep_X_X_halt_success f _ _ _ _ he⟩
      | reverted => exact ⟨True.intro, Xstep_X_X_halt_revert f _ _ _ _ he⟩
  | @step m n g out step ok _ ih =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases sim rel step ok with ⟨low, oog⟩ | ⟨next, h, δ, he, cap, paid, env, tail⟩
    · rw [rel.1.code_eq] at oog
      exact .inl ⟨Nat.lt_add_right _ low, Xstep_X_X_except f _ _ _ oog⟩
    · obtain ⟨rfl, pos, _, nr, store, logs⟩ := tail
      rw [rel.1.code_eq] at he
      have nextX : runImage ctx.code ctx.cd.codeTail (f+1) s = runImage ctx.code ctx.cd.codeTail f next :=
        Xstep_X_X_continue f _ _ _ _ he rfl
      have invariant : FullStateRel ctx.cd ctx.code ctx.allowed ctx.initial ctx.logs n next ctx.view := by
        refine ⟨nr, ?_⟩
        rw [env]
        exact ⟨rel.2.1, rel.2.2.1, store, logs.exact, Machine.step_idle rel.2.2.2.2.2 step⟩
      rcases ih invariant (fuel := f) (by omega) with
        ⟨low, oog⟩ | ⟨last, bound, le, final, hx⟩
      · exact .inl ⟨by omega, nextX.trans oog⟩
      · rw [env] at final
        refine .inr ⟨last, by omega, by omega, final, ?_⟩
        exact nextX.trans hx

end EvmBridge
