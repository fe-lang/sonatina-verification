import EvmBridge.FullState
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
    (∀ k, m.access code = some k → allowed k) → WorldSim view cd allowed σ init code s (m.gasBound code) t

def FinalWorld (view : Observation) (cd : CallData) (P : Access → Prop) (owner : AccountAddress) (σ : AccountMap) (init : LogSeries)
    (out : Outcome) (last : State) : Prop :=
  match out with
  | .returned _ st logs tr => AccountRel view cd P σ owner st tr last.accountMap ∧
      LogsRel owner init logs last.substate
  | .reverted _ => True

/-- The original account map and initial log prefix are fixed throughout the
induction. The warm access set may change at each step. -/
theorem endsIn_sim_full {view : Observation} {cd : CallData} {code : List Opcode} {allowed : Access → Prop}
    {σ : AccountMap} {init : LogSeries} {m : Machine} {s : State} {g fuel : Nat} {out : Outcome}
    (sim : FullSimulates view cd code allowed σ init)
    (rel : FullStateRel cd code allowed σ init m s view)
    (path : Machine.EndsIn cd code allowed m g out)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    (s.machineState.gasAvailable.toNat < g ∧ runImage code cd.codeTail fuel s = .error .OutOfGass) ∨
    ∃ last : State, s.machineState.gasAvailable.toNat ≤ last.machineState.gasAvailable.toNat + g ∧
      last.machineState.gasAvailable.toNat ≤ s.machineState.gasAvailable.toNat ∧
      FinalWorld view cd allowed s.executionEnv.codeOwner σ init out last ∧
      runImage code cd.codeTail fuel s = .ok (match out with
        | .returned data _ _ _ => .success last ⟨data.toArray⟩
        | .reverted data => .revert last.machineState.gasAvailable.toUInt256 ⟨data.toArray⟩) := by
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
        exact ⟨final, Xstep_X_X_halt_success f _ _ _ _ he⟩
      | reverted => exact ⟨True.intro, Xstep_X_X_halt_revert f _ _ _ _ he⟩
  | @step m n g out step ok _ ih =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases sim rel step ok with ⟨low, oog⟩ | ⟨next, h, δ, he, cap, paid, env, tail⟩
    · rw [rel.1.code_eq] at oog
      exact .inl ⟨Nat.lt_add_right _ low, Xstep_X_X_except f _ _ _ oog⟩
    · obtain ⟨rfl, pos, _, nr, store, logs⟩ := tail
      rw [rel.1.code_eq] at he
      have nextX : runImage code cd.codeTail (f+1) s = runImage code cd.codeTail f next :=
        Xstep_X_X_continue f _ _ _ _ he rfl
      have invariant : FullStateRel cd code allowed σ init n next view := by
        refine ⟨nr, ?_⟩
        rw [env]
        exact ⟨rel.2.1, rel.2.2.1, store, logs⟩
      rcases ih invariant (fuel := f) (by omega) with
        ⟨low, oog⟩ | ⟨last, bound, le, final, hx⟩
      · exact .inl ⟨by omega, nextX.trans oog⟩
      · rw [env] at final
        refine .inr ⟨last, by omega, by omega, final, ?_⟩
        cases out <;> exact nextX.trans hx

end EvmBridge
