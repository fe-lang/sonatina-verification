import EvmBridge.State
import Ethereum.Theory.ProgressLemmas

/-! Composition of a forward step simulation through the oracle's gas-fuelled
iterator. The only prefix that can exhaust its gas ends in OutOfGass. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

def Simulates (cd : CallData) (code : List Opcode) : Prop :=
  ∀ {m s t}, StateRel code m s → m.step cd code = some t → Sim code s (m.gasBound code) t

variable {cd : CallData} {code : List Opcode} {allowed : Access → Prop}
  {m n : Machine} {s : State} {g fuel : Nat} {out : Outcome}

noncomputable abbrev runX (code : List Opcode) (fuel : Nat) (s : State) :=
  X fuel (D_J (codeBytes code) 0) s

/-- At each prefix the remaining fuel still strictly exceeds the gas available.
In particular backward edges require no acyclicity or code-length bound. -/
theorem reachesIn_sim (sim : Simulates cd code) (rel : StateRel code m s)
    (path : Machine.ReachesIn cd code allowed m g n)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    (s.machineState.gasAvailable.toNat < g ∧ runX code fuel s = .error .OutOfGass) ∨
    ∃ f s', StateRel code n s' ∧ s'.machineState.gasAvailable.toNat < f ∧
      s'.machineState.gasAvailable.toNat + g = s.machineState.gasAvailable.toNat ∧
      runX code fuel s = runX code f s' := by
  induction path generalizing s fuel with
  | refl => exact .inr ⟨_, _, rel, enough, rfl, rfl⟩
  | @step m mid n g step _ _ ih =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases sim rel step with ⟨low, oog⟩ | ⟨next, h, he, paid, _, _, _, tail⟩
    · rw [rel.code_eq] at oog
      exact .inl ⟨Nat.lt_add_right _ low, Xstep_X_X_except f _ _ _ oog⟩
    · obtain ⟨rfl, pos, nextRel⟩ := tail
      rw [rel.code_eq] at he
      have nextX : runX code (f+1) s = runX code f next :=
        Xstep_X_X_continue f _ _ _ _ he rfl
      rcases ih nextRel (fuel := f) (by omega) with
        ⟨low, oog⟩ | ⟨f', last, lr, lf, gas, hx⟩
      · exact .inl ⟨by omega, nextX.trans oog⟩
      · exact .inr ⟨f', last, lr, lf, by omega, nextX.trans hx⟩

private theorem terminal (p : Machine.EndsIn cd code allowed m g out) :
    ∃ n cost, Machine.ReachesIn cd code allowed m cost n ∧
      n.step cd code = some (.halt out) ∧ g = cost + n.gasBound code := by
  induction p with
  | halt h _ => exact ⟨_, 0, .refl _, h, (Nat.zero_add _).symm⟩
  | step h ha _ ih =>
    obtain ⟨n, cost, path, done, rfl⟩ := ih
    exact ⟨n, _, .step h ha path, done, (Nat.add_assoc ..).symm⟩

/-- A finite terminating source trace suffices for an exact terminal byte and
gas comparison, even when the oracle has too little gas to complete the trace. -/
theorem endsIn_sim (sim : Simulates cd code) (rel : StateRel code m s)
    (path : Machine.EndsIn cd code allowed m g out)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    (s.machineState.gasAvailable.toNat < g ∧ runX code fuel s = .error .OutOfGass) ∨
    ∃ last : State, last.machineState.gasAvailable.toNat + g = s.machineState.gasAvailable.toNat ∧
      runX code fuel s = .ok (match out with
        | .returned data _ _ _ _ => .success last ⟨data.toArray⟩
        | .reverted data => .revert last.machineState.gasAvailable.toUInt256 ⟨data.toArray⟩) := by
  obtain ⟨n, cost, pref, stop, rfl⟩ := terminal path
  rcases reachesIn_sim sim rel pref enough with ⟨low, oog⟩ | ⟨f, pre, hr, hf, gas, hx⟩
  · exact .inl ⟨Nat.lt_add_right _ low, oog⟩
  obtain _ | f := f
  · exact False.elim (Nat.not_lt_zero _ hf)
  rcases sim hr stop with ⟨low, oog⟩ | ⟨last, h, he, paid, _, _, _, halt⟩
  · rw [hr.code_eq] at oog
    exact .inl ⟨by omega, hx.trans (Xstep_X_X_except f _ _ _ oog)⟩
  · change h = some (output out) at halt
    subst h
    rw [hr.code_eq] at he
    refine .inr ⟨last, by omega, hx.trans ?_⟩
    cases out with
    | returned => exact Xstep_X_X_halt_success f _ _ _ _ he
    | reverted => exact Xstep_X_X_halt_revert f _ _ _ _ he

end EvmBridge
