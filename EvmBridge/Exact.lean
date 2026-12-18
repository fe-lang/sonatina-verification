import EvmBridge.Full

/-!
# Account-exact refinement

A trace without storage accesses requires no assumption about account existence.
Logs require write permission but never touch the account map.
The machine still reads the execution environment, so the call data, caller,
value and hash oracle remain related.
-/

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

variable {cd : CallData} {code : List Opcode} {P : Access → Prop}
  {m n : Machine} {s : State} {g fuel : Nat} {out : Outcome} {st : Sonatina.Storage}

theorem passive_sim {t : Sonatina.Step} (len : (encode code).length < wordMod)
    (rel : StateRel code m s) (env : EnvRel cd s.executionEnv)
    (step : m.step cd code = some t) (ok : ∀ k, m.access code = some k → False) :
    Sim code s (m.gasBound code) t := by
  obtain ⟨o, a⟩ := atStep len rel step
  delta Machine.gasBound Machine.access at *
  rw [a.atPC] at ok ⊢
  by_cases b : B1 o
  · exact core_sim len b a
  cases o with
  | plain => exact ambient_sim a env b
  | pushSymbol => exact symbol_sim a env.2.2.2.2.imm
  | codesize => exact codesize_sim a env
  | codecopy => exact codecopy_sim a env
  | host op => cases op <;> exact (ok _ rfl).elim
  | selfbalance => exact (ok .selfbalance rfl).elim
  | keccak256 => exact keccak_sim a env.2.2.2.1
  | log => exact (ok .log rfl).elim
  | sload | sstore | tload | tstore =>
    cases hs : m.stack with
    | nil =>
      have e := a.exec
      rw [Machine.exec, hs] at e
      contradiction
    | cons k _ =>
      rw [hs] at ok
      first
      | exact (ok (.sload (wrap256 k)) rfl).elim
      | exact (ok (.sstore (wrap256 k)) rfl).elim
      | exact (ok (.tload (wrap256 k)) rfl).elim
      | exact (ok (.tstore (wrap256 k)) rfl).elim
  | _ => exact False.elim (b True.intro)

theorem atLog {suffix : Sonatina.Bytes} {t : Sonatina.Step} (len : (encode code).length < wordMod)
    (rel : StateRel code m s suffix) (step : m.step cd code = some t)
    (log : m.access code = some .log) : ∃ n, AtStep cd code m s (.log n) t suffix := by
  obtain ⟨o, a⟩ := atStep len rel step
  delta Machine.access at log; rw [a.atPC] at log
  cases o with
  | log n => exact ⟨n, a⟩
  | host op => cases op <;> cases log
  | sload | sstore | tload | tstore => cases h : m.stack <;> rw [h] at log <;> cases log
  | _ => cases log

/-- With no storage access the target debit is exact and the account map
is unchanged, even when a mutable frame appends events. -/
theorem account_sim {t : Sonatina.Step} (len : (encode code).length < wordMod)
    (rel : StateRel code m s) (env : EnvRel cd s.executionEnv)
    (step : m.step cd code = some t)
    (ok : ∀ k, m.access code = some k → k = .log ∧ s.executionEnv.perm = true) :
    (s.machineState.gasAvailable.toNat < m.gasBound code ∧
      Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass) ∨
    ∃ s' h, Xstep (D_J s.executionEnv.code 0) s = .ok (s', h) ∧
      s'.machineState.gasAvailable.toNat + m.gasBound code = s.machineState.gasAvailable.toNat ∧
      s'.executionEnv = s.executionEnv ∧ s'.accountMap = s.accountMap ∧
      match t with
      | .next n => h = none ∧ 0 < m.gasBound code ∧ StateRel code n s'
      | .halt o => h = some (output o) := by
  cases acc : m.access code with
  | none =>
    rcases passive_sim len rel env step (fun _ e => by rw [acc] at e; cases e) with
      low | ⟨next, h, he, paid, same, map, _, tail⟩
    · exact .inl low
    cases t <;> exact .inr ⟨next, h, he, paid, same, map, tail⟩
  | some x =>
    obtain ⟨rfl,perm⟩ := ok x acc
    obtain ⟨_, a⟩ := atLog len rel step acc
    delta Machine.gasBound; rw [a.atPC]
    rcases log_step a with low | success
    · exact .inl low
    rw [if_pos perm] at success
    obtain ⟨_,_,rfl,hop,debit,pos,same,map,nr,_⟩ := success
    exact .inr ⟨_,_,hop,debit,same,map,rfl,pos,nr⟩

theorem account_end (len : (encode code).length < wordMod)
    (rel : StateRel code m s) (env : EnvRel cd s.executionEnv)
    (policy : ∀ a, P a → a = .log ∧ s.executionEnv.perm = true)
    (path : Machine.EndsIn cd code P m g out)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    (s.machineState.gasAvailable.toNat < g ∧ runX code fuel s = .error .OutOfGass) ∨
    ∃ last : State, last.machineState.gasAvailable.toNat + g = s.machineState.gasAvailable.toNat ∧
      last.accountMap = s.accountMap ∧
      runX code fuel s = .ok (match out with
        | .returned data _ _ _ _ => .success last ⟨data.toArray⟩
        | .reverted data => .revert last.machineState.gasAvailable.toUInt256 ⟨data.toArray⟩) := by
  induction path generalizing s fuel with
  | @halt m out step ok =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases account_sim len rel env step (fun a h => policy a (ok a h)) with ⟨low, oog⟩ | ⟨last,h,he,paid,_,map,halt⟩
    · rw [rel.code_eq] at oog
      exact .inl ⟨low, Xstep_X_X_except f _ _ _ oog⟩
    · obtain rfl := halt
      rw [rel.code_eq] at he
      refine .inr ⟨last, paid, map, ?_⟩
      cases out with
      | returned => exact Xstep_X_X_halt_success f _ _ _ _ he
      | reverted => exact Xstep_X_X_halt_revert f _ _ _ _ he
  | @step m n g out step ok _ ih =>
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    rcases account_sim len rel env step (fun a h => policy a (ok a h)) with ⟨low, oog⟩ | ⟨next,h,he,paid,same,map,tail⟩
    · rw [rel.code_eq] at oog
      exact .inl ⟨Nat.lt_add_right _ low, Xstep_X_X_except f _ _ _ oog⟩
    · obtain ⟨rfl, pos, nr⟩ := tail
      rw [rel.code_eq] at he
      have nextX : runX code (f+1) s = runX code f next :=
        Xstep_X_X_continue f _ _ _ _ he rfl
      rcases ih nr (same.symm ▸ env) (same.symm ▸ policy) (fuel := f) (by omega) with
        ⟨low, oog⟩ | ⟨last, charge, eq, hx⟩
      · exact .inl ⟨by omega, nextX.trans oog⟩
      · refine .inr ⟨last, by omega, eq.trans map, ?_⟩
        cases out <;> exact nextX.trans hx

def ReadOnlyMatches (σ : AccountMap) (available : UInt256) (g : Nat)
    (out : Outcome) (result : FrameResult) : Prop :=
  match out with
  | .returned data _ _ _ _ =>
    ∃ gas' A', result = .ok (.success (σ, gas', A') ⟨data.toArray⟩) ∧
      gas'.toNat + g = available.toNat
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧ gas'.toNat + g = available.toNat

private theorem endsIn_account (x : OracleEntry) (load : x.Loaded cd code)
    (policy : ∀ a, P a → a = .log ∧ x.I.perm = true)
    (path : Machine.EndsIn cd code P ⟨0, [], World.entry st⟩ g out) :
    (x.gas.toNat < g ∧ x.result = .error .OutOfGass) ∨
    ReadOnlyMatches x.σ x.gas g out x.result := by
  obtain ⟨len,bytes,env⟩ := load
  change x.I.code = codeBytes code at bytes
  have rel := entry_rel (st := st) x.σ x.σ₀ x.gas x.A x.I bytes
  have run := account_end len rel env policy path (fuel := x.gas.toNat + 1) (Nat.lt_succ_self _)
  unfold runX at run
  rw [← bytes] at run
  unfold fresh at run
  rw [OracleEntry.result, Ξ.eq_1]
  rcases run with ⟨low, oog⟩ | ⟨last, charge, same, done⟩
  · rw [oog]
    exact .inl ⟨low, rfl⟩
  · rw [done]
    right
    cases out with
    | returned =>
      change last.accountMap = x.σ at same
      rw [← same]
      exact ⟨last.machineState.gasAvailable.toUInt256, last.substate, rfl, charge⟩
    | reverted => exact ⟨last.machineState.gasAvailable.toUInt256, rfl, charge⟩

/-- No storage or log instructions executed. The code can contain such
instructions on other paths. Both permissions and absent owners are allowed. -/
theorem endsIn_to_Ξ_readOnly (x : OracleEntry) (load : x.Loaded cd code)
    (path : Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g out) :
    (x.gas.toNat < g ∧ x.result = .error .OutOfGass) ∨
    ReadOnlyMatches x.σ x.gas g out x.result :=
  endsIn_account x load (fun _ h => h.elim) path

/-- A log-only execution also preserves accounts, including absent owners. -/
theorem endsIn_to_Ξ_logs (x : OracleEntry) (load : x.Loaded cd code)
    (perm : x.I.perm = true)
    (path : Machine.EndsIn cd code (fun a => a = .log) ⟨0, [], World.entry st⟩ g out) :
    (x.gas.toNat < g ∧ x.result = .error .OutOfGass) ∨
    ReadOnlyMatches x.σ x.gas g out x.result :=
  endsIn_account x load (fun _ h => ⟨h, perm⟩) path

private theorem storeOp {a : Nat} (hit : m.access code = some (.sstore a)) :
    nth? code m.pc = some .sstore := by
  unfold Machine.access at hit
  cases h : nth? code m.pc with
  | none => rw [h] at hit; contradiction
  | some op =>
    rw [h] at hit
    cases op with
    | host op => cases op <;> cases hit
    | sstore => rfl
    | sload | tload | tstore => cases hs : m.stack <;> rw [hs] at hit <;> cases hit
    | _ => cases hit

private theorem storeCost {a : Nat} (hit : m.access code = some (.sstore a)) :
    m.gasBound code = 22100 := by
  unfold Machine.gasBound
  rw [storeOp hit]
  rfl

/-- A local path budget below the one-store price excludes even a warm
store, because every store contributes the full cold charge locally. -/
theorem noStores (allowed : ∀ a, P a → a = .sstore 0)
    (path : Machine.EndsIn cd code P m g out) (cost : g < 22100) :
    Machine.EndsIn cd code (fun _ => False) m g out := by
  have deny : ∀ {n : Machine}, n.gasBound code < 22100 →
      (∀ a, n.access code = some a → P a) → ∀ a, n.access code = some a → False := by
    intro n low ok a ha
    have same := allowed a (ok a ha)
    rw [same] at ha
    exact (Nat.ne_of_lt low (storeCost ha)).elim
  induction path with
  | halt step ok => exact .halt step (deny cost ok)
  | step step ok _ ih => exact .step step (deny (by omega) ok) (ih (by omega))

open Ethereum.UInt256 (ofNat)

variable {acc : Account} {data : Sonatina.Bytes} {final : Sonatina.Storage}
  {logs : List Sonatina.Log}

private theorem write_step (existsOwner : m.world.present cd = true) (len : (encode code).length < wordMod)
    (rel : StateRel code m s)
    (owner : s.accountMap.get? s.executionEnv.codeOwner = some acc)
    (step : m.step cd code = some (.next n))
    (hit : m.access code = some (.sstore 0)) :
    (s.machineState.gasAvailable.toNat < 22100 ∧
      Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass) ∨
    if s.executionEnv.perm then
      ∃ s' δ, Xstep (D_J s.executionEnv.code 0) s = .ok (s', none) ∧
        δ ≤ 22100 ∧ 0 < δ ∧
        s'.machineState.gasAvailable.toNat + δ = s.machineState.gasAvailable.toNat ∧
        s'.executionEnv = s.executionEnv ∧
        s'.accountMap = s.accountMap.insert s.executionEnv.codeOwner
          (acc.updateStorage (ofNat 0) (ofNat (n.world.storage 0))) ∧ StateRel code n s'
    else Xstep (D_J s.executionEnv.code 0) s = .error .StaticModeViolation := by
  obtain ⟨o, a⟩ := atStep len rel step
  obtain rfl := Option.some.inj (a.atPC.symm.trans (storeOp hit))
  have exec := a.exec
  rw [Machine.exec] at exec
  cases hm : m.stack with
  | nil => rw [hm] at exec; cases exec
  | cons k rest =>
    cases rest with
    | nil => rw [hm] at exec; cases exec
    | cons v tail =>
      have present := existsOwner
      simp only [hm,if_pos present] at exec
      cases exec
      have bound : ¬ s.machineState.stack.length - 2 + 0 > 1024 := by
        rw [a.rel.stack, hm, List.length_map, List.length_cons, List.length_cons,
          Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_zero]
        exact Nat.not_lt.mpr a.ranged.stack_len
      have hop := step_sstore s a.decoded
      rw [a.rel.stack, hm] at bound hop
      rw [List.map_cons, List.map_cons] at bound hop
      dsimp only at hop
      have cost : 0 < Csstore s ∧ Csstore s ≤ 22100 := by
        unfold Csstore
        dsimp only
        split_ifs <;> decide
      by_cases paid : s.machineState.gasAvailable.toNat < Csstore s
      · rw [if_pos paid] at hop
        exact .inl ⟨Nat.lt_of_lt_of_le paid cost.2, hop⟩
      rw [if_neg paid, if_neg bound] at hop
      split
      · rename_i perm
        rw [if_neg (not_not_intro perm)] at hop
        by_cases h : s.machineState.gasAvailable.toNat ≤ GasConstants.Gcallstipend
        · rw [if_pos h] at hop
          exact .inl ⟨Nat.lt_of_le_of_lt h (by decide : GasConstants.Gcallstipend < 22100), hop⟩
        rw [if_neg h, owner] at hop
        refine .inr ⟨_, _, hop, cost.2, cost.1, Nat.sub_add_cancel (Nat.le_of_not_lt paid),
          rfl, ?_, ⟨by simpa only [if_pos present] using a.ranged, a.rel.code_eq, a.advance rfl, rfl, a.rel.memory, a.rel.active⟩⟩
        have zero : wrap256 k = 0 := by
          unfold Machine.access at hit
          rw [a.atPC, hm] at hit
          injection hit with h; injection h
        change s.accountMap.insert _ (acc.updateStorage (ofNat k) (ofNat v)) =
          s.accountMap.insert _ (acc.updateStorage (ofNat 0) (ofNat (Machine.store _ k v 0)))
        rw [← zero, Machine.store_same, ofNat_wrap256, ofNat_wrap256]
      · rename_i perm
        rw [if_pos perm] at hop
        exact .inr hop

/-- A changed cell witnesses the first write, while the second-write price
excludes further writes. No assumptions on the initial storage values are
needed in the absence of reads. -/
private theorem write_end (inputs : m.world.present cd = true ∧ (encode code).length < wordMod)
    (rel : StateRel code m s) (env : EnvRel cd s.executionEnv)
    (owner : s.accountMap.get? s.executionEnv.codeOwner = some acc)
    (allowed : ∀ a, P a → a = .sstore 0)
    (path : Machine.EndsIn cd code P m g (.returned data final logs))
    (changed : final 0 ≠ m.world.storage 0) (cost : g < 44200)
    (enough : s.machineState.gasAvailable.toNat < fuel) :
    (s.machineState.gasAvailable.toNat < g ∧ runX code fuel s = .error .OutOfGass) ∨
    if s.executionEnv.perm then
      ∃ last : State, s.machineState.gasAvailable.toNat ≤ last.machineState.gasAvailable.toNat + g ∧
        last.machineState.gasAvailable.toNat ≤ s.machineState.gasAvailable.toNat ∧
        last.accountMap = s.accountMap.insert s.executionEnv.codeOwner
          (acc.updateStorage (ofNat 0) (ofNat (final 0))) ∧
        runX code fuel s = .ok (.success last ⟨data.toArray⟩)
    else runX code fuel s = .error .StaticModeViolation := by
  obtain ⟨existsOwner,len⟩ := inputs
  generalize heq : Outcome.returned data final logs = out at path
  induction path generalizing s fuel with
  | @halt m out step ok =>
    cases heq
    obtain ⟨_, a⟩ := atStep len rel step
    have deny : ∀ k, m.access code = some k → False := by
      intro k h
      rw [allowed k (ok k h)] at h
      have e := Option.some.inj (a.atPC.symm.trans (storeOp h))
      rw [e] at a
      rcases Machine.exec_returned a.exec with h | h <;> contradiction
    exact (changed ((Machine.EndsIn.halt (allowed := fun _ => False) step (fun _ h => (deny _ h).elim)).frame.1
      (fun _ h => h) 0 (fun h => h))).elim
  | @step m n g out step ok tail ih =>
    cases heq
    obtain _ | f := fuel
    · exact False.elim (Nat.not_lt_zero _ enough)
    by_cases hit : m.access code = some (.sstore 0)
    · have price := storeCost hit
      have suffix := noStores allowed tail (by omega)
      have cell := suffix.frame.1 (fun _ h => h) 0 (fun h => h)
      have w := write_step existsOwner len rel owner step hit
      rw [rel.code_eq] at w
      rcases w with ⟨low, oog⟩ | w
      · exact .inl ⟨by omega, Xstep_X_X_except f _ _ _ oog⟩
      split at w <;> rename_i perm
      · obtain ⟨next,δ,hx,cap,pos,paid,same,map,nr⟩ := w
        have nextX : runX code (f+1) s = runX code f next :=
          Xstep_X_X_continue f _ _ _ _ hx rfl
        rcases account_end len nr (same.symm ▸ env) (fun _ h => h.elim) suffix (fuel := f) (by omega) with
          ⟨low, oog⟩ | ⟨last, charge, eq, lastX⟩
        · exact .inl ⟨by omega, nextX.trans oog⟩
        · rw [if_pos perm, cell]
          exact .inr ⟨last, by omega, by omega, eq.trans map, nextX.trans lastX⟩
      · rw [if_neg perm]
        exact .inr (Xstep_X_X_except f _ _ _ w)
    · have deny : ∀ a, m.access code = some a → False := by
        intro a h
        rw [allowed a (ok a h)] at h
        exact hit h
      have cell := (Machine.ReachesIn.step (allowed := fun _ => False) step (fun _ h => (deny _ h).elim)
        (.refl n)).rawFrame.1 (fun _ h => h) 0 (fun h => h)
      rcases passive_sim len rel env step deny with ⟨low, oog⟩ | ⟨next,h,he,paid,same,map,_,rest⟩
      · rw [rel.code_eq] at oog
        exact .inl ⟨by omega, Xstep_X_X_except f _ _ _ oog⟩
      obtain ⟨rfl, pos, nr⟩ := rest
      rw [rel.code_eq] at he
      have nextX : runX code (f+1) s = runX code f next :=
        Xstep_X_X_continue f _ _ _ _ he rfl
      have still : n.world.present cd = true := by
        obtain ⟨op,_,top,_⟩ := Machine.step_eq_some step
        have away : ∀ p, op ≠ .host p := by
          intro p h
          rw [h] at top
          unfold Machine.access at deny
          rw [top] at deny
          cases p <;> exact deny _ rfl
        rw [World.present,(Machine.step_local away top step).2.2.1]
        exact existsOwner
      have after := ih (fuel := f) nr (same.symm ▸ env) (by rw [same, map, owner])
        (by rw [cell]; exact changed) (by omega) (by omega) still rfl
      rw [same, map] at after
      rcases after with ⟨low, oog⟩ | after
      · exact .inl ⟨by omega, nextX.trans oog⟩
      · rw [nextX]
        right
        split at after <;> rename_i perm
        · rw [if_pos perm]
          obtain ⟨last, charge, le, final⟩ := after
          exact ⟨last, by omega, by omega, final⟩
        · rw [if_neg perm]
          exact after

def WriteOnlyMatches (I : ExecutionEnv) (σ : AccountMap) (acc : Account)
    (available : UInt256) (g : Nat) (data : Sonatina.Bytes) (value : Nat)
    (result : FrameResult) : Prop :=
  if I.perm then
    ∃ gas' A', result = .ok (.success
      (σ.insert I.codeOwner (acc.updateStorage (ofNat 0) (ofNat value)), gas', A') ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat
  else result = .error .StaticModeViolation

/-- Exact one-write update or the static-mode exception. The private
storage sentinel used to witness a write need not match the real account. -/
theorem endsIn_to_Ξ_writeOnly (x : OracleEntry) (load : x.Loaded cd code)
    (existsOwner : cd.present = true) (present : x.σ.get? x.I.codeOwner = some acc)
    (allowed : ∀ a, P a → a = .sstore 0)
    (path : Machine.EndsIn cd code P ⟨0, [], World.entry st⟩ g (.returned data final logs))
    (changed : final 0 ≠ st 0) (cost : g < 44200) :
    (x.gas.toNat < g ∧ x.result = .error .OutOfGass) ∨
    WriteOnlyMatches x.I x.σ acc x.gas g data (final 0) x.result := by
  obtain ⟨len,bytes,env⟩ := load
  change x.I.code = codeBytes code at bytes
  have rel := entry_rel (st := st) x.σ x.σ₀ x.gas x.A x.I bytes
  have run := write_end (cd := cd) (m := ⟨0,[],World.entry st⟩) ⟨existsOwner,len⟩ rel env present allowed path changed cost
    (fuel := x.gas.toNat + 1) (Nat.lt_succ_self _)
  unfold runX at run
  rw [← bytes] at run
  unfold fresh at run
  rw [OracleEntry.result, Ξ.eq_1]
  rcases run with ⟨low, oog⟩ | run
  · rw [oog]
    exact .inl ⟨low, rfl⟩
  · right
    unfold WriteOnlyMatches
    split <;> rename_i perm
    · rw [if_pos perm] at run
      obtain ⟨last, bound, le, map, done⟩ := run
      rw [done]
      refine ⟨last.machineState.gasAvailable.toUInt256, last.substate, ?_, bound, le⟩
      change last.accountMap = x.σ.insert x.I.codeOwner _ at map
      rw [← map]
      rfl
    · rw [if_neg perm] at run
      rw [run]
      rfl

end EvmBridge
