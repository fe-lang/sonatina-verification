import EvmBridge.FullState

/-! Exact-cost steps that leave both key spaces and the event list unchanged. -/
namespace EvmBridge
open Sonatina Ethereum

variable {code : List Opcode} {cd : CallData} {m : Machine} {s : State}
  {g : Nat} {t : Sonatina.Step} {o : Opcode} {init : Option LogSeries}
  {view : Observation} {P : Access → Prop} {σ : AccountMap}

theorem Sim.toWorld (sim : Sim code s g t cd.codeTail)
    (a : AtStep cd code m s o t cd.codeTail)
    (nh : ∀ x, o ≠ .host x) (noStore : o ≠ .sstore) (noTStore : o ≠ .tstore) (noLog : ∀ n, o ≠ .log n)
    (sr : AccountRel view (current cd m.world) P σ s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap)
    (lr : Journal s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim view (current cd m.world) P σ init code s g t := by
  rcases sim with low | ⟨s',h,step,gas,env,map,logs,post⟩
  · exact .inl low
  refine .inr ⟨s',h,g,step,Nat.le_refl _,gas,env,?_⟩
  let R := fun x => m.access code = some x
  have quiet : (∀ k, ¬ R (.sstore k)) ∧ (∀ k, ¬ R (.tstore k)) ∧ ¬ R .log := by
    unfold R Machine.access
    rw [a.atPC]
    cases o with
    | host op => exact (nh op rfl).elim
    | sstore => exact False.elim (noStore rfl)
    | tstore => exact False.elim (noTStore rfl)
    | log n => exact False.elim (noLog n rfl)
    | sload | tload => cases m.stack <;> exact ⟨fun _ h => (nomatch h),fun _ h => (nomatch h),fun h => (nomatch h)⟩
    | _ => exact ⟨fun _ h => (nomatch h),fun _ h => (nomatch h),fun h => (nomatch h)⟩
  have deny : Access.NoExternal R := by
    intro v h
    unfold R Machine.access at h
    rw [a.atPC] at h
    cases o with
    | host op => exact (nh op rfl).elim
    | sload | tload | sstore | tstore => cases hs : m.stack <;> rw [hs] at h <;> cases h
    | _ => cases h
  have frame {st tr : Sonatina.Storage} {ls : List Sonatina.Log}
      (same : (∀ k, (¬ R (.sstore k)) → st k = m.world.storage k) ∧
        ((¬ R .log) → ls = m.world.logs))
      (temp : ∀ k, (¬ R (.tstore k)) → tr k = m.world.transient k) :
      AccountRel view (current cd m.world) P σ s.executionEnv.codeOwner st tr s'.accountMap ∧
      Journal s.executionEnv.codeOwner init ls s'.substate := by
    rw [map, funext fun k => same.1 k (quiet.1 k), funext fun k => temp k (quiet.2.1 k),
        same.2 quiet.2.2]
    exact ⟨sr, fun start e => logs.trans (lr start e)⟩
  cases t with
  | next n =>
    have run := Machine.ReachesIn.step (allowed := R) a.step (fun _ h => h) (.refl n)
    exact ⟨post.1,post.2.1,by omega,post.2.2,frame ⟨run.rawFrame.1 deny,run.rawFrame.2⟩ (run.transientFrame deny)⟩
  | halt out =>
    refine ⟨post, ?_⟩
    cases out with
    | reverted => trivial
    | returned =>
      have run := Machine.EndsIn.halt (allowed := R) a.step (fun _ h => h)
      exact frame ⟨run.frame.1 deny,run.frame.2⟩ (run.transientFrame deny)

end EvmBridge
