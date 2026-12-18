import EvmBridge.FullState

/-! Exact-cost steps that leave both key spaces and the event list unchanged. -/
namespace EvmBridge
open Sonatina Ethereum

variable {code : List Opcode} {cd : CallData} {m : Machine} {s : State}
  {g : Nat} {t : Sonatina.Step} {o : Opcode} {init : LogSeries}
  {view : Observation} {P : Access → Prop} {σ : AccountMap}

theorem Sim.toWorld (sim : Sim code s g t cd.codeTail)
    (a : AtStep cd code m s o t cd.codeTail)
    (noStore : o ≠ .sstore) (noTStore : o ≠ .tstore) (noLog : ∀ n, o ≠ .log n)
    (sr : AccountRel view cd P σ s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap)
    (lr : LogsRel s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim view cd P σ init code s g t := by
  rcases sim with low | ⟨s',h,step,gas,env,map,logs,post⟩
  · exact .inl low
  refine .inr ⟨s',h,g,step,Nat.le_refl _,gas,env,?_⟩
  let R := fun x => m.access code = some x
  have quiet : (∀ k, ¬ R (.sstore k)) ∧ (∀ k, ¬ R (.tstore k)) ∧ ¬ R .log := by
    unfold R Machine.access
    rw [a.atPC]
    cases o with
    | sstore => exact False.elim (noStore rfl)
    | tstore => exact False.elim (noTStore rfl)
    | log n => exact False.elim (noLog n rfl)
    | sload | tload => cases m.stack <;> exact ⟨fun _ h => (nomatch h),fun _ h => (nomatch h),fun h => (nomatch h)⟩
    | _ => exact ⟨fun _ h => (nomatch h),fun _ h => (nomatch h),fun h => (nomatch h)⟩
  have frame {st tr : Sonatina.Storage} {ls : List Sonatina.Log}
      (same : (∀ k, (¬ R (.sstore k)) → st k = m.world.storage k) ∧
        ((¬ R .log) → ls = m.world.logs))
      (temp : ∀ k, (¬ R (.tstore k)) → tr k = m.world.transient k) :
      AccountRel view cd P σ s.executionEnv.codeOwner st tr s'.accountMap ∧
      LogsRel s.executionEnv.codeOwner init ls s'.substate := by
    rw [map, funext fun k => same.1 k (quiet.1 k), funext fun k => temp k (quiet.2.1 k),
        same.2 quiet.2.2]
    exact ⟨sr, logs.trans lr⟩
  cases t with
  | next n =>
    have run := Machine.ReachesIn.step (allowed := R) a.step (fun _ h => h) (.refl n)
    exact ⟨post.1,post.2.1,by omega,post.2.2,frame run.rawFrame run.transientFrame⟩
  | halt out =>
    refine ⟨post, ?_⟩
    cases out with
    | reverted => trivial
    | returned =>
      have run := Machine.EndsIn.halt (allowed := R) a.step (fun _ h => h)
      exact frame run.frame run.transientFrame

end EvmBridge
