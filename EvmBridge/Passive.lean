import EvmBridge.FullState

/-! Bridge steps that preserve the account map and log series. The backend
frame laws apply to a one-step execution whose sole possible access is SLOAD. -/

namespace EvmBridge
open Sonatina Ethereum

variable {code : List Opcode} {cd : CallData} {m : Machine} {s : State}
  {g : Nat} {t : Sonatina.Step} {o : Opcode} {init : LogSeries}

private theorem passive (a : AtStep cd code m s o t) (noStore : o ≠ .sstore)
    (noLog : ∀ n, o ≠ .log n) :
    (∀ k, m.access code ≠ some (.sstore k)) ∧ m.access code ≠ some .log := by
  delta Machine.access
  rw [a.atPC]
  cases o with
  | sstore => exact False.elim (noStore rfl)
  | log n => exact False.elim (noLog n rfl)
  | sload => cases h : m.stack <;> exact ⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩
  | _ => exact ⟨fun _ h => (nomatch h), fun h => (nomatch h)⟩

theorem Sim.toWorld (sim : Sim code s g t) (a : AtStep cd code m s o t)
    (noStore : o ≠ .sstore) (noLog : ∀ n, o ≠ .log n)
    (sr : StorageRel s.executionEnv.codeOwner m.world.storage s.accountMap)
    (lr : LogsRel s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim init code s g t := by
  rcases sim with low | ⟨s',h,step,gas,env,map,logs,post⟩
  · exact .inl low
  refine .inr ⟨s',h,g,step,Nat.le_refl _,gas,env,by rw [map]; exact fun _ _ => rfl, ?_⟩
  obtain ⟨deny,quiet⟩ := passive a noStore noLog
  have frame {st : Sonatina.Storage} {ls : List Sonatina.Log}
      (same : (∀ k, m.access code ≠ some (.sstore k) → st k = m.world.storage k) ∧
        (m.access code ≠ some .log → ls = m.world.logs)) :
      StorageRel s.executionEnv.codeOwner st s'.accountMap ∧
      LogsRel s.executionEnv.codeOwner init ls s'.substate := by
    obtain ⟨acc,found,read⟩ := sr
    refine ⟨⟨acc, map ▸ found, fun k small => ?_⟩, ?_⟩
    · rw [same.1 k (deny k), read k small]
    · rw [same.2 quiet]
      exact logs.trans lr
  let P := fun x => m.access code = some x
  cases t with
  | next n =>
    have run := Machine.ReachesIn.step (allowed := P) a.step (fun _ h => h) (.refl n)
    exact ⟨post.1,post.2.1,post.2.2,frame run.rawFrame⟩
  | halt out =>
    refine ⟨post, ?_⟩
    cases out with
    | reverted => trivial
    | returned =>
      have run := Machine.EndsIn.halt (allowed := P) a.step (fun _ h => h)
      exact frame run.frame

end EvmBridge
