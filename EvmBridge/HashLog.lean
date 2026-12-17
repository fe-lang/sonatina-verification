import EvmBridge.MemoryStep
import EvmBridge.FullState

/-! Keccak and event logs consume the same zero-padded memory slice as RETURN.
Topics on the stack are ordered from the first to the last event topic. -/

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

/-- The five oracle equations share one rule with a length-indexed topics prefix. -/
private theorem logStep (s : State) (n : Fin 5) (off len : UInt256) (topics rest : List UInt256)
    (ht : topics.length = n.val)
    (hs : s.machineState.stack = off :: len :: (topics ++ rest))
    (hd : decode s.executionEnv.code s.machineState.pc = some (instruction (.log n))) :
    Xstep (D_J s.executionEnv.code 0) s =
      let memoryCost := memoryExpansionCost s (operation (.log n))
      if s.machineState.gasAvailable.toNat < memoryCost then .error .OutOfGass
      else
        let gasAvailable' := s.machineState.gasAvailable.subNat memoryCost
        let logCost := 375 + 8 * len.toNat + n.val * 375
        if gasAvailable'.toNat < logCost then .error .OutOfGass
        else if s.machineState.stack.length - (n.val + 2) + 0 > 1024 then .error .StackOverflow
        else if ¬ s.executionEnv.perm then .error .StaticModeViolation
        else
          let mem := s.machineState.memory.readWithPadding off.toNat len.toNat
          .ok ({s with
            substate.logSeries := s.substate.logSeries.push ⟨s.executionEnv.codeOwner, topics.toArray, mem⟩
            machineState.stack := rest
            machineState.activeWords :=
              UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat off.toNat len.toNat)
            machineState.gasAvailable := gasAvailable'.subNat logCost
            machineState.pc := s.machineState.pc + ⟨1⟩
            machineState.execLength := s.machineState.execLength + 1
          }, none) := by
  rcases n with ⟨_ | _ | _ | _ | _ | n,h⟩ <;> try omega
  all_goals
    first
    | rw [step_log0 s hd, hs]
    | rw [step_log1 s hd, hs]
    | rw [step_log2 s hd, hs]
    | rw [step_log3 s hd, hs]
    | rw [step_log4 s hd, hs]
    rcases topics with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_,_⟩⟩⟩⟩⟩ <;>
      simp only [List.length_cons, List.length_nil] at ht <;> first
        | omega
        | simp only [List.cons_append, List.nil_append, Nat.zero_mul, Nat.add_zero]; rfl

private theorem log_cost (s : State) (n : Fin 5) (a b : UInt256) (tail : List UInt256)
    (hs : s.machineState.stack = a :: b :: tail) :
    memoryExpansionCost s (operation (.log n)) =
      Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat))
        - Cₘ s.machineState.activeWords := by
  rcases n with ⟨_ | _ | _ | _ | _ | n,h⟩ <;> try omega
  all_goals
    unfold memoryExpansionCost memoryExpansionCost.μᵢ'
    rw [hs]
    rfl

variable {cd : CallData} {code : List Opcode} {m : Machine} {s : State} {t : Sonatina.Step}

theorem keccak_sim (a : AtStep cd code m s .keccak256 t)
    (hash : ∀ xs, cd.hash xs = fromByteArrayBigEndian (KEC ⟨xs.toArray⟩)) :
    Sim code s (Opcode.keccak256.gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  rw [Machine.exec] at he
  split at he <;> try contradiction
  rename_i off len tail hs
  cases he
  have bound : ¬ s.machineState.stack.length - 2 + 1 > 1024 := by
    rw [a.rel.stack, List.length_map]
    have := a.rel.ranged.stack_len
    omega
  have wr := a.rel.ranged.stack_lt
  rw [hs] at wr
  have ho := UInt256.toNat_ofNat_of_lt wr.head
  have hl := UInt256.toNat_ofNat_of_lt wr.tail.head
  have charge : memoryExpansionCost s .KECCAK256 = expansion m.world.activeWords off len := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', a.rel.stack, hs, ho, hl,
          expansion_eq _ wr.head wr.tail.head]
    rw [a.rel.active]
  have hop := step_keccak s a.decoded
  rw [hs, Opcode.gasBound]
  rw [a.rel.stack, hs] at hop bound
  simp only [List.map_cons] at bound
  simp only [List.map_cons, if_neg bound, charge, ho, hl, a.rel.memory.read,
    Sat256.subNat_toNat, GasConstants.Gkeccak256, GasConstants.Gkeccak256word, ← hash] at hop
  split at hop
  · exact .inl ⟨by omega, hop⟩
  · split at hop
    · exact .inl ⟨by omega, hop⟩
    · refine .inr ⟨_, _, hop, ?_, rfl, rfl, rfl, rfl, by omega, a.ranged, a.rel.code_eq, a.advance rfl,
                    congrArg (List.cons · (tail.map UInt256.ofNat)) (ofNat_wrap256 _).symm, a.rel.memory, ?_⟩
      · simp only [Sat256.subNat_toNat]
        omega
      · exact (highWater _ wr.head wr.tail.head).trans (congrArg (fun n => maxNat n _) a.rel.active)


private theorem pushed {owner : AccountAddress} {init : LogSeries}
    {logs : List Sonatina.Log} {sub : Substate} (lr : LogsRel owner init logs sub)
    (l : Sonatina.Log) :
    LogsRel owner init (logs ++ [l])
      { sub with logSeries := sub.logSeries.push (encodeLog owner l) } := by
  unfold LogsRel at *
  simp [lr]

/-- The log transition needs no account lookup. In a static frame it
traps after gas and stack checks. Otherwise it preserves the account map. -/
theorem log_step {n : Fin 5} (a : AtStep cd code m s (.log n) t) :
    let g := (Opcode.log n).gasBound m.world.activeWords m.stack
    (s.machineState.gasAvailable.toNat < g ∧
      Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass) ∨
    if s.executionEnv.perm then
      ∃ next last, t = .next next ∧ Xstep (D_J s.executionEnv.code 0) s = .ok (last, none) ∧
        last.machineState.gasAvailable.toNat + g = s.machineState.gasAvailable.toNat ∧
        0 < g ∧ last.executionEnv = s.executionEnv ∧ last.accountMap = s.accountMap ∧
        StateRel code next last ∧ next.world.storage = m.world.storage ∧
        ∀ init, LogsRel s.executionEnv.codeOwner init m.world.logs s.substate →
          LogsRel s.executionEnv.codeOwner init next.world.logs last.substate
    else Xstep (D_J s.executionEnv.code 0) s = .error .StaticModeViolation := by
  dsimp only
  have he := a.exec
  rw [Machine.exec] at he
  split at he <;> try contradiction
  rename_i off len tail hs
  split at he <;> try contradiction
  rename_i enough
  cases he
  have bound : ¬ s.machineState.stack.length - (n.val + 2) + 0 > 1024 := by
    rw [a.rel.stack, List.length_map]
    have := a.rel.ranged.stack_len
    omega
  have wr := a.rel.ranged.stack_lt
  rw [hs] at wr
  have ho := UInt256.toNat_ofNat_of_lt wr.head
  have hl := UInt256.toNat_ofNat_of_lt wr.tail.head
  have charge : memoryExpansionCost s (operation (.log n)) = expansion m.world.activeWords off len := by
    rw [log_cost s n (UInt256.ofNat off) (UInt256.ofNat len) (tail.map UInt256.ofNat)
          (by rw [a.rel.stack, hs]; rfl), ho, hl, expansion_eq _ wr.head wr.tail.head, a.rel.active]
  have hop := logStep s n (UInt256.ofNat off) (UInt256.ofNat len)
    ((tail.take n.val).map UInt256.ofNat) ((tail.drop n.val).map UInt256.ofNat)
    (by rw [List.length_map, List.length_take, Nat.min_eq_left enough])
    (by rw [a.rel.stack, hs, ← List.map_append, List.take_append_drop]; rfl) a.decoded
  rw [hs, Opcode.gasBound]
  simp only [if_neg bound, charge, ho, hl, a.rel.memory.read,
    Sat256.subNat_toNat] at hop
  split at hop
  · exact .inl ⟨by omega, hop⟩
  · split at hop
    · exact .inl ⟨by omega, hop⟩
    · right
      split
      next yes =>
        rw [if_neg (not_not.mpr yes)] at hop
        refine ⟨_,_,rfl,hop,?_,by omega,rfl,rfl,
          ⟨a.ranged,a.rel.code_eq,a.advance rfl,rfl,a.rel.memory,?_⟩,rfl,
          fun _ lr => pushed lr ⟨tail.take n.val,memReadBytes m.world.memory off len⟩⟩
        · simp only [Sat256.subNat_toNat]
          omega
        · exact (highWater _ wr.head wr.tail.head).trans (congrArg (fun n => maxNat n _) a.rel.active)
      next disabled =>
        rw [if_pos disabled] at hop
        exact hop

theorem log_sim_debit {n : Fin 5} {init : LogSeries} (a : AtStep cd code m s (.log n) t)
    (perm : s.executionEnv.perm = true)
    (sr : StorageRel s.executionEnv.codeOwner m.world.storage s.accountMap)
    (lr : LogsRel s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim init code s ((Opcode.log n).gasBound m.world.activeWords m.stack) t ∧
    ∀ next, Xstep (D_J s.executionEnv.code 0) s = .ok (next, none) →
      next.accountMap = s.accountMap ∧
      next.machineState.gasAvailable.toNat + (Opcode.log n).gasBound m.world.activeWords m.stack =
        s.machineState.gasAvailable.toNat := by
  rcases log_step a with ⟨low,oog⟩ | next
  · exact ⟨.inl ⟨low,oog⟩, fun _ ok => by rw [oog] at ok; contradiction⟩
  rw [if_pos perm] at next
  obtain ⟨_,_,rfl,hop,debit,pos,same,map,rel,storage,logs⟩ := next
  refine ⟨.inr ⟨_,_,_,hop,Nat.le_refl _,debit,same,?_,rfl,pos,rel,?_,logs init lr⟩,?_⟩
  · rw [map]
    exact fun _ _ => rfl
  · rw [storage,map]
    exact sr
  · intro last ok
    rw [hop] at ok
    cases ok
    exact ⟨map,debit⟩

theorem log_sim {n : Fin 5} {init : LogSeries} (a : AtStep cd code m s (.log n) t)
    (perm : s.executionEnv.perm = true)
    (sr : StorageRel s.executionEnv.codeOwner m.world.storage s.accountMap)
    (lr : LogsRel s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim init code s ((Opcode.log n).gasBound m.world.activeWords m.stack) t :=
  (log_sim_debit a perm sr lr).1

end EvmBridge
