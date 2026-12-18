import EvmBridge.Storage

/-! Cancun transient reads and writes use the owner's separate transient map.
Both account-local reads leave the oracle account map unchanged. -/

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM
open Ethereum.UInt256 (ofNat)

variable {suffix : Sonatina.Bytes} {cd : CallData} {code : List Opcode} {m : Machine} {s : State} {t : Sonatina.Step}

theorem selfbalance_sim (a : AtStep (suffix := suffix) cd code m s .selfbalance t)
    (sb : s.selfbalance = ofNat (m.world.balance cd)) : Sim (suffix := suffix) code s 5 t := by
  have exec := a.exec
  rw [Machine.exec] at exec
  cases exec
  have hop := step_selfbalance s a.decoded
  have bound : ¬ s.machineState.stack.length - 0 + 1 > 1024 := by
    rw [a.rel.stack, List.length_map, Nat.sub_zero]
    exact Nat.not_lt.mpr a.ranged.stack_len
  rw [if_neg bound] at hop
  split at hop
  · rename_i h; exact .inl ⟨h, hop⟩
  · rename_i paid
    refine .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt paid),
      rfl, rfl, rfl, rfl, by decide, a.ranged, a.rel.code_eq, a.advance rfl, ?_,
      a.rel.memory, a.rel.active⟩
    change s.selfbalance :: s.machineState.stack =
      ofNat (wrap256 (m.world.balance cd)) :: m.stack.map ofNat
    rw [sb, ofNat_wrap256, a.rel.stack]

theorem tload_sim (a : AtStep (suffix := suffix) cd code m s .tload t)
    (slots : ∀ q, q < wordMod → (s.accountMap.get? s.executionEnv.codeOwner).option
      ⟨0⟩ (fun acc => acc.tstorage.getD (ofNat q) ⟨0⟩) = ofNat (m.world.transient q)) :
    Sim (suffix := suffix) code s 100 t := by
  have exec := a.exec
  rw [Machine.exec] at exec
  cases hm : m.stack with
  | nil => rw [hm] at exec; cases exec
  | cons k tail =>
    rw [hm] at exec
    cases exec
    have load : (s.accountMap.get? s.executionEnv.codeOwner).option
        ⟨0⟩ (fun acc => acc.tstorage.getD (ofNat k) ⟨0⟩) =
        ofNat (wrap256 (m.world.transient (wrap256 k))) := by
      have val := slots (wrap256 k) (ofNat k).val.isLt
      rw [ofNat_wrap256] at val
      exact val.trans (ofNat_wrap256 _).symm
    have bound := a.rel.ranged.stack_len
    rw [hm, List.length_cons] at bound
    have hop := step_tload s a.decoded
    simp only [a.rel.stack, hm, List.map_cons, List.length_cons, List.length_map,
      Nat.succ_sub_succ_eq_sub, Nat.sub_zero, if_neg (Nat.not_lt.mpr bound), load] at hop
    split at hop
    · rename_i h; exact .inl ⟨h, hop⟩
    · rename_i paid
      exact .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt paid),
        rfl, rfl, rfl, rfl, by decide, a.ranged, a.rel.code_eq, a.advance rfl, rfl,
        a.rel.memory, a.rel.active⟩

variable {view : Observation} {P : Access → Prop} {σ : AccountMap}

theorem tstore_sim
    (a : AtStep (suffix := cd.codeTail) cd code m s .tstore t)
    (sr : AccountRel view (current cd m.world) P σ s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap)
    (auth : ∀ k xs, m.stack = k :: xs → P (.tstore (wrap256 k)))
    (perm : s.executionEnv.perm = true)
    {init : Option LogSeries} (lr : Journal s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim view (current cd m.world) P σ init code s 100 t := by
  have exec := a.exec
  rw [Machine.exec] at exec
  cases hm : m.stack with
  | nil => rw [hm] at exec; cases exec
  | cons k rest =>
    cases rest with
    | nil => rw [hm] at exec; cases exec
    | cons v tail =>
      rw [hm] at exec
      cases exec
      have bound : ¬ s.machineState.stack.length - 2 + 0 > 1024 := by
        rw [a.rel.stack, hm, List.length_map, List.length_cons, List.length_cons,
          Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_zero]
        exact Nat.not_lt.mpr a.ranged.stack_len
      have hop := step_tstore s a.decoded
      rw [a.rel.stack, hm] at bound hop
      rw [List.map_cons, List.map_cons] at bound hop
      dsimp only at hop
      by_cases paid : s.machineState.gasAvailable.toNat < Ctstore
      · rw [if_pos paid] at hop
        exact .inl ⟨paid, hop⟩
      · rw [if_neg paid, if_neg bound, if_neg (not_not_intro perm)] at hop
        exact .inr ⟨_, _, 100, hop, .refl, Nat.sub_add_cancel (Nat.le_of_not_lt paid),
          rfl, rfl, by decide, by decide,
          ⟨a.ranged, a.rel.code_eq, a.advance rfl, rfl, a.rel.memory, a.rel.active⟩,
          sr.writeTransient k v (auth k _ hm), lr⟩

end EvmBridge
