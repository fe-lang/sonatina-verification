import EvmBridge.Memory
import EvmBridge.State
import Ethereum.Theory.OpcodeLemmas

/-! Byte memory, expansion charges, normal halts and reverts in the Cancun oracle. -/

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

variable {suffix : Sonatina.Bytes} {cd : CallData} {code : List Opcode} {m : Machine} {s : State} {t : Sonatina.Step}

theorem highWater (aw : UInt256) {off len : Nat} (ho : off < wordMod)
    (hl : len < wordMod) :
    (UInt256.ofNat (MachineState.M aw.toNat off len)).toNat =
      maxNat aw.toNat (memWords off len) := by
  have ha : aw.toNat < UInt256.size := aw.val.isLt
  change off < UInt256.size at ho
  change len < UInt256.size at hl
  rw [UInt256.toNat_ofNat_of_lt]
  · cases len <;> simp [MachineState.M, memWords, maxNat, max_def]
  · cases len with
    | zero => exact ha
    | succ n =>
      change max aw.toNat ((off + n.succ + 31) / 32) < UInt256.size
      have : 32 < UInt256.size := by decide
      omega

theorem expansion_eq (aw : UInt256) {off len : Nat} (ho : off < wordMod)
    (hl : len < wordMod) :
    Cₘ (UInt256.ofNat (MachineState.M aw.toNat off len)) - Cₘ aw =
      expansion aw.toNat off len := by
  unfold Cₘ
  simp only [highWater _ ho hl]
  rfl

theorem stop_sim (a : AtStep (suffix := suffix) cd code m s .stop t) :
    Sim (suffix := suffix) code s (Opcode.stop.gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  rw [Machine.exec] at he
  cases he
  have bound : ¬ s.machineState.stack.length - 0 + 0 > 1024 := by
    rw [a.rel.stack, List.length_map, Nat.sub_zero]
    exact Nat.not_lt.mpr a.rel.ranged.stack_len
  have hop := step_stop s a.decoded
  dsimp only at hop
  rw [if_neg bound] at hop
  exact .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.zero_le _), rfl, rfl, rfl, rfl⟩

theorem ret_sim (a : AtStep (suffix := suffix) cd code m s .ret t) :
    Sim (suffix := suffix) code s (Opcode.ret.gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  rw [Machine.exec] at he
  split at he <;> try contradiction
  rename_i off len tail hs
  cases he
  have bound : ¬ s.machineState.stack.length - 2 + 0 > 1024 := by
    rw [a.rel.stack, List.length_map]
    have := a.rel.ranged.stack_len
    omega
  have wr := a.rel.ranged.stack_lt
  rw [hs] at wr
  have ho := UInt256.toNat_ofNat_of_lt wr.head
  have hl := UInt256.toNat_ofNat_of_lt wr.tail.head
  have charge : memoryExpansionCost s .RETURN = expansion m.world.activeWords off len := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', a.rel.stack, hs, ho, hl,
          expansion_eq _ wr.head wr.tail.head]
    rw [a.rel.active]
  have hop := step_return s a.decoded
  rw [hs, Opcode.gasBound]
  rw [a.rel.stack, hs] at hop bound
  simp only [List.map_cons] at bound
  simp only [List.map_cons, if_neg bound, charge, ho, hl, a.rel.memory.read] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · rename_i hg
    refine .inr ⟨_, _, hop, ?_, rfl, rfl, rfl, rfl⟩
    simp only [GasConstants.Gzero, Sat256.subNat_zero, Sat256.subNat_toNat]
    exact Nat.sub_add_cancel (Nat.le_of_not_lt hg)

theorem revert_sim (a : AtStep (suffix := suffix) cd code m s .revert t) :
    Sim (suffix := suffix) code s (Opcode.revert.gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  rw [Machine.exec] at he
  split at he <;> try contradiction
  rename_i off len tail hs
  cases he
  have bound : ¬ s.machineState.stack.length - 2 + 0 > 1024 := by
    rw [a.rel.stack, List.length_map]
    have := a.rel.ranged.stack_len
    omega
  have wr := a.rel.ranged.stack_lt
  rw [hs] at wr
  have ho := UInt256.toNat_ofNat_of_lt wr.head
  have hl := UInt256.toNat_ofNat_of_lt wr.tail.head
  have charge : memoryExpansionCost s .REVERT = expansion m.world.activeWords off len := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', a.rel.stack, hs, ho, hl,
          expansion_eq _ wr.head wr.tail.head]
    rw [a.rel.active]
  have hop := step_revert s a.decoded
  rw [hs, Opcode.gasBound]
  rw [a.rel.stack, hs] at hop bound
  simp only [List.map_cons] at bound
  simp only [List.map_cons, if_neg bound, charge, ho, hl, a.rel.memory.read] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · rename_i hg
    refine .inr ⟨_, _, hop, ?_, rfl, rfl, rfl, rfl⟩
    simp only [GasConstants.Gzero, Sat256.subNat_zero, Sat256.subNat_toNat]
    exact Nat.sub_add_cancel (Nat.le_of_not_lt hg)

theorem mload_sim (a : AtStep (suffix := suffix) cd code m s .mload t) :
    Sim (suffix := suffix) code s (Opcode.mload.gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  rw [Machine.exec] at he
  split at he <;> try contradiction
  rename_i off tail hs
  cases he
  have bound : ¬ s.machineState.stack.length - 1 + 1 > 1024 := by
    rw [a.rel.stack, List.length_map]
    have := a.rel.ranged.stack_len
    omega
  have wr := a.rel.ranged.stack_lt
  rw [hs] at wr
  have ho := UInt256.toNat_ofNat_of_lt wr.head
  have hl : 32 < wordMod := by decide
  have charge : memoryExpansionCost s .MLOAD = expansion m.world.activeWords off 32 := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', a.rel.stack, hs, ho,
          expansion_eq _ wr.head hl]
    rw [a.rel.active]
  have hop := step_mload s a.decoded
  rw [hs, Opcode.gasBound]
  rw [a.rel.stack, hs] at hop bound
  simp only [List.map_cons] at bound
  simp only [List.map_cons, if_neg bound, charge, Sat256.subNat_toNat, GasConstants.Gverylow, ho, a.rel.memory.load] at hop
  split at hop
  · exact .inl ⟨by omega, hop⟩
  · split at hop
    · exact .inl ⟨by omega, hop⟩
    · refine .inr ⟨_, _, hop, ?_, rfl, rfl, rfl, rfl, by omega, a.ranged, a.rel.code_eq, a.advance rfl,
                    rfl, a.rel.memory, ?_⟩
      · simp only [Sat256.subNat_toNat]
        omega
      · exact (highWater _ wr.head hl).trans (congrArg (fun n => maxNat n _) a.rel.active)

theorem mstore_sim (a : AtStep (suffix := suffix) cd code m s .mstore t) :
    Sim (suffix := suffix) code s (Opcode.mstore.gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  rw [Machine.exec] at he
  split at he <;> try contradiction
  rename_i off val tail hs
  cases he
  have bound : ¬ s.machineState.stack.length - 2 + 0 > 1024 := by
    rw [a.rel.stack, List.length_map]
    have := a.rel.ranged.stack_len
    omega
  have wr := a.rel.ranged.stack_lt
  rw [hs] at wr
  have ho := UInt256.toNat_ofNat_of_lt wr.head
  have hl : 32 < wordMod := by decide
  have charge : memoryExpansionCost s .MSTORE = expansion m.world.activeWords off 32 := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', a.rel.stack, hs, ho,
          expansion_eq _ wr.head hl]
    rw [a.rel.active]
  have hop := step_mstore s a.decoded
  rw [hs, Opcode.gasBound]
  rw [a.rel.stack, hs] at hop bound
  simp only [List.map_cons] at bound
  simp only [List.map_cons, if_neg bound, charge, Sat256.subNat_toNat, GasConstants.Gverylow, ho] at hop
  split at hop
  · exact .inl ⟨by omega, hop⟩
  · split at hop
    · exact .inl ⟨by omega, hop⟩
    · refine .inr ⟨_, _, hop, ?_, rfl, rfl, rfl, rfl, by omega, a.ranged, a.rel.code_eq, a.advance rfl,
                    rfl, ?_, ?_⟩
      · simp only [Sat256.subNat_toNat]
        omega
      · have h := a.rel.memory.store off (UInt256.ofNat val)
        rw [UInt256.toNat_ofNat_of_lt wr.tail.head] at h
        exact h
      · exact (highWater _ wr.head hl).trans (congrArg (fun n => maxNat n _) a.rel.active)

end EvmBridge
