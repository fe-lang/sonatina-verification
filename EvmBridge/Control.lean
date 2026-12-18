import EvmBridge.State
import Ethereum.Theory.OpcodeLemmas

/-! Forward simulation for immediates, fall-through and dynamic jumps. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

variable {suffix : Sonatina.Bytes} {cd : CallData} {code : List Opcode} {m : Machine} {s : State} {t : Sonatina.Step}

private theorem push_nonzero (w : Fin 32) : pushOp w ≠ .PUSH0 := by
  revert w
  decide

theorem push_sim {w : Fin 32} {v : Nat} (a : AtStep (suffix := suffix) cd code m s (.push w v) t) :
    Sim (suffix := suffix) code s 3 t := by
  have he := a.exec
  rw [Machine.exec] at he
  cases he
  have hs := a.ranged.stack_len
  change (_ :: m.stack).length ≤ 1024 at hs
  have bound : ¬ s.machineState.stack.length - 0 + 1 > 1024 := by
    rw [a.rel.stack, List.length_map, Nat.sub_zero]
    exact Nat.not_lt.mpr hs
  have hop := step_push s (pushOp w) (UInt256.ofNat (v % 256 ^ (w.val + 1)))
    (w.val + 1) (push_nonzero w) a.decoded
  dsimp only at hop
  rw [if_neg bound] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · rename_i h
    refine .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt h), rfl, rfl, rfl, rfl, by decide,
      a.ranged, a.rel.code_eq, ?_, ?_, a.rel.memory, a.rel.active⟩
    · change s.machineState.pc + UInt256.ofNat (w.val+1+1) =
        UInt256.ofNat (offset code (m.pc + 1))
      rw [a.rel.pc, offset_succ _ _ _ a.atPC]
      exact word_add _ _
    · exact congrArg (List.cons _) a.rel.stack

theorem push0_sim (a : AtStep (suffix := suffix) cd code m s .push0 t) : Sim (suffix := suffix) code s 2 t := by
  have he := a.exec
  rw [Machine.exec] at he
  cases he
  have bound : ¬ s.machineState.stack.length - 0 + 1 > 1024 := by
    rw [a.rel.stack, List.length_map, Nat.sub_zero]
    exact Nat.not_lt.mpr a.ranged.stack_len
  have hop := step_push0 s a.decoded
  dsimp only at hop
  rw [if_neg bound] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · rename_i h
    exact .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt h), rfl, rfl, rfl, rfl, by decide,
      a.ranged, a.rel.code_eq, a.advance rfl, congrArg (List.cons _) a.rel.stack,
      a.rel.memory, a.rel.active⟩

theorem jumpdest_sim (a : AtStep (suffix := suffix) cd code m s .jumpdest t) : Sim (suffix := suffix) code s 1 t := by
  have he := a.exec
  rw [Machine.exec] at he
  cases he
  have bound : ¬ s.machineState.stack.length - 0 + 0 > 1024 := by
    rw [a.rel.stack, List.length_map, Nat.sub_zero]
    exact Nat.not_lt.mpr a.rel.ranged.stack_len
  have hop := step_jumpdest s a.decoded
  dsimp only at hop
  rw [if_neg bound] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · rename_i h
    exact .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt h), rfl, rfl, rfl, rfl, by decide,
      a.ranged, a.rel.code_eq, a.advance rfl, a.rel.stack, a.rel.memory, a.rel.active⟩

theorem symbol_sim {name : String} (a : AtStep (suffix := suffix) cd code m s (.pushSymbol name) t)
    (imm : cd.imm = fun _ => 0) : Sim (suffix := suffix) code s 3 t := by
  have he := a.exec
  rw [Machine.exec, imm] at he
  cases he
  have bound : ¬ s.machineState.stack.length - 0 + 1 > 1024 := by
    rw [a.rel.stack, List.length_map, Nat.sub_zero]
    exact Nat.not_lt.mpr a.ranged.stack_len
  have hop := step_push s .PUSH32 (UInt256.ofNat 0) 32 (by decide) a.decoded
  dsimp only at hop
  rw [if_neg bound] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · rename_i h
    refine .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt h), rfl, rfl, rfl, rfl, by decide,
      a.ranged, a.rel.code_eq, ?_, congrArg (List.cons _) a.rel.stack, a.rel.memory, a.rel.active⟩
    rw [a.rel.pc, offset_succ _ _ _ a.atPC]
    exact word_add _ 33

/-- Only the taken edge requires a valid destination. -/
def Destinations (code : List Opcode) (suffix : Sonatina.Bytes) : Prop :=
  ∀ {a k}, jumpTarget code a = some k → UInt256.ofNat a ∈ D_J (image code suffix) 0

theorem jump_sim (valid : Destinations code suffix) (a : AtStep (suffix := suffix) cd code m s .jump t) :
    Sim (suffix := suffix) code s 8 t := by
  obtain ⟨dest, tail, k, h, hj, rfl⟩ := Machine.jump_eq_some a.exec
  have good : (D_J s.executionEnv.code 0).contains (UInt256.ofNat dest) := by
    rw [a.rel.code_eq]; exact Array.contains_iff_mem.mpr (valid hj)
  have bound := a.rel.ranged.stack_len
  rw [h, List.length_cons] at bound
  have hop := step_jump s a.decoded
  simp only [a.rel.stack, h, List.map_cons, List.length_cons, List.length_map,
    good, not_true_eq_false, if_false] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · rename_i hg
    rw [if_neg (by omega)] at hop
    exact .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt hg), rfl, rfl, rfl, rfl, by decide,
      a.ranged, a.rel.code_eq, congrArg UInt256.ofNat (jumpTarget_spec hj).1.symm, rfl,
      a.rel.memory, a.rel.active⟩

theorem jumpi_sim (valid : Destinations code suffix) (a : AtStep (suffix := suffix) cd code m s .jumpi t) :
    Sim (suffix := suffix) code s 10 t := by
  obtain ⟨dest, flag, tail, h, branch⟩ := Machine.jumpi_eq_some a.exec
  have bound := a.rel.ranged.stack_len
  rw [h, List.length_cons, List.length_cons] at bound
  have hop := step_jumpi s a.decoded
  simp only [a.rel.stack, h, List.map_cons, List.length_cons, List.length_map] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · rename_i hg
    rcases branch with ⟨cond, rfl⟩ | ⟨cond, k, hj, rfl⟩
    · have zero : (UInt256.ofNat flag != ⟨0⟩) = false := by subst flag; rfl
      simp only [zero, Bool.false_eq_true, false_and, if_false] at hop
      rw [if_neg (by omega)] at hop
      exact .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt hg), rfl, rfl, rfl, rfl, by decide,
        a.ranged, a.rel.code_eq, a.advance rfl, rfl, a.rel.memory, a.rel.active⟩
    · have good : (D_J s.executionEnv.code 0).contains (UInt256.ofNat dest) := by
        rw [a.rel.code_eq]; exact Array.contains_iff_mem.mpr (valid hj)
      have lt := a.rel.ranged.stack_lt
      rw [h] at lt
      have nz : (UInt256.ofNat flag != ⟨0⟩) = true := by
        apply bne_iff_ne.mpr
        intro eq
        apply cond
        rw [← UInt256.toNat_ofNat_of_lt lt.tail.head, eq]
        rfl
      simp only [good, not_true_eq_false, and_false, if_false, nz, if_true] at hop
      rw [if_neg (by omega)] at hop
      exact .inr ⟨_, _, hop, Nat.sub_add_cancel (Nat.le_of_not_lt hg), rfl, rfl, rfl, rfl, by decide,
        a.ranged, a.rel.code_eq, congrArg UInt256.ofNat (jumpTarget_spec hj).1.symm, rfl,
        a.rel.memory, a.rel.active⟩

end EvmBridge
