import EvmBridge.MemoryStep
import EvmBridge.FullState
import EvmBridge.Arithmetic

/-! CODECOPY writes a zero-padded slice. The finite oracle memory may omit any
trailing zeros, including a write wholly past the end of both arrays. -/

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

private theorem atPad (a : ByteArray) (n i : Nat) :
    (a ++ ByteArray.zeroes n).data[i]?.getD 0 = a.data[i]?.getD 0 := by
  rw [ByteArray.data_append]
  by_cases h : i < a.data.size
  · rw [Array.getElem?_append_left h]
  · rw [Array.getElem?_append_right (Nat.le_of_not_lt h), Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp only [ByteArray.zeroes, Array.getElem?_replicate]
    split <;> rfl

private theorem atCopy (a b : ByteArray) (src dst n i : Nat)
    (fit : n ≤ a.size - src) (loc : dst ≤ b.size) :
    (a.copySlice src b dst n).data[i]?.getD 0 =
      if dst ≤ i ∧ i < dst + n then a.data[src + (i-dst)]?.getD 0 else b.data[i]?.getD 0 := by
  change ((b.data.extract 0 dst ++ a.data.extract src (src+n)) ++
    b.data.extract (dst + min n (a.data.size - src)) b.data.size)[i]?.getD 0 = _
  have hp : (b.data.extract 0 dst).size = dst := by simp [loc]
  have hs : (b.data.extract 0 dst ++ a.data.extract src (src+n)).size =
      dst + n := by rw [Array.size_append, hp, Array.size_extract,ByteArray.size_data]; omega
  by_cases h : i < dst
  · rw [Array.getElem?_append_left (by omega), Array.getElem?_append_left (by omega),
        Array.getElem?_extract, if_pos (by rw [ByteArray.size_data]; omega), Nat.zero_add,
        if_neg (by omega)]
  by_cases e : i < dst + n
  · rw [Array.getElem?_append_left (by omega), Array.getElem?_append_right (by omega),
        hp, Array.getElem?_extract, if_pos (by rw [ByteArray.size_data]; omega), if_pos (by omega)]
  rw [Array.getElem?_append_right (by omega), hs, ByteArray.size_data, Nat.min_eq_left fit,
      Array.getElem?_extract, Nat.add_sub_cancel' (by omega : dst+n ≤ i), if_neg (by omega : ¬ (dst ≤ i ∧ i < dst + n))]
  split
  · rfl
  · rw [Array.getElem?_eq_none (by omega)]

private theorem atWrite (a b : ByteArray) (src dst n i : Nat) :
    (a.write src b dst n).data[i]?.getD 0 =
      if dst ≤ i ∧ i < dst + n then a.data[src + (i-dst)]?.getD 0 else b.data[i]?.getD 0 := by
  unfold ByteArray.write
  split
  · rw [if_neg (by omega)]
  split
  · rw [atCopy _ _ _ _ _ _ (by simp [ByteArray_zeroes_size]) (by omega)]
    rw [Array.getElem?_eq_none (xs := a.data) (by rw [ByteArray.size_data]; omega)]
    have zero (n j : Nat) : (ByteArray.zeroes n).data[j]?.getD 0 = 0 := by
      simp only [ByteArray.zeroes,Array.getElem?_replicate]; split <;> rfl
    rw [zero]
    split_ifs <;> first | rfl | omega | rw [Array.getElem?_eq_none (by rw [ByteArray.size_data]; omega)]
  · dsimp only
    rw [atCopy _ _ _ _ _ _ (by simp [ByteArray_zeroes_size]; omega) (by simp [ByteArray_zeroes_size]; omega)]
    rw [atPad, atPad]
    split_ifs <;> try rfl
    all_goals
      have hmn : min n (a.size - src) = n ∨ min n (a.size - src) = a.size - src := by omega
      have hdst : min b.size (dst+n) ≤ dst + min n (a.size - src) + (min b.size (dst+n) - (dst + min n (a.size - src))) := by omega
      rw [Array.getElem?_eq_none (xs := a.data) (by rw [ByteArray.size_data]; omega),
        Array.getElem?_eq_none (xs := b.data) (by rw [ByteArray.size_data]; omega)]

theorem MemRel.codeCopy {m : Sonatina.Memory} {a b : ByteArray} {cd : CallData}
    {code : List Opcode} (h : MemRel m b) (bytes : a.data.toList = encode (resolveCode cd code) ++ cd.codeTail)
    (src dst n : Nat) :
    MemRel (memWriteBytes m dst (codeSlice cd code src n)) (a.write src b dst n) := by
  intro i
  rw [atWrite, h]
  unfold codeSlice memReadBytes memWriteBytes
  rw [nth?_eq_getElem?]
  by_cases start : dst ≤ i
  · rw [if_pos start]
    by_cases stop : i < dst + n
    · rw [if_pos ⟨start, stop⟩, List.getElem?_eq_getElem (by simp; omega),
          List.getElem_map, List.getElem_range', Nat.one_mul]
      simp only [nthD,nth?_eq_getElem?, ← bytes,Array.getElem?_toList]
      cases a.data[src + (i-dst)]? <;> rfl
    · rw [if_neg (by omega),List.getElem?_eq_none (by simp; omega)]
  · rw [if_neg start,if_neg (by omega)]
variable {suffix : Sonatina.Bytes} {cd : CallData} {code : List Opcode} {m : Machine} {s : State} {t : Sonatina.Step}

theorem codesize_sim (a : AtStep (suffix := suffix) cd code m s .codesize t) (env : EnvRel cd s.executionEnv suffix) :
    Sim (suffix := suffix) code s 2 t := by
  have he := a.exec
  rw [Machine.exec] at he
  cases he
  refine stackSim a rfl (by decide) rfl ?_
  intro bound
  have size : s.executionEnv.code.size = (encode code).length + cd.codeTail.length := by
    have h := congrArg List.length (image_data code suffix)
    rw [List.length_append, Array.length_toList, ByteArray.size_data] at h
    rw [a.rel.code_eq,env.2.2.2.2.tail,h]
  rw [step_codesize s a.decoded, a.rel.stack,List.length_map,Nat.sub_zero,
      if_neg (Nat.not_lt.mpr (show m.stack.length + 1 ≤ 1024 from bound)), size]
  unfold stackResult
  simp only [List.map_cons, ofNat_wrap256]
  rfl

theorem codecopy_sim (a : AtStep (suffix := suffix) cd code m s .codecopy t) (env : EnvRel cd s.executionEnv suffix) :
    Sim (suffix := suffix) code s (Opcode.codecopy.gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  rw [Machine.exec] at he
  split at he <;> try contradiction
  rename_i off src n tail hs
  cases he
  have bound : ¬ s.machineState.stack.length - 3 + 0 > 1024 := by
    rw [a.rel.stack, List.length_map]
    have := a.rel.ranged.stack_len
    omega
  have wr := a.rel.ranged.stack_lt
  rw [hs] at wr
  have ho := UInt256.toNat_ofNat_of_lt wr.head
  have hl := wr.tail.tail.head
  have hs1 := UInt256.toNat_ofNat_of_lt wr.tail.head
  have hs2 := UInt256.toNat_ofNat_of_lt hl
  have charge : memoryExpansionCost s .CODECOPY = expansion m.world.activeWords off n := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', a.rel.stack, hs, ho, hs2,
          expansion_eq _ wr.head hl]
    rw [a.rel.active]
  have hop := step_codecopy s a.decoded
  rw [hs, Opcode.gasBound]
  rw [a.rel.stack, hs] at hop bound
  simp only [List.map_cons] at bound
  simp only [List.map_cons, if_neg bound, charge, Sat256.subNat_toNat, GasConstants.Gverylow, GasConstants.Gcopy, ho, hs1, hs2] at hop
  split at hop
  · exact .inl ⟨by omega, hop⟩
  · split at hop
    · exact .inl ⟨by omega, hop⟩
    · refine .inr ⟨_, _, hop, ?_, rfl, rfl, rfl, rfl, by omega, a.ranged, a.rel.code_eq, a.advance rfl,
                    rfl, ?_, ?_⟩
      · simp only [Sat256.subNat_toNat]
        omega
      · exact a.rel.memory.codeCopy (a := s.executionEnv.code) (by rw [encode_resolveCode_zero env.2.2.2.2.imm, a.rel.code_eq, env.2.2.2.2.tail, image_data]) src off n
      · exact (highWater _ wr.head hl).trans (congrArg (fun n => maxNat n _) a.rel.active)

end EvmBridge
