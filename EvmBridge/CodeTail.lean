import EvmBridge.CodeCopy

/-! Constructor images carry arbitrary bytes after the executable prefix. A
suffix may add jump destinations but cannot invalidate a prefix destination. -/
namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM
open private EvmBridge.get?_head EvmBridge.pushBytes EvmBridge.parse_byte from EvmBridge.Code

theorem decode_offset_tail {code : List Opcode} {i : Nat} {o : Opcode}
    {arr : ByteArray} {tail : List UInt8}
    (bytes : arr.data.toList = encode code ++ tail)
    (len : (encode code).length < wordMod) (atPC : nth? code i = some o) :
    decode arr (UInt256.ofNat (offset code i)) = some (instruction o) := by
  have fit : offset code i ≤ (encode code).length := by
    rw [length_encode]
    exact (Nat.le_add_right _ _).trans (offset_add_size_le code i o atPC)
  have suffix := drop_offset_encode code i o atPC
  have split := List.drop_append_of_le_length (l₂ := tail) fit
  rw [← bytes, suffix, Opcode.bytes, List.cons_append, List.cons_append, List.append_assoc] at split
  have arg : uInt256OfByteArray (arr.extract' (offset code i).succ ((offset code i).succ + o.width)) =
      UInt256.ofNat (o.value % 256 ^ o.width) := by
    rw [uInt256OfByteArray, extract'_data, ← List.tail_drop, split, List.tail_cons,
        fromBytes_readBE, EvmBridge.pushBytes _ o.width
          (by rw [List.length_append, length_beBytes]; exact Nat.le_add_right _ _),
        readBE_beBytes_append]
  unfold decode
  rw [UInt256.toNat_ofNat_of_lt (fit.trans_lt len), EvmBridge.get?_head, split, List.head?_cons]
  simp only [bind, Option.bind, EvmBridge.parse_byte, argWidth_operation, arg]
  cases o <;> rfl

private theorem retain (arr : ByteArray) (pc : Nat) (acc : Array UInt256) (addr : UInt256)
    (h : addr ∈ acc) : addr ∈ D_J_aux arr pc acc := by
  induction pc, acc using D_J_aux.induct arr with
  | case1 _ _ eq => rw [D_J_aux.eq_def, eq]; exact h
  | case2 pc acc op eq ih =>
    rw [D_J_aux.eq_def, eq]
    apply ih
    split
    · exact Array.mem_push.mpr (.inl h)
    · exact h

private theorem dest_tail (arr : ByteArray) (pc : Nat) (acc : Array UInt256)
    (code : List Opcode) {tail : List UInt8} (i : Nat)
    (suffix : arr.data.toList.drop pc = encode code ++ tail)
    (hd : nth? code i = some .jumpdest) :
    UInt256.ofNat (pc + offset code i) ∈ D_J_aux arr pc acc := by
  induction code generalizing pc acc i with
  | nil => cases hd
  | cons o code ih =>
    rw [encode_cons, List.append_assoc] at suffix
    have fetch : (arr.get? pc >>= parseInstr) = some (operation o) := by
      rw [EvmBridge.get?_head, suffix, Opcode.bytes, List.cons_append, List.head?_cons]
      exact EvmBridge.parse_byte o
    have next : N pc (operation o) = pc + o.size := by
      rw [N, argWidth_operation, Opcode.size, Nat.add_right_comm pc, Nat.add_assoc]
    rw [D_J_aux.eq_def, fetch]
    dsimp only
    cases i with
    | zero =>
      have h : o = .jumpdest := Option.some.inj hd
      subst o
      apply retain
      exact Array.mem_push.mpr (.inr rfl)
    | succ i =>
      rw [next, offset_cons_succ, ← Nat.add_assoc]
      apply ih _ _ i _ hd
      rw [← List.drop_drop, suffix, ← o.length_bytes, List.drop_left]

theorem jump_mem_tail {arr : ByteArray} {code : List Opcode} {tail : List UInt8} {a i : Nat}
    (bytes : arr.data.toList = encode code ++ tail)
    (dest : jumpTarget code a = some i) :
    UInt256.ofNat a ∈ D_J arr 0 := by
  obtain ⟨off, hd⟩ := jumpTarget_spec dest
  have mem := dest_tail arr 0 #[] code i bytes hd
  rw [Nat.zero_add, off] at mem
  exact mem

/-- A paid step on an image containing a runtime template and constructor
arguments. The stack, memory and expansion are related pointwise. -/
def ImageStep (s : State) (gas : Nat) (stack : List UInt256)
    (memory : Sonatina.Memory) (active : Nat) : Prop :=
  (s.machineState.gasAvailable.toNat < gas ∧
    Xstep (D_J s.executionEnv.code 0) s = .error .OutOfGass) ∨
  ∃ t, Xstep (D_J s.executionEnv.code 0) s = .ok (t, none) ∧
    t.machineState.gasAvailable.toNat + gas = s.machineState.gasAvailable.toNat ∧
    t.accountMap = s.accountMap ∧ t.executionEnv = s.executionEnv ∧ t.substate = s.substate ∧
    t.machineState.pc = s.machineState.pc + ⟨1⟩ ∧ t.machineState.stack = stack ∧
    MemRel memory t.machineState.memory ∧ t.machineState.activeWords.toNat = active

variable {cd : CallData} {code : List Opcode} {i : Nat} {s : State} {mem : Sonatina.Memory}

/-- The executable prefix and PC identify the instruction independently of
the bytes appended by the deployer. -/
def ImagePC (cd : CallData) (code : List Opcode) (s : State) (i : Nat) (op : Opcode) : Prop :=
  s.executionEnv.code.data.toList = encode code ++ cd.codeTail ∧
  (encode code).length < wordMod ∧ nth? code i = some op ∧
  s.machineState.pc = UInt256.ofNat (offset code i)

theorem codesize_tail
    (imagePC : ImagePC cd code s i .codesize)
    (room : s.machineState.stack.length + 1 ≤ 1024)
    (mr : MemRel mem s.machineState.memory) :
    ImageStep s 2
      (UInt256.ofNat (wrap256 ((encode code).length + cd.codeTail.length)) :: s.machineState.stack)
      mem s.machineState.activeWords.toNat := by
  obtain ⟨bytes,len,atPC,pc⟩ := imagePC
  have hd := decode_offset_tail bytes len atPC
  rw [← pc] at hd
  have hop := step_codesize s hd
  simp only [Nat.sub_zero, if_neg (Nat.not_lt.mpr room), GasConstants.Gbase] at hop
  split at hop
  · exact .inl ⟨by assumption, hop⟩
  · refine .inr ⟨_, hop, ?_, rfl, rfl, rfl, rfl, ?_, mr, rfl⟩
    · simp only [Sat256.subNat_toNat]
      omega
    · have h := congrArg List.length bytes
      rw [List.length_append, Array.length_toList, ByteArray.size_data] at h
      rw [ofNat_wrap256, ← h]

theorem codecopy_tail (imm : cd.imm = fun _ => 0) {off src n : Nat} {xs : List UInt256}
    (imagePC : ImagePC cd code s i .codecopy)
    (words : off < wordMod ∧ src < wordMod ∧ n < wordMod)
    (stack : s.machineState.stack = UInt256.ofNat off :: UInt256.ofNat src :: UInt256.ofNat n :: xs)
    (room : xs.length ≤ 1024) (mr : MemRel mem s.machineState.memory) :
    ImageStep s (Opcode.codecopy.gasBound s.machineState.activeWords.toNat [off,src,n]) xs
      (memWriteBytes mem off (codeSlice cd code src n))
      (maxNat s.machineState.activeWords.toNat (memWords off n)) := by
  obtain ⟨bytes,len,atPC,pc⟩ := imagePC
  have hd := decode_offset_tail bytes len atPC
  rw [← pc] at hd
  obtain ⟨ho,hs,hn⟩ := words
  have hop := step_codecopy s hd
  have charge : memoryExpansionCost s .CODECOPY = expansion s.machineState.activeWords.toNat off n := by
    simp [memoryExpansionCost, memoryExpansionCost.μᵢ', stack, UInt256.toNat_ofNat_of_lt ho,
          UInt256.toNat_ofNat_of_lt hn, expansion_eq _ ho hn]
  rw [Opcode.gasBound]
  simp only [stack, List.length_cons, Nat.add_zero,
      if_neg (show ¬ xs.length + 1 + 1 + 1 - 3 > 1024 by omega), charge, Sat256.subNat_toNat, GasConstants.Gverylow,
      GasConstants.Gcopy, UInt256.toNat_ofNat_of_lt ho, UInt256.toNat_ofNat_of_lt hs,
      UInt256.toNat_ofNat_of_lt hn] at hop
  split at hop
  · exact .inl ⟨by omega, hop⟩
  · split at hop
    · exact .inl ⟨by omega, hop⟩
    · refine .inr ⟨_, hop, ?_, rfl, rfl, rfl, rfl, rfl, mr.codeCopy (by rw [encode_resolveCode_zero imm]; exact bytes) src off n, highWater _ ho hn⟩
      simp only [Sat256.subNat_toNat]
      omega

end EvmBridge
