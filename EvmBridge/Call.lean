import EvmBridge.Arithmetic
import EvmBridge.FullState
import EvmBridge.Code

/-! Inputs from the current call frame, including unaligned and partially
out-of-range reads from the byte string. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

private theorem readBytes_data (arr : ByteArray) (off n : Nat) :
    (arr.readBytes off n).data.toList =
      let xs := (arr.data.toList.drop off).take n
      xs ++ List.replicate (n - xs.length) 0 := by
  have copy : (arr.copySlice off ByteArray.empty 0 n).data.toList =
      (arr.data.toList.drop off).take n := by
    have h : arr.extract off (off+n) = arr.copySlice off ByteArray.empty 0 n := by
      rw [ByteArray.extract, Nat.add_sub_cancel_left]
    rw [← h, ByteArray.data_extract, Array.toList_extract, List.extract, Nat.add_sub_cancel_left]
  unfold ByteArray.readBytes
  simp only [ByteArray.data_append, Array.toList_append, ByteArray.zeroes,
    Array.toList_replicate, ← ByteArray.size_data, ← Array.length_toList]
  split
  · rw [copy]
  · rw [toList_data]

private theorem read_padded (n : Nat) (xs : List UInt8) :
    let ys := xs.take n ++ List.replicate (n - (xs.take n).length) 0
    readBE ys.length ys = readBE n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil =>
      have empty : readBE n [] = 0 := by cases n <;> rfl
      simpa [List.replicate_succ, readBE, empty] using ih []
    | cons x xs =>
      have len : (xs.take n ++ List.replicate (n - (xs.take n).length) (0 : UInt8)).length = n := by
        rw [List.length_append, List.length_replicate, Nat.add_sub_of_le (List.length_take_le ..)]
      simp only [List.take_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub,
        List.cons_append, readBE, len]
      apply congrArg (Nat.add _)
      simpa only [len] using ih xs

theorem calldata_word {suffix : Sonatina.Bytes} (cd : CallData) (I : ExecutionEnv) (henv : EnvRel cd I suffix) (off : Nat) :
    uInt256OfByteArray (I.calldata.readBytes off 32) = UInt256.ofNat (wrap256 (cd.word off)) := by
  rw [uInt256OfByteArray, fromBytes_readBE, readBytes_data, henv.2.2.1, ofNat_wrap256]
  exact congrArg UInt256.ofNat (read_padded 32 (cd.bytes.drop off))

variable {suffix : Sonatina.Bytes} {cd : CallData} {code : List Opcode} {m : Machine} {s : State} {t : Sonatina.Step}

/-- Frame reads are stack-only transitions with a fixed charge. -/
theorem call_sim {op : PlainOp} (a : AtStep (suffix := suffix) cd code m s (.plain op) t)
    (henv : EnvRel cd s.executionEnv suffix)
    (h : op = .caller ∨ op = .callvalue ∨ op = .calldatasize ∨ op = .calldataload) :
    Sim (suffix := suffix) code s ((Opcode.plain op).gasBound m.world.activeWords m.stack) t := by
  have he := a.exec
  change (op.eval cd m.stack).map m.advance = some t at he
  obtain ⟨xs, hx, ht⟩ := Option.map_eq_some_iff.mp he
  refine stackSim a rfl (by change 0 < op.gas; cases op <;> decide) ht.symm ?_
  intro bound
  rcases h with rfl | rfl | rfl | rfl
  · cases hx
    rw [step_caller s a.decoded, a.rel.stack, List.length_map, Nat.sub_zero,
      if_neg (Nat.not_lt.mpr (show m.stack.length + 1 ≤ 1024 from bound)), ← henv.1]
    rfl
  · cases hx
    have val : s.executionEnv.weiValue = UInt256.ofNat (wrap256 cd.callvalue) :=
      congrArg UInt256.mk (Fin.ext (henv.2.1.symm.trans (wrap256_idempotent _).symm))
    rw [step_callvalue s a.decoded, a.rel.stack, List.length_map, Nat.sub_zero,
      if_neg (Nat.not_lt.mpr (show m.stack.length + 1 ≤ 1024 from bound)), val]
    rfl
  · cases hx
    have size : s.executionEnv.calldata.size = cd.size := by
      rw [henv.2.2.1, ← ByteArray.size_data]
      exact List.size_toArray
    rw [step_calldatasize s a.decoded, a.rel.stack, List.length_map, Nat.sub_zero,
      if_neg (Nat.not_lt.mpr (show m.stack.length + 1 ≤ 1024 from bound)), size]
    unfold stackResult
    simp only [List.map_cons, ofNat_wrap256]
    rfl
  · cases hm : m.stack with
    | nil => rw [hm] at hx; cases hx
    | cons off tail =>
      rw [hm] at hx
      cases hx
      have lt := a.rel.ranged.stack_lt
      rw [hm] at lt
      have norm : (UInt256.ofNat off).toNat = off := wrap256_of_lt lt.head
      rw [step_calldataload s a.decoded, a.rel.stack, hm]
      simp only [List.map_cons, List.length_cons, List.length_map, Nat.succ_sub_succ_eq_sub,
        Nat.sub_zero, norm, calldata_word cd s.executionEnv henv]
      erw [if_neg (Nat.not_lt.mpr bound)]
      rfl

/-- All non-core pure reads come directly from the single ambient frame. -/
theorem ambient_sim {op : PlainOp} (a : AtStep (suffix := suffix) cd code m s (.plain op) t)
    (henv : EnvRel cd s.executionEnv suffix) (external : ¬ B1 (.plain op)) :
    Sim (suffix := suffix) code s ((Opcode.plain op).gasBound m.world.activeWords m.stack) t := by
  by_cases b : op = .caller ∨ op = .callvalue ∨ op = .calldatasize ∨ op = .calldataload
  · exact call_sim a henv b
  have he := a.exec
  change (op.eval cd m.stack).map m.advance = some t at he
  obtain ⟨xs, hx, ht⟩ := Option.map_eq_some_iff.mp he
  refine stackSim a rfl (by change 0 < op.gas; cases op <;> decide) ht.symm ?_
  intro bound
  obtain ⟨haddress, horigin, hgasprice, hcoinbase, htimestamp, hnumber, hprevrandao, hgaslimit, hchainid, hbasefee, _⟩ := henv.2.2.2.2
  have rand : UInt256.ofNat s.executionEnv.header.prevRandao.toNat =
      s.executionEnv.header.prevRandao :=
    congrArg UInt256.mk (Fin.ext (wrap256_of_lt s.executionEnv.header.prevRandao.val.isLt))
  cases op <;> try exact False.elim (external True.intro)
  all_goals try solve | simp at b
  all_goals
    cases hx
    dsimp only
    have hd := a.decoded
    first
    | rw [step_address s hd, haddress]
    | rw [step_origin s hd, horigin]
    | rw [step_gasprice s hd, hgasprice]
    | rw [step_coinbase s hd, hcoinbase]
    | rw [step_timestamp s hd, htimestamp]
    | rw [step_number s hd, hnumber]
    | rw [step_prevrandao s hd, hprevrandao]
    | rw [step_gaslimit s hd, hgaslimit]
    | rw [step_chainid s hd, hchainid]
    | rw [step_basefee s hd, hbasefee]
    rw [a.rel.stack, List.length_map, Nat.sub_zero,
      if_neg (Nat.not_lt.mpr (show m.stack.length + 1 ≤ 1024 from bound))]
    unfold stackResult
    simp only [List.map_cons, ofNat_wrap256]
    first | rfl | rw [rand]; rfl

end EvmBridge
