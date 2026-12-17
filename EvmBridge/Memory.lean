import EvmBridge.State
import EvmBridge.Code

/-! The two memories agree on arbitrary byte slices, including unaligned
reads, zero extension and gaps created by a distant word store. -/

namespace EvmBridge
open Sonatina Ethereum

private theorem pad_get (a : ByteArray) (n i : Nat) :
    (a ++ ByteArray.zeroes n).data[i]?.getD 0 = a.data[i]?.getD 0 := by
  rw [ByteArray.data_append]
  by_cases h : i < a.data.size
  · rw [Array.getElem?_append_left h]
  · rw [Array.getElem?_append_right (Nat.le_of_not_lt h), Array.getElem?_eq_none (Nat.le_of_not_lt h)]
    simp only [ByteArray.zeroes, Array.getElem?_replicate]
    split <;> rfl

theorem MemRel.read {m : Memory} {a : ByteArray} (h : MemRel m a) (off len : Nat) :
    a.readWithPadding off len = ⟨(memReadBytes m off len).toArray⟩ := by
  let b := a.readWithoutPadding off len
  have hb : b.size ≤ len := by
    unfold b ByteArray.readWithoutPadding
    split
    · simp
    · rw [ByteArray.size_extract]; omega
  change b ++ ByteArray.zeroes (len - b.size) = _
  apply ByteArray.ext
  apply Array.ext
  · simp [ByteArray_zeroes_size, memReadBytes, Nat.add_sub_of_le hb]
  intro i hi hi'
  have il : i < len := by simpa [memReadBytes] using hi'
  have eq := pad_get b (len - b.size) i
  rw [Array.getElem?_eq_getElem hi] at eq
  change _[i] = _ at eq
  rw [eq]
  simp only [memReadBytes, List.getElem_toArray, List.getElem_map, List.getElem_range', Nat.one_mul]
  rw [← h]
  unfold b ByteArray.readWithoutPadding
  split
  · rw [Array.getElem?_eq_none (xs := a.data) (by rw [ByteArray.size_data]; omega)]
    simp
  · rw [ByteArray.data_extract, Array.getElem?_extract]
    split
    · rfl
    · rw [Array.getElem?_eq_none (xs := a.data) (by rw [ByteArray.size_data] at *; omega)]

private theorem beBytes_eq (n v : Nat) (h : v < 256 ^ n) (acc : List UInt8) :
    beBytesAux n v acc = List.replicate (n - (toBytes' v).length) 0 ++
      (toBytes' v).reverse ++ acc := by
  induction n generalizing v acc with
  | zero =>
    have : v = 0 := by simpa using h
    subst v
    simp [beBytesAux, toBytes']
  | succ n ih =>
    rw [beBytesAux, ih _ (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [Nat.pow_succ] using h)]
    cases v with
    | zero => simp [toBytes', List.replicate_succ']
    | succ v =>
      rw [toBytes'.eq_2]
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append]
      congr 3
      apply UInt8.toNat_inj.mp
      simp; rfl

theorem word_bytes (v : UInt256) :
    v.toByteArray = ⟨(beBytes 32 v.toNat).toArray⟩ := by
  apply ByteArray.ext
  have h : v.toNat < 256 ^ 32 := v.val.isLt
  rw [beBytes, beBytes_eq _ _ h]
  simp [UInt256.toByteArray, BE, toBytesBigEndian, ByteArray.zeroes]

private theorem write_full (m src : ByteArray) (off : Nat) (h : src.size = 32) :
    src.write 0 m off 32 =
      src.copySlice 0 (m ++ ByteArray.zeroes (off - m.size)) off 32 := by
  simp [ByteArray.write, h, show min m.size (off + 32) - (off + 32) = 0 by omega]
  rw [show ByteArray.zeroes 0 = ByteArray.empty by rfl, ByteArray.append_empty]

private theorem MemRel.copy {m : Memory} {a : ByteArray} (h : MemRel m a) (off : Nat)
    (data : Bytes) (hd : data.length = 32) (hoff : off ≤ a.size) :
    MemRel (memWriteBytes m off data) ((ByteArray.mk data.toArray).copySlice 0 a off 32) := by
  intro i
  change ((a.data.extract 0 off ++ data.toArray.extract 0 (0+32)) ++
    a.data.extract (off + min 32 (data.toArray.size - 0)) a.data.size)[i]?.getD 0 = _
  have hp : (a.data.extract 0 off).size = off := by simp [hoff]
  have hs : (a.data.extract 0 off ++ data.toArray.extract 0 (0+32)).size =
      off + 32 := by rw [Array.size_append, hp]; simp [hd]
  unfold memWriteBytes
  by_cases h1 : off ≤ i
  · rw [if_pos h1, nth?_eq_getElem?]
    by_cases h2 : i < off + 32
    · rw [Array.getElem?_append_left (by omega), Array.getElem?_append_right (by omega),
          hp, Array.getElem?_extract, if_pos (by simp [hd]; omega)]
      simp only [Nat.zero_add, List.getElem?_toArray]
      rw [List.getElem?_eq_getElem (by omega)]
      rfl
    · rw [Array.getElem?_append_right (by omega), hs, List.getElem?_eq_none (by omega)]
      simp only [List.size_toArray, hd, Nat.sub_zero, Nat.min_self, Array.getElem?_extract,
        Nat.add_sub_cancel' (by omega : off + 32 ≤ i)]
      split
      · exact h i
      · rw [← h i, Array.getElem?_eq_none (by omega)]
  · rw [if_neg h1, Array.getElem?_append_left (by omega), Array.getElem?_append_left (by omega),
        Array.getElem?_extract, if_pos (by rw [ByteArray.size_data]; omega), Nat.zero_add, h]

theorem MemRel.store {m : Memory} {a : ByteArray} (h : MemRel m a) (off : Nat)
    (v : UInt256) :
    MemRel (memWriteWord m off v.toNat) (v.toByteArray.write 0 a off 32) := by
  rw [word_bytes, write_full a ⟨(beBytes 32 v.toNat).toArray⟩ off (by change (beBytes 32 v.toNat).toArray.size = 32; simp [length_beBytes])]
  refine MemRel.copy (a := a ++ ByteArray.zeroes (off - a.size)) ?_ off _ (length_beBytes 32 v.toNat) (by simp [ByteArray_zeroes_size]; omega)
  intro i
  rw [pad_get, h]

private theorem read_zero {m : Memory} {a : ByteArray} (h : MemRel m a) {off : Nat}
    (hout : a.size ≤ off) (len : Nat) :
    readBE len (memReadBytes m off len) = 0 := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    have zero : m off = 0 := by
      rw [← h, Array.getElem?_eq_none (by rw [ByteArray.size_data]; exact hout)]
      rfl
    change readBE (n+1) (m off :: memReadBytes m (off + 1) n) = 0
    rw [readBE, zero, ih (by omega)]
    simp

theorem MemRel.load {m : Memory} {a : ByteArray} (h : MemRel m a) (off : Nat) :
    (if off ≥ a.size then (⟨0⟩ : UInt256)
     else UInt256.ofNat (fromByteArrayBigEndian (a.readWithPadding off 32))) =
      UInt256.ofNat (memReadWord m off) := by
  split
  · rw [memReadWord, read_zero h (by assumption)]
    rfl
  · rw [h.read, fromByteArray_readBE]
    simp [memReadWord, memReadBytes]

end EvmBridge
