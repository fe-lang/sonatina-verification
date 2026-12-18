import SteleBridge.Cells
import SteleBridge.Ingest
import SteleBridge.Decode
import EvmBridge.Scalar

/-! # Byte-aligned Solidity fields

EquiVM slices little-endian byte lists. The sequent reads the same fields
with SHR and AND, and replaces only their bits with AND, SHL and OR.
Persistent and transient locations use identical field arithmetic. -/

set_option autoImplicit false
namespace SteleBridge.Packed
open Sonatina Frontend.Stele Stele Ethereum Reasoning.Theory

abbrev Decl := Frontend.Stele.StorageDecl

def loc (d : Decl) (k : UInt256) : StorageLoc :=
  ⟨k,d.range.offset,d.range.size,d.range.fits,none,Elab.scalarName d.ty⟩

noncomputable def extract (s : Slice) (n : Nat) := (n >>> s.shift) &&& s.mask
def clearMask (s : Slice) := wordMod - 1 - (s.mask <<< s.shift)
noncomputable def merge (s : Slice) (old v : Nat) :=
  (old &&& clearMask s) ||| ((v &&& s.mask) <<< s.shift)

noncomputable def norm : Frontend.Stele.Ty → Nat → Nat
  | .uint256, n => n
  | .bool, n => if n = 0 then 0 else 1
  | .address, n => n % 2^160

noncomputable def get (d : Decl) (n : Nat) := norm d.ty (extract d.range n)

theorem fits (s : Slice) : s.shift + s.bits ≤ 256 := by
  have := s.fits
  unfold Slice.shift Slice.bits
  omega

theorem mask_lt (s : Slice) : s.mask < 2^s.bits := by
  have := Nat.two_pow_pos s.bits
  unfold Slice.mask
  omega

theorem maskWord (s : Slice) : s.mask < wordMod :=
  (mask_lt s).trans_le (Nat.pow_le_pow_right (by decide) (by have := fits s; omega))

theorem shifted (s : Slice) {n : Nat} (lt : n < 2^s.bits) :
    (n <<< s.shift) < wordMod := by
  rw [Nat.shiftLeft_eq]
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (Nat.two_pow_pos _))
  rw [← Nat.pow_add,Nat.add_comm]
  exact Nat.pow_le_pow_right (by decide) (fits s)

theorem clear_lt (s : Slice) : clearMask s < wordMod := by
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by decide)

theorem part_lt (s : Slice) (n : Nat) : (n &&& s.mask) <<< s.shift < wordMod :=
  shifted s (Nat.and_lt_two_pow _ (mask_lt s))

theorem merge_lt (s : Slice) (old v : Nat) : merge s old v < wordMod :=
  Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (clear_lt s)) (part_lt s v)

theorem extract_lt (s : Slice) (n : Nat) : extract s n < wordMod :=
  Nat.and_lt_two_pow _ (maskWord s)

theorem entire (s : Slice) (h : s.whole = true) : s = .full := by
  obtain ⟨o,n,b⟩ := s
  simp only [Slice.whole,Bool.and_eq_true,beq_iff_eq] at h
  obtain rfl : o = 0 := Fin.ext h.1
  obtain rfl : n = 32 := Fin.ext h.2
  rfl

theorem extract_full {n : Nat} (lt : n < wordMod) : extract .full n = n := by
  change ((n >>> 0) &&& (2^256 - 1)) = _
  rw [Nat.shiftRight_zero,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (show n < 2^256 from lt)]

private theorem merge_bit (s : Slice) (old v j : Nat) (lt : old < wordMod) :
    (merge s old v).testBit j =
      if j < s.shift then old.testBit j else
        if j - s.shift < s.bits then v.testBit (j - s.shift) else old.testBit j := by
  unfold merge clearMask wordMod
  rw [Nat.sub_sub, Nat.add_comm 1, Nat.testBit_or,Nat.testBit_and,
    Nat.testBit_two_pow_sub_succ (shifted s (mask_lt s)),Nat.testBit_shiftLeft,
    Nat.testBit_shiftLeft,Nat.testBit_and, Slice.mask,Nat.testBit_two_pow_sub_one]
  by_cases a : j < s.shift
  · simp [a,Nat.not_le.mpr a, show j < 256 by have := fits s; omega]
  have a' := Nat.le_of_not_lt a
  by_cases b : j - s.shift < s.bits
  · simp [a,a',b,show j < 256 by have := fits s; omega]
  by_cases small : j < 256
  · simp [a,a',b,small]
  have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lt
    (show wordMod ≤ 2^j from Nat.pow_le_pow_right (by decide) (by omega)))
  simp [a,b,z]

private theorem powBytes (n : Nat) : 256^n = 2^(8*n) := by rw [Nat.pow_mul]

private theorem byteTake (bs : List UInt8) (n : Nat) (h : n ≤ bs.length) :
    fromBytes' (bs.take n) = fromBytes' bs % 2^(8*n) := by
  have small := fromBytes'_le (bs := bs.take n)
  have len : (bs.take n).length = n := by simp [h]
  rw [len] at small
  conv => rhs; lhs; arg 1; rw [← List.take_append_drop n bs]
  rw [fromBytes'_append,len,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

private theorem readBytes (s : Slice) (v : UInt256) :
    fromBytes' ((EVM.Word.toBytesLEWithSizeProof v).val.extract
      s.offset.val (s.offset.val + s.size.val)) = extract s v.toNat := by
  rw [List.extract,Nat.add_sub_cancel_left,byteTake _ _ (by
    rw [List.length_drop,(EVM.Word.toBytesLEWithSizeProof v).property]; have := s.fits; omega),
    fromBytes'_drop_wordLE,powBytes,extract,Nat.shiftRight_eq_div_pow,
    Slice.mask,Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem writeBytes (s : Slice) (old v : UInt256) :
    fromBytes' ((EVM.Word.toBytesLEWithSizeProof old).val.take s.offset.val ++
      (EVM.Word.toBytesLEWithSizeProof v).val.take s.size.val ++
      (EVM.Word.toBytesLEWithSizeProof old).val.drop (s.offset.val + s.size.val)) =
      merge s old.toNat v.toNat := by
  rw [List.append_assoc,fromBytes'_append,fromBytes'_append,fromBytes'_take_wordLE,
    fromBytes'_take_wordLE,fromBytes'_drop_wordLE,List.length_take,List.length_take,
    (EVM.Word.toBytesLEWithSizeProof v).property,(EVM.Word.toBytesLEWithSizeProof old).property,
    min_eq_left (by omega),min_eq_left (by omega),powBytes,powBytes,powBytes]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.add_comm (v.toNat % _),Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,
    merge_bit _ old.toNat _ _ old.val.isLt]
  unfold Slice.shift Slice.bits
  split
  · rename_i h; simp [h]
  split
  · rename_i h; simp [h]
  congr 1
  omega


theorem merge_full {old v : Nat} (a : old < wordMod) (b : v < wordMod) :
    merge .full old v = v := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [merge_bit _ old _ _ a]
  change (if j < 0 then _ else if j - 0 < 256 then _ else _) = _
  simp only [Nat.not_lt_zero,↓reduceIte,Nat.sub_zero]
  split
  · rfl
  next ge =>
    have le : wordMod ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (a.trans_le le),Nat.testBit_lt_two_pow (b.trans_le le)]

theorem norm_lt (ty : Frontend.Stele.Ty) {n : Nat} (lt : n < wordMod) :
    norm ty n < wordMod := by
  cases ty <;> rw [norm]
  · exact lt
  · split <;> decide
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

theorem absWord (ty : Frontend.Stele.Ty) (w : UInt256) :
    Decode.unpack ty (norm ty w.toNat) = some (wordToElem (Elab.scalarName ty) w) := by
  cases ty with
  | uint256 =>
    simp only [Decode.unpack,norm,Elab.scalarName,wordToElem,Reuse.uint256Int,normalizeInt_uint256_word]
    rfl
  | bool =>
    rw [Decode.unpack, norm, Elab.scalarName, wordToElem]
    by_cases z : w.toNat = 0
    · have eq : w.val = 0 := Fin.ext z
      rw [if_pos z,eq]; rfl
    · have ne : w.val ≠ 0 := fun h => z (congrArg Fin.val h)
      rw [if_neg z, if_neg (show ¬(w.val == 0) = true by simp [ne])]; rfl
  | address =>
    rw [Decode.unpack,norm,if_pos (Nat.mod_lt _ (by decide)),Elab.scalarName,wordToElem]
    congr 2
    apply Fin.ext
    exact Nat.mod_mod _ _

theorem toWord {ty : Frontend.Stele.Ty} {n : Nat} {x : Stele.Value}
    (h : Decode.unpack ty n = some x) : valueToWord x = some (.ofNat n) := by
  cases ty <;> rw [Decode.unpack] at h
  · cases h
    change some (EVM.wordOfInt n) = _
    rw [EVM.wordOfInt,if_neg (by omega)]
    rfl
  · split at h <;> try contradiction
    cases h
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · split at h <;> try contradiction
    rename_i small
    cases h
    change some (UInt256.ofNat (n % 2^160)) = _
    rw [Nat.mod_eq_of_lt small]; rfl

private theorem decodeRaw (d : Decl) (w : UInt256)
    (y : UInt256) (eq : y.toNat = extract d.range w.toNat) :
    Decode.unpack d.ty (get d w.toNat) = some (wordToElem (Elab.scalarName d.ty) y) := by
  rw [get,← eq,absWord]

theorem read (evm : EVM.State) (slot : UInt256) (d : Decl) :
    Decode.unpack d.ty (get d (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot).toNat) =
      some (storageLocLoad evm (loc d slot)) := by
  unfold storageLocLoad loc
  exact decodeRaw d _ _ (readBytes _ _)

theorem readTransient (evm : EVM.State) (slot : UInt256) (d : Decl) :
    Decode.unpack d.ty (get d (Stele.EVM.transientLoad evm evm.executionEnv.codeOwner slot).toNat) =
      some (transientLocLoad evm (loc d slot)) := by
  unfold transientLocLoad loc
  exact decodeRaw d _ _ (readBytes _ _)

theorem write (evm : EVM.State) (slot : UInt256) (d : Decl) {v : Nat} {a}
    (rep : Decode.unpack d.ty v = some a) (lt : v < wordMod) :
    storageLocStore evm (loc d slot) a =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot (.ofNat
        (merge d.range (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot).toNat v))) := by
  unfold storageLocStore storageLocWriteWord loc
  simp only [toWord rep,bind,Option.bind]
  congr 2
  apply congrArg UInt256.mk
  apply Fin.ext
  exact (writeBytes d.range _ (.ofNat v)).trans (by
    rw [UInt256.toNat_ofNat_of_lt lt]; exact (Nat.mod_eq_of_lt (merge_lt _ _ _)).symm)

theorem writeTransient (evm : EVM.State) (slot : UInt256) (d : Decl) {v : Nat} {a}
    (rep : Decode.unpack d.ty v = some a) (lt : v < wordMod) :
    transientLocStore evm (loc d slot) a =
      some (Stele.EVM.transientStore evm evm.executionEnv.codeOwner slot (.ofNat
        (merge d.range (Stele.EVM.transientLoad evm evm.executionEnv.codeOwner slot).toNat v))) := by
  unfold transientLocStore storageLocWriteWord loc
  simp only [toWord rep,bind,Option.bind]
  congr 2
  apply congrArg UInt256.mk
  apply Fin.ext
  exact (writeBytes d.range _ (.ofNat v)).trans (by
    rw [UInt256.toNat_ofNat_of_lt lt]; exact (Nat.mod_eq_of_lt (merge_lt _ _ _)).symm)

end SteleBridge.Packed
