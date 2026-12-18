import EvmBridge.Op

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM

private theorem fromBytes_snoc (xs : List UInt8) (b : UInt8) :
    fromBytes' (xs ++ [b]) = b.toNat * 256 ^ xs.length + fromBytes' xs := by
  induction xs with
  | nil => change b.toNat + 256 * 0 = b.toNat * 256 ^ 0 + 0
           simp
  | cons x xs ih =>
    rw [List.cons_append, fromBytes', ih, fromBytes', List.length_cons, pow_succ' 256]
    change x.toNat + 256 * _ = _ + (x.toNat + 256 * _)
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 b.toNat, Nat.mul_assoc,
        Nat.add_left_comm]

theorem fromBytes_readBE (xs : List UInt8) : fromBytes' xs.reverse = readBE xs.length xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons, fromBytes_snoc, List.length_reverse, ih,
                         List.length_cons, readBE]

theorem toList_data (arr : ByteArray) : arr.toList = arr.data.toList := by
  have go (i : Nat) (r : List UInt8) :
      ByteArray.toList.loop arr i r = r.reverse ++ arr.data.toList.drop i := by
    induction i, r using ByteArray.toList.loop.induct arr with
    | case1 i r lt ih =>
      have h : i < arr.data.toList.length := lt
      rw [ByteArray.toList.loop.eq_def, if_pos lt, ih, List.reverse_cons, List.append_assoc,
          List.singleton_append, List.drop_eq_getElem_cons h, Array.getElem_toList]
      exact congrArg (fun b => r.reverse ++ b :: arr.data.toList.drop (i+1))
        (getElem!_pos arr.data i lt)
    | case2 i r ge =>
      rw [ByteArray.toList.loop.eq_def, if_neg ge, List.drop_eq_nil_of_le (Nat.le_of_not_lt ge),
          List.append_nil]
  exact go 0 []

theorem fromByteArray_readBE (arr : ByteArray) :
    fromByteArrayBigEndian arr = readBE arr.data.toList.length arr.data.toList := by
  simpa only [fromByteArrayBigEndian, fromBytesBigEndian, Function.comp_apply,
    toList_data] using fromBytes_readBE arr.data.toList

theorem extract'_data (arr : ByteArray) (pos n : Nat) :
    (arr.extract' pos (pos + n)).data.toList = (arr.data.toList.drop pos).take n := by
  unfold ByteArray.extract'
  split
  · rw [ByteArray.data_extract, Array.toList_extract, List.extract, Nat.add_sub_cancel_left]
  · rw [Nat.add_sub_cancel_left, toList_data]

private theorem get?_head (arr : ByteArray) (pc : Nat) :
    arr.get? pc = (arr.data.toList.drop pc).head? := by
  rw [List.head?_drop, Array.getElem?_toList]
  unfold ByteArray.get?
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem h]
    rfl
  · rename_i h
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]

private theorem parse_byte (o : Opcode) : parseInstr o.byte = some (operation o) := by
  cases o with
  | plain p | host p => cases p <;> rfl
  | log n => exact (show ∀ i, parseInstr (Opcode.log i).byte = some (operation (.log i))
      by decide +kernel) n
  | push w v => exact (show ∀ i, parseInstr (Opcode.push i 0).byte = some (operation (.push i 0))
      by decide +kernel) w
  | dup n => exact (show ∀ i, parseInstr (Opcode.dup i).byte = some (operation (.dup i))
      by decide +kernel) n
  | swap n => exact (show ∀ i, parseInstr (Opcode.swap i).byte = some (operation (.swap i))
      by decide +kernel) n
  | _ => rfl

theorem argWidth_operation (o : Opcode) : argOnNBytesOfInstr (operation o) = o.width := by
  cases o with
  | plain p | host p => cases p <;> rfl
  | log n => exact (show ∀ i, argOnNBytesOfInstr (operation (.log i)) = 0
      by decide +kernel) n
  | push w _ => exact (show ∀ i : Fin 32, argOnNBytesOfInstr (operation (.push i 0)) = i.val + 1
      by decide +kernel) w
  | _ => rfl

private theorem is_dest (o : Opcode) : operation o = .JUMPDEST ↔ o = .jumpdest := by
  cases o with
  | plain p | host p => cases p <;> decide
  | log n => exact (show ∀ i, operation (.log i) = .JUMPDEST ↔ Opcode.log i = .jumpdest
      by decide +kernel) n
  | jumpdest => exact iff_of_true rfl rfl
  | _ => constructor <;> intro h <;> cases h

private theorem toNat_ofNat_lt {n : Nat} (h : n < wordMod) : (UInt256.ofNat n).toNat = n :=
  wrap256_of_lt h

private theorem data_codeBytes (code : List Opcode) : (codeBytes code).data.toList = encode code := by
  simp [codeBytes]

private theorem pushBytes (xs : List UInt8) (n : Nat) (h : n ≤ xs.length) :
    readBE (xs.take n).length (xs.take n) = readBE n xs := by
  induction n generalizing xs with
  | zero => simp only [List.take_zero, List.length_nil, readBE]
  | succ n ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_succ_le_zero _ h)
    | cons b xs =>
      have ht : n ≤ xs.length := Nat.le_of_succ_le_succ h
      rw [List.take_succ_cons, List.length_cons, readBE, ih xs ht, readBE,
          List.length_take, Nat.min_eq_left ht]

private theorem decoded_arg {o : Opcode} {arr : ByteArray} {pc : Nat} {tail : List UInt8}
    (h : arr.data.toList.drop pc = o.byte :: tail)
    (fit : o.width ≤ tail.length)
    (v : decodeAt arr.data.toList pc = some (o.byte, o.value % 256 ^ o.width)) :
    uInt256OfByteArray (arr.extract' pc.succ (pc.succ + o.width)) =
      UInt256.ofNat (o.value % 256 ^ o.width) := by
  rw [uInt256OfByteArray, extract'_data, ← List.tail_drop, h, List.tail_cons,
      fromBytes_readBE, pushBytes tail o.width fit]
  unfold decodeAt at v
  rw [h] at v
  have width : immWidth o.byte = o.width := by
    cases o with
    | plain p | host p => cases p <;> rfl
    | log n => exact (show ∀ i, immWidth (Opcode.log i).byte = 0 by decide +kernel) n
    | push w _ => exact (show ∀ i : Fin 32, immWidth (Opcode.push i 0).byte = i.val + 1
        by decide +kernel) w
    | dup n => exact (show ∀ i, immWidth (Opcode.dup i).byte = 0 by decide +kernel) n
    | swap n => exact (show ∀ i, immWidth (Opcode.swap i).byte = 0 by decide +kernel) n
    | _ => rfl
  have val := congrArg Prod.snd (Option.some.inj v)
  dsimp only at val
  rw [width] at val
  exact congrArg UInt256.ofNat val

theorem decode_offset {code : List Opcode} {i : Nat} {o : Opcode}
    (len : (encode code).length < wordMod) (atPC : nth? code i = some o) :
    decode (codeBytes code) (UInt256.ofNat (offset code i)) = some (instruction o) := by
  have fits := offset_add_size_le code i o atPC
  rw [length_encode] at len
  have size : offset code i < wordMod :=
    Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans fits) len
  have suffix := drop_offset_encode code i o atPC
  rw [← data_codeBytes code, Opcode.bytes, List.cons_append] at suffix
  have arg := decoded_arg (o := o) suffix
    (by rw [List.length_append, length_beBytes]; exact Nat.le_add_right _ _)
    (by rw [data_codeBytes]; exact decode_encode code i o atPC)
  unfold decode
  rw [toNat_ofNat_lt size, get?_head, suffix, List.head?_cons]
  simp only [bind, Option.bind, parse_byte, argWidth_operation, arg]
  cases o <;> rfl

private theorem suffix_dest (arr : ByteArray) (pc : Nat) (acc : Array UInt256)
    (code : List Opcode) (addr : UInt256)
    (suffix : arr.data.toList.drop pc = encode code) :
    addr ∈ D_J_aux arr pc acc ↔ addr ∈ acc ∨
      ∃ k, nth? code k = some .jumpdest ∧ addr = UInt256.ofNat (pc + offset code k) := by
  induction code generalizing pc acc with
  | nil =>
    have empty : arr.get? pc = none := by rw [get?_head, suffix]; rfl
    rw [D_J_aux.eq_def, empty]
    change addr ∈ acc ↔ _
    exact ⟨Or.inl, fun h => h.elim id (fun ⟨_, h, _⟩ => by cases h)⟩
  | cons o code ih =>
    rw [encode_cons] at suffix
    have fetch : (arr.get? pc >>= parseInstr) = some (operation o) := by
      rw [get?_head, suffix, Opcode.bytes, List.cons_append, List.head?_cons]
      exact parse_byte o
    have next : N pc (operation o) = pc + o.size := by
      rw [N, argWidth_operation, Opcode.size, Nat.add_right_comm pc, Nat.add_assoc]
    have tail : arr.data.toList.drop (pc + o.size) = encode code := by
      rw [← List.drop_drop, suffix, ← o.length_bytes, List.drop_left]
    rw [D_J_aux.eq_def, fetch]
    dsimp only
    rw [next, ih _ _ tail]
    have now : addr ∈ (if operation o = .JUMPDEST then acc.push (UInt256.ofNat pc) else acc) ↔
        addr ∈ acc ∨ o = .jumpdest ∧ addr = UInt256.ofNat pc := by
      by_cases hd : o = .jumpdest
      · rw [if_pos ((is_dest o).mpr hd), Array.mem_push, and_iff_right hd]
      · rw [if_neg (mt (is_dest o).mp hd)]
        exact ⟨Or.inl, fun h => h.elim id (fun ⟨h, _⟩ => (hd h).elim)⟩
    rw [now, or_assoc]
    apply or_congr Iff.rfl
    constructor
    · rintro (⟨h, e⟩ | ⟨k, h, e⟩)
      · exact ⟨0, congrArg some h, e⟩
      · exact ⟨k + 1, h, by rw [offset_cons_succ, ← Nat.add_assoc]; exact e⟩
    · rintro ⟨k, h, e⟩
      cases k with
      | zero => exact Or.inl ⟨Option.some.inj h, e⟩
      | succ k =>
        rw [offset_cons_succ, ← Nat.add_assoc] at e
        exact Or.inr ⟨k, h, e⟩

/-- The oracle's jump destinations are exactly the scan of encoded opcodes.
A word-sized address cannot alias another byte offset in the encoded program. -/
theorem jump_mem_iff_scan {code : List Opcode} {a : Nat}
    (len : (encode code).length < wordMod) (ha : a < wordMod) :
    UInt256.ofNat a ∈ D_J (codeBytes code) 0 ↔ a ∈ scan (encode code) 0 0 := by
  rw [← jumpTarget_iff_scan, D_J, suffix_dest (codeBytes code) 0 #[] code _ (data_codeBytes code)]
  constructor
  · rintro (h | ⟨k, hd, eq⟩)
    · exact (Array.not_mem_empty _ h).elim
    · rw [Nat.zero_add] at eq
      have fits := offset_add_size_le code k _ hd
      rw [length_encode] at len
      have lt : offset code k < wordMod :=
        Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans fits) len
      have off := congrArg UInt256.toNat eq
      rw [toNat_ofNat_lt ha, toNat_ofNat_lt lt] at off
      refine ⟨k, ?_⟩
      rw [jumpTarget, off, indexAt_offset code k _ hd]
      exact if_pos hd
  · rintro ⟨k, h⟩
    obtain ⟨off, hd⟩ := jumpTarget_spec h
    exact Or.inr ⟨k, hd, by rw [Nat.zero_add, off]⟩

theorem jump_mem {code : List Opcode} {a k : Nat}
    (len : (encode code).length < wordMod) (h : jumpTarget code a = some k) :
    UInt256.ofNat a ∈ D_J (codeBytes code) 0 := by
  obtain ⟨off, hd⟩ := jumpTarget_spec h
  have bound := offset_add_size_le code k _ hd
  rw [off, ← length_encode] at bound
  have ha := Nat.lt_of_le_of_lt ((Nat.le_add_right _ _).trans bound) len
  exact (jump_mem_iff_scan len ha).mpr ((jumpTarget_iff_scan _ _).mp ⟨k, h⟩)

end EvmBridge
