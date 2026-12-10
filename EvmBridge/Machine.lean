import Sonatina.EvmMachine
import Reasoning.Stepping
import Reasoning.Initcode
import Reasoning.BytecodePatching
import Reasoning.Storage
import Mathlib.Tactic.FinCases

/-!
# The machine of the backend and the EVM

A run of a program of opcodes on the machine of `Sonatina.EvmMachine` is a run of the bytes of
the program by the EVM semantics of EVMLean: the code execution function `Ethereum.EVM.Ξ`, and
the iteration `Ethereum.EVM.X` of the step `Ethereum.EVM.Xstep` with the valid jump
destinations `Ethereum.EVM.D_J` of the bytes.

- The code of the account of the contract is `codeBytes code`, the bytes `encode code`.
- `decode_codeBytes`: at the position of an opcode, the EVM decodes the bytes to the operation
  of the opcode and the value of a `PUSH`.
- `D_J_contains`: a valid target of a jump of the machine is a valid jump destination of the
  bytes.
- `callDataOf I` is the data of a call that the machine reads in the execution environment
  `I`: the value `I.weiValue` of the call, and the words of the data `I.calldata` of the call.
- `Represents I code m s`: the state `s` of the EVM is at the configuration `m` of the
  machine. The execution environment of `s` is `I`, with the code `codeBytes code` and with
  the permission to write the storage. The program counter of `s` is the position of the
  opcode `m.pc`, its stack has the words of `m.stack` and at most 1024 words, its memory has
  the bytes of the words of `m.memory`, and the account of the contract is in its account map
  with the storage `m.storage`.
- `step_next`, `step_returned`, `step_reverted`: a step of the machine is a step of the EVM,
  with a gas of at most the bound `Machine.gasBound` of the step.
- `ends_evm`: for a run of the machine to its end with the bound `c` of its gas, the iteration
  `X` from a state at the first configuration comes to the same end, or its gas is below `c`
  and it has no gas left. The end of a run with returned words is a success of the EVM with
  the bytes of the words as its output and with the storage of the run in the account of the
  contract (`Returned`). The end of a run with a revert is a revert of the EVM with no output.
- `Xi_ends`: the same for the code execution function `Ξ`. The call starts at the first opcode
  with no words on the stack and no words in the memory (`entry`, `represents_initState`).
- `ends_evm_of_gas`, `Xi_ends_of_gas`: with a gas of at least `c`, the EVM comes to the end of
  the run.

The theorems on `X` have the fuel `g + 1` for the gas `g` of the first state: each step that
does not end the run uses one unit of gas or more. The size of the program is below `2 ^ 64`
bytes; the EVM limits the code of a contract to 24576 bytes.

The step of the EVM for each opcode is a lemma of EquiVM (`Reasoning.Stepping`).

References: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Section 9 and Appendices G and H. Buterin, "EIP-170: Contract code
size limit", 2016. The EVM semantics: EVMLean (`Ethereum.Semantics`). The step lemmas: EquiVM
(argotorg/EquiVM, modules `Reasoning.Stepping`, `Reasoning.Initcode`, `Reasoning.Storage`,
`Reasoning.Memory`).
-/

set_option autoImplicit false

open Ethereum Ethereum.EVM Reasoning.Theory

namespace Sonatina

/-! ## The bytes of a program -/

theorem size_codeBytes (code : List Opcode) : (codeBytes code).size = codeSize code := by
  show (encode code).toArray.size = _
  rw [List.size_toArray, length_encode]

theorem get?_codeBytes (code : List Opcode) (n : Nat) :
    (codeBytes code).get? n = (encode code)[n]? := by
  unfold ByteArray.get? codeBytes
  by_cases h : n < (encode code).length
  · simp [ByteArray.size, h, ByteArray.get]
  · simp [ByteArray.size, h]

/-- The EVM operation of an opcode. -/
def Opcode.operation (o : Opcode) : Operation := (parseInstr o.byte).getD .STOP

theorem Opcode.parse (o : Opcode) : parseInstr o.byte = some o.operation := by
  unfold Opcode.operation
  cases o with
  | push w v => fin_cases w <;> rfl
  | dup n => fin_cases n <;> rfl
  | swap n => fin_cases n <;> rfl
  | _ => rfl

theorem Opcode.argWidth (o : Opcode) : argOnNBytesOfInstr o.operation = o.width := by
  unfold Opcode.operation
  cases o with
  | push w v => fin_cases w <;> rfl
  | dup n => fin_cases n <;> rfl
  | swap n => fin_cases n <;> rfl
  | _ => rfl

theorem get?_offset {code : List Opcode} {k : Nat} {o : Opcode} (h : nth? code k = some o) :
    (codeBytes code).get? (offset code k) = some o.byte := by
  have hd := drop_offset_encode code k o h
  have : (encode code)[offset code k + 0]? = some o.byte := by
    rw [← List.getElem?_drop, hd]; rfl
  rw [get?_codeBytes]
  exact this

theorem fromBytes'_beBytes : ∀ (w v : Nat), fromBytes' (beBytes w v).reverse = v % 256 ^ w
  | 0, v => by simp [beBytes, fromBytes', Nat.mod_one]
  | w + 1, v => by
      have h8 : (UInt8.ofNat (v % 256)).toFin.val = v % 256 := by
        simp
      have hm : v % 256 ^ (w + 1) = v % 256 + 256 * (v / 256 % 256 ^ w) := by
        rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
      rw [beBytes, List.reverse_append, List.reverse_singleton, List.singleton_append, fromBytes',
        fromBytes'_beBytes w (v / 256), h8, hm]
      rfl

/-- The value of an opcode as the argument of its EVM operation. -/
def Opcode.argument (o : Opcode) : Option (UInt256 × Nat) :=
  if o.width = 0 then none else some (UInt256.ofNat (o.value % 256 ^ o.width), o.width)

/-- At the position of an opcode, the EVM decodes the bytes of a program to the operation and
the argument of the opcode. -/
theorem decode_codeBytes {code : List Opcode} {k : Nat} {o : Opcode}
    (hsize : codeSize code < 2 ^ 64) (h : nth? code k = some o)
    {pc : UInt256} (hpc : pc.toNat = offset code k) :
    decode (codeBytes code) pc = some (o.operation, o.argument) := by
  have hle := offset_add_size_le code k o h
  unfold decode
  rw [hpc, get?_offset h]
  simp only [Option.bind_eq_bind, Option.bind_some, o.parse, o.argWidth,
    Option.some.injEq, Prod.mk.injEq, true_and, Opcode.argument, beq_iff_eq]
  by_cases hw : o.width = 0
  · simp [hw]
  · simp only [hw, if_false, Option.some.injEq, Prod.mk.injEq, and_true]
    have hb : offset code k + 1 < 2 ^ 64 := by unfold Opcode.size at hle; omega
    have he : offset code k + 1 + o.width < 2 ^ 64 := by unfold Opcode.size at hle; omega
    unfold ByteArray.extract'
    simp only [Nat.succ_eq_add_one, hb, he, decide_true, Bool.and_self, if_true]
    unfold uInt256OfByteArray
    congr 1
    rw [ByteArray.data_extract]
    have hd := drop_offset_encode code k o h
    have : ((codeBytes code).data.extract (offset code k + 1) (offset code k + 1 + o.width)).toList
        = beBytes o.width o.value := by
      show ((encode code).toArray.extract _ _).toList = _
      rw [Array.toList_extract]
      show ((encode code).drop (offset code k + 1)).take
        (offset code k + 1 + o.width - (offset code k + 1)) = _
      have hd1 : (encode code).drop (offset code k + 1)
          = beBytes o.width o.value ++ encode (code.drop (k + 1)) := by
        rw [← List.drop_drop, hd]; rfl
      rw [hd1, Nat.add_sub_cancel_left, List.take_left' (length_beBytes _ _)]
    rw [this, fromBytes'_beBytes]

/-- The scan of the bytes of a program for jump destinations, from the position of an opcode
before a `JUMPDEST`, has the position of this `JUMPDEST`. -/
theorem D_J_aux_contains (code : List Opcode) (j : Nat) (hj : nth? code j = some .jumpdest) :
    ∀ (d k : Nat) (r : Array UInt256), k + d = j →
      (D_J_aux (codeBytes code) (offset code k) r).contains (UInt256.ofNat (offset code j)) = true
  | 0, k, r, hk => by
      have hk : k = j := by omega
      subst hk
      rw [D_J_aux_eq_some _ _ r Operation.JUMPDEST (by rw [get?_offset hj]; rfl), if_pos rfl]
      exact D_J_aux_contains_push_target
  | d + 1, k, r, hk => by
      obtain ⟨o, ho⟩ := nth?_of_le code k j _ (by omega) hj
      rw [D_J_aux_eq_some _ _ r o.operation (by rw [get?_offset ho]; exact o.parse)]
      have hN : N (offset code k) o.operation = offset code (k + 1) := by
        rw [offset_succ code k o ho, N, o.argWidth, Opcode.size]; omega
      rw [hN]
      exact D_J_aux_contains code j hj d (k + 1) _ (by omega)

/-- A valid target of a jump of the machine is a valid jump destination of the EVM. -/
theorem D_J_contains {code : List Opcode} {a k : Nat} (h : jumpTarget code a = some k) :
    (D_J (codeBytes code) 0).contains (UInt256.ofNat a) = true := by
  obtain ⟨hoff, hj⟩ := jumpTarget_spec h
  have := D_J_aux_contains code k hj k 0 #[] (by omega)
  rw [offset_zero, hoff] at this
  exact this

/-! ## Words -/

theorem wordMod_eq : wordMod = UInt256.size := by decide

theorem toNat_lt_wordMod (a : UInt256) : a.toNat < wordMod := by
  rw [wordMod_eq]; exact a.val.isLt

theorem wrap256_toNat (a : UInt256) : wrap256 a.toNat = a.toNat :=
  Nat.mod_eq_of_lt (toNat_lt_wordMod a)

theorem toNat_ofNat (n : Nat) : (UInt256.ofNat n).toNat = wrap256 n := by
  show (Fin.ofNat _ n).val = n % wordMod
  rw [wordMod_eq]; rfl

theorem toNat_add (a b : UInt256) : (a + b).toNat = wrap256 (a.toNat + b.toNat) := by
  rw [uadd_toNat, wrap256, wordMod_eq]

theorem toNat_mul (a b : UInt256) : (UInt256.mul a b).toNat = wrap256 (a.toNat * b.toNat) := by
  show (a * b).toNat = _
  rw [u256_mul_op_toNat, wrap256, wordMod_eq]

theorem toNat_sub (a b : UInt256) :
    (UInt256.sub a b).toNat = wrap256 (a.toNat + wordMod - b.toNat) := by
  have ha := toNat_lt_wordMod a
  have hb := toNat_lt_wordMod b
  by_cases h : b.toNat ≤ a.toNat
  · rw [usub_toNat h, wrap256,
      show a.toNat + wordMod - b.toNat = (a.toNat - b.toNat) + wordMod from by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [usub_toNat_underflow (by omega), wrap256, ← wordMod_eq, Nat.add_comm,
      Nat.mod_eq_of_lt (by omega)]

theorem toNat_div (a b : UInt256) : (UInt256.div a b).toNat = a.toNat / b.toNat := udiv_toNat a b

theorem toNat_fromBool (p : Bool) : (UInt256.fromBool p).toNat = if p then 1 else 0 := by
  cases p <;> rfl

theorem toNat_mod (a b : UInt256) :
    (UInt256.mod a b).toNat = if b.toNat = 0 then 0 else a.toNat % b.toNat := by
  unfold UInt256.mod
  by_cases h : b.toNat = 0
  · have : (b.val == 0) = true := by
      rw [beq_iff_eq]; exact Fin.ext h
    rw [this, if_pos rfl, if_pos h]; rfl
  · have : (b.val == 0) = false := by
      rw [beq_eq_false_iff_ne]; exact fun e => h (congrArg Fin.val e)
    rw [this, if_neg (by simp), if_neg h]; rfl

theorem toNat_ltWord (a b : UInt256) :
    (UInt256.lt a b).toNat = if a.toNat < b.toNat then 1 else 0 := by
  by_cases h : a.toNat < b.toNat
  · rw [ult_one h, if_pos h]; rfl
  · rw [ult_zero (by omega), if_neg h]; rfl

theorem toNat_gtWord (a b : UInt256) :
    (UInt256.gt a b).toNat = if b.toNat < a.toNat then 1 else 0 := by
  by_cases h : b.toNat < a.toNat
  · rw [ugt_one h, if_pos h]; rfl
  · rw [ugt_zero (by omega), if_neg h]; rfl

theorem toNat_eqWord (a b : UInt256) :
    (UInt256.eq a b).toNat = if a.toNat = b.toNat then 1 else 0 := by
  show (UInt256.fromBool (decide (a = b))).toNat = _
  rw [toNat_fromBool]
  by_cases h : a = b
  · subst h; simp
  · have : a.toNat ≠ b.toNat := fun e => h (u256_inj e)
    simp [h, this]

theorem toNat_isZero (a : UInt256) :
    (UInt256.isZero a).toNat = if a.toNat = 0 then 1 else 0 := by
  show (UInt256.fromBool (a == ⟨0⟩)).toNat = _
  rw [toNat_fromBool]
  by_cases h : a = ⟨0⟩
  · subst h; simp
  · have : a.toNat ≠ 0 := fun e => h (u256_inj e)
    simp [h, this]

/-! ## The state of the EVM at a configuration of the machine -/

/-- The bytes of the words of a memory. -/
def wordsBytes (ws : List UInt256) : ByteArray :=
  ws.foldl (fun b w => b ++ w.toByteArray) ByteArray.empty

theorem size_wordsBytes (ws : List UInt256) : (wordsBytes ws).size = 32 * ws.length := by
  have h : ∀ (ws : List UInt256) (b : ByteArray),
      (ws.foldl (fun b w => b ++ w.toByteArray) b).size = b.size + 32 * ws.length := by
    intro ws
    induction ws with
    | nil => intro b; simp
    | cons w ws ih =>
        intro b
        rw [List.foldl_cons, ih, ByteArray.size_append, toByteArray_size, List.length_cons]
        omega
  have := h ws ByteArray.empty
  rw [wordsBytes, this]
  simp

theorem wordsBytes_append (ws : List UInt256) (w : UInt256) :
    wordsBytes (ws ++ [w]) = wordsBytes ws ++ w.toByteArray := by
  simp [wordsBytes, List.foldl_append]

theorem zero_toByteArray_eq_zeroes32_clean :
    UInt256.toByteArray (⟨0⟩ : UInt256) = ByteArray.zeroes 32 := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  unfold UInt256.toByteArray BE
  simp only [ByteArray.toList_data_append, byteArray_zeroes_toList,
    toBytesBigEndian, Function.comp, List.toList_data_toByteArray, list_toByteArray_size]
  have h0 : toBytes' (⟨0⟩ : UInt256).toNat = [] := by
    rw [show (⟨0⟩ : UInt256).toNat = 0 from rfl]
    simp [toBytes']
  rw [h0]
  simp

theorem zeroes_add (a b : Nat) :
    ByteArray.zeroes a ++ ByteArray.zeroes b = ByteArray.zeroes (a + b) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_append, Array.toList_append,
    byteArray_zeroes_toList, byteArray_zeroes_toList, byteArray_zeroes_toList,
    List.replicate_add]

theorem empty_append_byteArray (b : ByteArray) : ByteArray.empty ++ b = b := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  exact Array.empty_append

theorem byteArray_append_empty (b : ByteArray) : b ++ ByteArray.empty = b := by
  apply ByteArray.ext
  rw [ByteArray.data_append]
  exact Array.append_empty

theorem wordsBytes_foldl_append (ws : List UInt256) (b : ByteArray) :
    ws.foldl (fun acc w => acc ++ w.toByteArray) b = b ++ wordsBytes ws := by
  induction ws generalizing b with
  | nil => exact (byteArray_append_empty b).symm
  | cons w ws ih =>
      unfold wordsBytes
      rw [List.foldl_cons, List.foldl_cons, ih, ih, empty_append_byteArray,
        ByteArray.append_assoc]

theorem wordsBytes_append_list (xs ys : List UInt256) :
    wordsBytes (xs ++ ys) = wordsBytes xs ++ wordsBytes ys := by
  unfold wordsBytes
  rw [List.foldl_append, wordsBytes_foldl_append]
  rfl

theorem wordsBytes_singleton (w : UInt256) : wordsBytes [w] = w.toByteArray := by
  unfold wordsBytes
  simp only [List.foldl_cons, List.foldl_nil]
  exact empty_append_byteArray w.toByteArray

theorem wordsBytes_replicate_zero : ∀ k : Nat,
    wordsBytes (List.replicate k (⟨0⟩ : UInt256)) = ByteArray.zeroes (32 * k)
  | 0 => (zeroes_zero rfl).symm
  | k + 1 => by
      rw [List.replicate_succ, show (⟨0⟩ : UInt256) :: List.replicate k ⟨0⟩ =
        [⟨0⟩] ++ List.replicate k ⟨0⟩ from rfl, wordsBytes_append_list, wordsBytes_singleton,
        zero_toByteArray_eq_zeroes32_clean, wordsBytes_replicate_zero k, zeroes_add,
        show 32 + 32 * k = 32 * (k + 1) by omega]

theorem wordsBytes_extract_window (ws : List UInt256) (off len : Nat)
    (h : off + len ≤ ws.length) :
    (wordsBytes ws).extract (32 * off) (32 * (off + len)) =
      wordsBytes ((ws.drop off).take len) := by
  have hsplit : ws = (ws.take off ++ (ws.drop off).take len) ++ ws.drop (off + len) := by
    rw [List.append_assoc, ← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have hszA : (wordsBytes (ws.take off)).size = 32 * off := by
    rw [size_wordsBytes, List.length_take]; omega
  have hszB : (wordsBytes ((ws.drop off).take len)).size = 32 * len := by
    rw [size_wordsBytes, List.length_take, List.length_drop]; omega
  conv => lhs; arg 1; rw [hsplit]
  rw [wordsBytes_append_list, wordsBytes_append_list,
    show 32 * (off + len) = (wordsBytes (ws.take off)).size +
      (wordsBytes ((ws.drop off).take len)).size by rw [hszA, hszB]; omega,
    show 32 * off = (wordsBytes (ws.take off)).size by rw [hszA],
    extract_append_left _ _ _ _ (by rw [ByteArray.size_append]),
    extract_append_right]

theorem write_sparse_eq (mem : ByteArray) (off : Nat) (w : UInt256)
    (hoff : mem.size ≤ off) :
    w.toByteArray.write 0 mem off 32 =
      mem ++ ByteArray.zeroes (off - mem.size) ++ w.toByteArray := by
  have hsz : w.toByteArray.data.size = 32 := w.toByteArrayWithSizeProof.2
  have hpz : (ByteArray.zeroes (off - mem.size)).data.size = off - mem.size :=
    ByteArray_zeroes_size _
  apply ByteArray.ext
  unfold ByteArray.write
  rw [if_neg (by decide : ¬ ((32 : Nat) = 0)),
    if_neg (show ¬ (0 ≥ w.toByteArray.size) from by rw [toByteArray_size]; omega)]
  simp only [ByteArray.data_copySlice, ByteArray.data_append]
  have hdsz : (mem.data ++ (ByteArray.zeroes (off - mem.size)).data).size = off := by
    rw [Array.size_append, hpz]
    change mem.size + (off - mem.size) = off
    omega
  rw [toByteArray_size, show min 32 (32 - 0) = 32 from rfl,
    show min mem.size (off + 32) - (off + 32) = 0 by omega,
    show (ByteArray.zeroes 0).data = (#[] : Array UInt8) from by
      rw [zeroes_zero (n := 0) rfl]; rfl,
    Array.append_empty,
    Array.extract_eq_self_of_le (by rw [hdsz]),
    Array.extract_eq_self_of_le (show w.toByteArray.data.size ≤ 0 + (32 + 0) by rw [hsz]),
    Array.extract_eq_empty_of_le (by rw [hdsz]; omega), Array.append_empty]

/-- Random-access write to a list of `UInt256` words, zero-padding gaps. -/
def wsWrite (ws : List UInt256) (i : Nat) (w : UInt256) : List UInt256 :=
  if i < ws.length then ws.set i w
  else ws ++ List.replicate (i - ws.length) ⟨0⟩ ++ [w]

theorem wsWrite_map (ws : List UInt256) (i : Nat) (w : UInt256) :
    (wsWrite ws i w).map UInt256.toNat = memWrite (ws.map UInt256.toNat) i w.toNat := by
  unfold wsWrite memWrite
  rw [List.length_map]
  split_ifs with h
  · rw [List.map_set]
  · simp [List.map_append, List.map_replicate]

theorem length_memWrite (mem : List Nat) (i v : Nat) :
    (memWrite mem i v).length = maxNat mem.length (i + 1) := by
  unfold memWrite maxNat
  split_ifs <;> simp <;> omega

theorem list_set_eq_take_drop {α : Type} : ∀ (xs : List α) (i : Nat) (v : α), i < xs.length →
    xs.set i v = xs.take i ++ [v] ++ xs.drop (i + 1)
  | [], _, _, h => by simp at h
  | _ :: xs, 0, v, _ => rfl
  | x :: xs, i + 1, v, h => by
      simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (list_set_eq_take_drop xs i v (Nat.lt_of_succ_lt_succ h))

theorem wordsBytes_wsWrite (ws : List UInt256) (i : Nat) (w : UInt256) :
    wordsBytes (wsWrite ws i w) = w.toByteArray.write 0 (wordsBytes ws) (32 * i) 32 := by
  unfold wsWrite
  by_cases hi : i < ws.length
  · rw [if_pos hi,
      write_eq_gen w.toByteArray (wordsBytes ws) (32 * i) 32 (by decide)
        (by rw [toByteArray_size]) (by rw [size_wordsBytes]; omega)]
    have hpre : (wordsBytes ws).extract 0 (32 * i) = wordsBytes (ws.take i) := by
      have h := wordsBytes_extract_window ws 0 i (by omega)
      simpa using h
    have hpost : (wordsBytes ws).extract (32 * i + 32) (wordsBytes ws).size =
        wordsBytes (ws.drop (i + 1)) := by
      have h := wordsBytes_extract_window ws (i + 1) (ws.length - (i + 1)) (by omega)
      rw [size_wordsBytes, show 32 * i + 32 = 32 * (i + 1) by omega,
        show 32 * ws.length = 32 * (i + 1 + (ws.length - (i + 1))) by omega, h]
      rw [List.take_of_length_le (Nat.le_of_eq List.length_drop)]
    rw [hpre, toByteArray_extract_all, hpost, ← wordsBytes_singleton w,
      ← wordsBytes_append_list, ← wordsBytes_append_list, list_set_eq_take_drop ws i w hi]
  · rw [if_neg hi, write_sparse_eq (wordsBytes ws) (32 * i) w (by rw [size_wordsBytes]; omega),
      size_wordsBytes, show 32 * i - 32 * ws.length = 32 * (i - ws.length) by omega,
      ← wordsBytes_replicate_zero, ← wordsBytes_append_list, ← wordsBytes_append]

/-- Slice of `len` `UInt256` words from word offset `off`, zero-padded past `ws.length`. -/
def wsSlice (ws : List UInt256) (off : Nat) : Nat → List UInt256
  | 0 => []
  | len + 1 => (nth? ws off).getD ⟨0⟩ :: wsSlice ws (off + 1) len

theorem nth?_map_getD (ws : List UInt256) (i : Nat) :
    ((nth? ws i).getD ⟨0⟩).toNat = memRead (ws.map UInt256.toNat) i := by
  unfold memRead nthD
  rw [nth?_eq_getElem?, nth?_eq_getElem?, List.getElem?_map]
  cases h : ws[i]? <;> rfl

theorem wsSlice_map (ws : List UInt256) (off len : Nat) :
    (wsSlice ws off len).map UInt256.toNat = memSlice (ws.map UInt256.toNat) off len := by
  induction len generalizing off with
  | zero => rfl
  | succ len ih =>
      simp only [wsSlice, memSlice, List.map_cons, nth?_map_getD, ih]

theorem take_drop_succ_cons {α : Type} (xs : List α) (off n : Nat)
    (hoff : off < xs.length) :
    (xs.drop off).take (n + 1) = (nth? xs off).getD (xs[off]) :: (xs.drop (off + 1)).take n := by
  rw [nth?_eq_getElem?, List.getElem?_eq_getElem hoff, Option.getD_some,
    List.drop_eq_getElem_cons hoff, List.take_succ_cons]

theorem wsSlice_eq_take_drop (ws : List UInt256) (off len : Nat) :
    wsSlice ws off len =
      (ws.drop off).take (min len (ws.length - off)) ++
        List.replicate (len - min len (ws.length - off)) ⟨0⟩ := by
  induction len generalizing off with
  | zero => simp [wsSlice]
  | succ len ih =>
      unfold wsSlice
      rw [ih (off + 1)]
      by_cases hoff : off < ws.length
      · have hmin : min (len + 1) (ws.length - off) = min len (ws.length - (off + 1)) + 1 := by
          omega
        rw [hmin, show len + 1 - (min len (ws.length - (off + 1)) + 1) =
            len - min len (ws.length - (off + 1)) by omega,
          take_drop_succ_cons ws off _ hoff, List.cons_append]
        have hget : (nth? ws off).getD ⟨0⟩ = (nth? ws off).getD ws[off] := by
          rw [nth?_eq_getElem?, List.getElem?_eq_getElem hoff]; rfl
        rw [hget]
      · have hnone : nth? ws off = none := by
          rw [nth?_eq_getElem?, List.getElem?_eq_none (by omega)]
        rw [hnone, Option.getD_none,
          show ws.length - off = 0 by omega, show ws.length - (off + 1) = 0 by omega]
        simp [List.replicate_succ]

theorem wordsBytes_wsSlice (ws : List UInt256) (off len : Nat) :
    wordsBytes (wsSlice ws off len) = (wordsBytes ws).readWithPadding (32 * off) (32 * len) := by
  by_cases hlen : len = 0
  · subst hlen
    simp [wsSlice, wordsBytes, byteArray_readWithPadding_zero]
  · rw [wsSlice_eq_take_drop, wordsBytes_append_list, wordsBytes_replicate_zero]
    unfold ByteArray.readWithPadding ByteArray.readWithoutPadding
    by_cases hoff : off < ws.length
    · have hnotge : ¬ (32 * off ≥ (wordsBytes ws).size) := by
        rw [size_wordsBytes]; omega
      rw [if_neg hnotge]
      dsimp only
      set avail := min len (ws.length - off)
      have havail_le : off + avail ≤ ws.length := by omega
      have hex : (wordsBytes ws).extract (32 * off)
            (32 * off + min (32 * len) (wordsBytes ws).size) =
          (wordsBytes ws).extract (32 * off) (32 * (off + avail)) := by
        apply ByteArray.ext
        rw [ByteArray.data_extract, ByteArray.data_extract]
        apply Array.toList_inj.mp
        rw [Array.toList_extract, Array.toList_extract, List.extract_eq_take_drop,
          List.extract_eq_take_drop]
        have hlen_drop : ((wordsBytes ws).data.toList.drop (32 * off)).length =
            32 * (ws.length - off) := by
          rw [List.length_drop, Array.length_toList]
          change (wordsBytes ws).size - 32 * off = _
          rw [size_wordsBytes]; omega
        by_cases hle : len ≤ ws.length - off
        · have hav : avail = len := by omega
          have hmin : min (32 * len) (wordsBytes ws).size = 32 * len := by
            rw [size_wordsBytes]; omega
          rw [hav, hmin, show 32 * (off + len) - 32 * off = 32 * len by omega,
            show 32 * off + 32 * len - 32 * off = 32 * len by omega]
        · have hav : avail = ws.length - off := by omega
          have hge1 : ((wordsBytes ws).data.toList.drop (32 * off)).length ≤
              32 * off + min (32 * len) (wordsBytes ws).size - 32 * off := by
            rw [hlen_drop, size_wordsBytes]; omega
          have hge2 : ((wordsBytes ws).data.toList.drop (32 * off)).length ≤
              32 * (off + avail) - 32 * off := by
            rw [hlen_drop, hav]; omega
          rw [List.take_of_length_le hge1, List.take_of_length_le hge2]
      rw [hex, wordsBytes_extract_window ws off avail havail_le, size_wordsBytes,
        List.length_take, List.length_drop,
        show min avail (ws.length - off) = avail by omega,
        show 32 * len - 32 * avail = 32 * (len - avail) by omega]
    · have hge : 32 * off ≥ (wordsBytes ws).size := by
        rw [size_wordsBytes]; omega
      rw [if_pos hge]
      have h0 : ws.length - off = 0 := by omega
      simp only [h0, Nat.min_zero, List.take_zero, Nat.sub_zero]
      show ByteArray.empty ++ ByteArray.zeroes (32 * len) = _
      rw [empty_append_byteArray, empty_append_byteArray]
      simp [ByteArray.size]

theorem wordsBytes_readWord (ws : List UInt256) (i : Nat) (hi : i < ws.length) :
    (wordsBytes ws).readWithPadding (32 * i) 32 = ws[i].toByteArray := by
  have h := wordsBytes_wsSlice ws i 1
  simp only [Nat.mul_one, wsSlice, nth?_eq_getElem?, List.getElem?_eq_getElem hi,
    Option.getD_some, wordsBytes_singleton] at h
  exact h.symm

/-- The data of a call in an execution environment of the EVM: the value of the call, the size
of its data, and the word of the 32 bytes of the data from each position. -/
def callDataOf (I : ExecutionEnv) : CallData where
  callvalue := I.weiValue.toNat
  size := I.calldata.size
  word := fun a => (uInt256OfByteArray (I.calldata.readBytes a 32)).toNat

/-- `Represents I code m s`: the state `s` of the EVM is at the configuration `m` of the machine
in a run of `code` in the execution environment `I`. -/
structure Represents (I : ExecutionEnv) (code : List Opcode) (m : Machine) (s : State) :
    Prop where
  env : s.executionEnv = I
  codeEq : I.code = codeBytes code
  write : I.perm = true
  pc : s.machineState.pc.toNat = offset code m.pc
  stack : m.stack = s.machineState.stack.map UInt256.toNat
  depth : s.machineState.stack.length ≤ 1024
  memory : ∃ ws : List UInt256,
    m.memory = ws.map UInt256.toNat ∧ s.machineState.memory = wordsBytes ws
  memLeActive : m.memory.length ≤ m.activeWords
  activeWords : s.machineState.activeWords.toNat = m.activeWords
  accountAt : ∃ acc, s.accountMap.get? I.codeOwner = some acc
  storageAt : ∀ k : UInt256, m.storage k.toNat
    = ((s.accountMap.get? I.codeOwner).option (⟨0⟩ : UInt256)
        fun acc => acc.storage.getD k ⟨0⟩).toNat

namespace Represents

variable {I : ExecutionEnv} {code : List Opcode} {m : Machine} {s : State}

theorem bytes (hr : Represents I code m s) : s.executionEnv.code = codeBytes code := by
  rw [hr.env]; exact hr.codeEq

theorem perm (hr : Represents I code m s) : s.executionEnv.perm = true := by
  rw [hr.env]; exact hr.write

theorem account (hr : Represents I code m s) :
    ∃ acc, s.accountMap.get? s.executionEnv.codeOwner = some acc := by
  rw [hr.env]; exact hr.accountAt

theorem storage (hr : Represents I code m s) (k : UInt256) :
    m.storage k.toNat
      = ((s.accountMap.get? s.executionEnv.codeOwner).option (⟨0⟩ : UInt256)
          fun acc => acc.storage.getD k ⟨0⟩).toNat := by
  rw [hr.env]; exact hr.storageAt k

theorem callvalue (hr : Represents I code m s) :
    wrap256 (callDataOf I).callvalue = s.executionEnv.weiValue.toNat := by
  rw [hr.env]; exact wrap256_toNat _

theorem calldataSize (hr : Represents I code m s) :
    wrap256 (callDataOf I).size = wrap256 s.executionEnv.calldata.size := by
  rw [hr.env]; rfl

theorem calldata (hr : Represents I code m s) (a : UInt256) :
    wrap256 ((callDataOf I).word a.toNat)
      = (uInt256OfByteArray (s.executionEnv.calldata.readBytes a.toNat 32)).toNat := by
  rw [hr.env]; exact wrap256_toNat _

end Represents

/-- A step of the EVM from `s` to a state at the configuration `m'`. The step needs the gas
`need`, which is at most `bound`, and uses the gas `cost`. -/
def StepsTo (I : ExecutionEnv) (code : List Opcode) (s : State) (bound : Nat) (m' : Machine) :
    Prop :=
  ∃ (need cost : Nat) (s' : State),
    Xstep (D_J (codeBytes code) 0) s
      = (if s.machineState.gasAvailable.toNat < need then .error .OutOfGass else .ok (s', .none))
    ∧ 1 ≤ cost ∧ cost ≤ need ∧ need ≤ bound
    ∧ s'.machineState.gasAvailable = s.machineState.gasAvailable.subNat cost
    ∧ Represents I code m' s'

/-- The program counter of the EVM after an opcode is the position of the next opcode. -/
theorem pc_add {code : List Opcode} {k : Nat} {o : Opcode} {pc : UInt256}
    (hsize : codeSize code < 2 ^ 64) (ho : nth? code k = some o) (hpc : pc.toNat = offset code k) :
    (pc + UInt256.ofNat o.size).toNat = offset code (k + 1) := by
  have hle := offset_add_size_le code k o ho
  have h64 : (2 : Nat) ^ 64 < wordMod := by decide
  rw [toNat_add, toNat_ofNat, hpc, offset_succ code k o ho, wrap256, wrap256,
    Nat.mod_eq_of_lt (a := o.size) (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A step of the EVM that changes the program counter, the stack, and the gas only. -/
theorem stepsTo_frame {I : ExecutionEnv} {code : List Opcode} {m : Machine} {s : State} {o : Opcode}
    (hr : Represents I code m s)
    (ho : nth? code m.pc = some o) {cost : Nat} {s' : State} {pc' : Nat} {stack' : List Nat}
    (hlen : stack'.length ≤ 1024)
    (hx : Xstep (D_J (codeBytes code) 0) s
      = (if s.machineState.gasAvailable.toNat < cost then .error .OutOfGass else .ok (s', .none)))
    (hcost : 1 ≤ cost) (hbound : cost ≤ o.gasBound m.activeWords m.stack)
    (hgas : s'.machineState.gasAvailable = s.machineState.gasAvailable.subNat cost)
    (henv : s'.executionEnv = s.executionEnv) (hacc : s'.accountMap = s.accountMap)
    (hmem : s'.machineState.memory = s.machineState.memory)
    (haw : s'.machineState.activeWords = s.machineState.activeWords)
    (hpc : s'.machineState.pc.toNat = offset code pc')
    (hstk : stack' = s'.machineState.stack.map UInt256.toNat) :
    StepsTo I code s (m.gasBound code) { m with pc := pc', stack := stack' } := by
  refine ⟨cost, cost, s', hx, hcost, Nat.le_refl _, ?_, hgas, ?_⟩
  · unfold Machine.gasBound; rw [ho]; exact hbound
  · exact
      { env := henv.trans hr.env
        codeEq := hr.codeEq
        write := hr.write
        pc := hpc
        stack := hstk
        depth := by rw [hstk, List.length_map] at hlen; exact hlen
        memory := by rw [hmem]; exact hr.memory
        memLeActive := hr.memLeActive
        activeWords := by rw [haw]; exact hr.activeWords
        accountAt := by rw [hacc]; exact hr.accountAt
        storageAt := by rw [hacc]; exact hr.storageAt }

/-- A step of the EVM to the next opcode that changes the stack and the gas only. -/
theorem stepsTo_next {I : ExecutionEnv} {code : List Opcode} {m : Machine} {s : State} {o : Opcode}
    (hsize : codeSize code < 2 ^ 64) (hr : Represents I code m s)
    (ho : nth? code m.pc = some o) {cost : Nat} {s' : State} {stack' : List Nat}
    (hlen : stack'.length ≤ 1024)
    (hx : Xstep (D_J (codeBytes code) 0) s
      = (if s.machineState.gasAvailable.toNat < cost then .error .OutOfGass else .ok (s', .none)))
    (hcost : 1 ≤ cost) (hbound : cost ≤ o.gasBound m.activeWords m.stack)
    (hgas : s'.machineState.gasAvailable = s.machineState.gasAvailable.subNat cost)
    (henv : s'.executionEnv = s.executionEnv) (hacc : s'.accountMap = s.accountMap)
    (hmem : s'.machineState.memory = s.machineState.memory)
    (haw : s'.machineState.activeWords = s.machineState.activeWords)
    (hpc : s'.machineState.pc = s.machineState.pc + UInt256.ofNat o.size)
    (hstk : stack' = s'.machineState.stack.map UInt256.toNat) :
    StepsTo I code s (m.gasBound code) { m with pc := m.pc + 1, stack := stack' } :=
  stepsTo_frame hr ho hlen hx hcost hbound hgas henv hacc hmem haw
    (by rw [hpc]; exact pc_add hsize ho hr.pc) hstk

theorem stack_one {stk : List UInt256} {a' : Nat} {t' : List Nat}
    (h : a' :: t' = stk.map UInt256.toNat) :
    ∃ a t, stk = a :: t ∧ a' = a.toNat ∧ t' = t.map UInt256.toNat := by
  cases stk with
  | nil => cases h
  | cons a t => cases h; exact ⟨a, t, rfl, rfl, rfl⟩

theorem stack_two {stk : List UInt256} {a' b' : Nat} {t' : List Nat}
    (h : a' :: b' :: t' = stk.map UInt256.toNat) :
    ∃ a b t, stk = a :: b :: t ∧ a' = a.toNat ∧ b' = b.toNat ∧ t' = t.map UInt256.toNat := by
  obtain ⟨a, t, rfl, rfl, ht⟩ := stack_one h
  obtain ⟨b, t, rfl, rfl, rfl⟩ := stack_one ht
  exact ⟨a, b, t, rfl, rfl, rfl, rfl⟩

/-- The step of an opcode from two words to one word. -/
theorem binary_stepsTo {I : ExecutionEnv} {code : List Opcode} {m m' : Machine} {s : State}
    {o : Opcode} {f : Nat → Nat → Nat} {g : UInt256 → UInt256 → UInt256} {cost : Nat}
    {st : State → UInt256 → List UInt256 → State}
    (hsize : codeSize code < 2 ^ 64) (hr : Represents I code m s)
    (ho : nth? code m.pc = some o) (hw : o.size = 1)
    (he : m.binary f = some (.next m')) (hlen : m'.stack.length ≤ 1024)
    (hfg : ∀ a b, (g a b).toNat = f a.toNat b.toNat)
    (hx : ∀ a b t, s.machineState.stack = a :: b :: t → t.length + 1 ≤ 1024 →
      Xstep (D_J (codeBytes code) 0) s
        = (if s.machineState.gasAvailable.toNat < cost then .error .OutOfGass
           else .ok (st s (g a b) t, .none)))
    (hcost : 1 ≤ cost) (hbound : cost ≤ o.gasBound m.activeWords m.stack)
    (hst : ∀ v t, st s v t = { s with machineState := { s.machineState with
      pc := s.machineState.pc + ⟨1⟩, stack := v :: t,
      execLength := s.machineState.execLength + 1,
      gasAvailable := s.machineState.gasAvailable.subNat cost } }) :
    StepsTo I code s (m.gasBound code) m' := by
  obtain ⟨a', b', t', hstk, hm'⟩ := Machine.binary_eq_some he
  cases hm'
  obtain ⟨a, b, t, hs, rfl, rfl, rfl⟩ := stack_two (hstk.symm.trans hr.stack)
  have hov : t.length + 1 ≤ 1024 := by simpa using hlen
  refine stepsTo_next hsize hr ho hlen (s' := st s (g a b) t) (hx a b t hs hov) hcost hbound
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals rw [hst]
  · rw [hw]; rfl
  · simp [hfg]

theorem Csstore_le (s : State) : Csstore s ≤ 22100 := by
  unfold Csstore
  simp only [GasConstants.Gwarmaccess, GasConstants.Gsset, GasConstants.Gsreset,
    GasConstants.Gcoldsload]
  split_ifs <;> omega

/-- A stack of the EVM with a word at the depth `n` is `n` words, this word, and the rest. -/
theorem nth?_map_split : ∀ (l : List UInt256) (n : Nat) (v' : Nat),
    nth? (l.map UInt256.toNat) n = some v' →
    ∃ (g : Fin n → UInt256) (v : UInt256) (t : List UInt256),
      l = List.ofFn g ++ v :: t ∧ v' = v.toNat
  | [], _, _, h => by cases h
  | x :: l, 0, v', h => by cases h; exact ⟨Fin.elim0, x, l, by simp, rfl⟩
  | x :: l, n + 1, v', h => by
      obtain ⟨g, v, t, hl, hv⟩ := nth?_map_split l n v' h
      exact ⟨Fin.cons x g, v, t, by rw [List.ofFn_succ]; simp [hl], hv⟩

theorem set_length_append {α : Type} : ∀ (pre : List α) (v a : α) (t : List α),
    (pre ++ v :: t).set pre.length a = pre ++ a :: t
  | [], _, _, _ => rfl
  | x :: pre, v, a, t => by
      show x :: (pre ++ v :: t).set pre.length a = _
      rw [set_length_append pre v a t]; rfl

/-- An exchange on a stack of the EVM: the first word, `n` words, the word of the exchange, and
the rest. -/
theorem exchange_map_split {l : List UInt256} {n : Nat} {r : List Nat}
    (h : exchange (l.map UInt256.toNat) n = some r) :
    ∃ (a : UInt256) (g : Fin n → UInt256) (v : UInt256) (t : List UInt256),
      l = a :: (List.ofFn g ++ v :: t) ∧
      r = (v :: (List.ofFn g ++ a :: t)).map UInt256.toNat := by
  cases l with
  | nil => cases h
  | cons a T =>
      rw [List.map_cons, exchange] at h
      cases hv : nth? (T.map UInt256.toNat) n with
      | none => rw [hv] at h; cases h
      | some v' =>
          rw [hv] at h
          obtain ⟨g, v, t, hT, rfl⟩ := nth?_map_split T n v' hv
          refine ⟨a, g, v, t, by rw [hT], ?_⟩
          have hlen : ((List.ofFn g).map UInt256.toNat).length = n := by simp
          have hset : (T.map UInt256.toNat).set n a.toNat
              = (List.ofFn g).map UInt256.toNat ++ a.toNat :: t.map UInt256.toNat := by
            rw [hT, List.map_append, List.map_cons]
            conv => lhs; arg 2; rw [← hlen]
            exact set_length_append _ _ _ _
          simp only [Option.map_some, Option.some.injEq] at h
          rw [← h, hset]
          simp

/-- The step of `DUP(n + 1)`. -/
theorem dup_stepsTo {I : ExecutionEnv} {code : List Opcode} {m m' : Machine} {s : State}
    {n : Fin 16} (hsize : codeSize code < 2 ^ 64) (hr : Represents I code m s)
    (ho : nth? code m.pc = some (.dup n))
    (he : m.exec (callDataOf I) code (.dup n) = some (.next m')) (hlen : m'.stack.length ≤ 1024)
    (hx : ∀ (g : Fin n.val → UInt256) (v : UInt256) (t : List UInt256),
      s.machineState.stack = List.ofFn g ++ v :: t → t.length + n.val + 2 ≤ 1024 →
      Xstep (D_J (codeBytes code) 0) s
        = (if s.machineState.gasAvailable.toNat < 3 then .error .OutOfGass
           else .ok (stSwap s (v :: (List.ofFn g ++ v :: t)), .none))) :
    StepsTo I code s (m.gasBound code) m' := by
  simp only [Machine.exec] at he
  cases hv : nth? m.stack n.val with
  | none => rw [hv] at he; cases he
  | some v' =>
      rw [hv] at he
      cases he
      rw [hr.stack] at hv
      obtain ⟨g, v, t, hs, rfl⟩ := nth?_map_split _ _ _ hv
      refine stepsTo_next hsize hr ho hlen (hx g v t hs ?_) (by decide) (Nat.le_refl _)
        rfl rfl rfl rfl rfl rfl ?_
      · have := hlen
        simp [hr.stack, hs] at this
        omega
      · show v.toNat :: m.stack = (v :: (List.ofFn g ++ v :: t)).map UInt256.toNat
        rw [List.map_cons, hr.stack, hs]

/-- The step of `SWAP(n + 1)`. -/
theorem swap_stepsTo {I : ExecutionEnv} {code : List Opcode} {m m' : Machine} {s : State}
    {n : Fin 16} (hsize : codeSize code < 2 ^ 64) (hr : Represents I code m s)
    (ho : nth? code m.pc = some (.swap n))
    (he : m.exec (callDataOf I) code (.swap n) = some (.next m')) (hlen : m'.stack.length ≤ 1024)
    (hx : ∀ (a : UInt256) (g : Fin n.val → UInt256) (v : UInt256) (t : List UInt256),
      s.machineState.stack = a :: (List.ofFn g ++ v :: t) → t.length + n.val + 2 ≤ 1024 →
      Xstep (D_J (codeBytes code) 0) s
        = (if s.machineState.gasAvailable.toNat < 3 then .error .OutOfGass
           else .ok (stSwap s (v :: (List.ofFn g ++ a :: t)), .none))) :
    StepsTo I code s (m.gasBound code) m' := by
  simp only [Machine.exec] at he
  cases hv : exchange m.stack n.val with
  | none => rw [hv] at he; cases he
  | some r =>
      rw [hv] at he
      cases he
      rw [hr.stack] at hv
      obtain ⟨a, g, v, t, hs, rfl⟩ := exchange_map_split hv
      refine stepsTo_next hsize hr ho hlen (hx a g v t hs ?_) (by decide) (Nat.le_refl _)
        rfl rfl rfl rfl rfl rfl rfl
      have := hlen
      simp at this
      omega

/-- A step of the machine to a next configuration is a step of the EVM to a state at this
configuration. -/
theorem step_next {I : ExecutionEnv} {code : List Opcode} {m m' : Machine} {s : State}
    (hsize : codeSize code < 2 ^ 64) (hr : Represents I code m s)
    (h : m.step (callDataOf I) code = some (.next m')) : StepsTo I code s (m.gasBound code) m' := by
  have henv := hr.env
  subst henv
  obtain ⟨o, st', ho, he, hb⟩ := Machine.step_eq_some h
  obtain ⟨rfl, hlen⟩ := Machine.bounded_next hb
  have hdec := decode_codeBytes hsize ho hr.pc
  cases o with
  | add =>
      exact binary_stepsTo hsize hr ho rfl he hlen toNat_add
        (fun a b t hs hov => add_xstep hr.bytes rfl hdec hs hov) (by decide) (Nat.le_refl _)
        (fun _ _ => rfl)
  | mul =>
      exact binary_stepsTo hsize hr ho rfl he hlen toNat_mul
        (fun a b t hs hov => mul_xstep hr.bytes rfl hdec hs hov) (by decide) (Nat.le_refl _)
        (fun _ _ => rfl)
  | sub =>
      exact binary_stepsTo hsize hr ho rfl he hlen toNat_sub
        (fun a b t hs hov => sub_xstep hr.bytes rfl hdec hs hov) (by decide) (Nat.le_refl _)
        (fun _ _ => rfl)
  | div =>
      exact binary_stepsTo hsize hr ho rfl he hlen toNat_div
        (fun a b t hs hov => div_xstep hr.bytes rfl hdec hs hov) (by decide) (Nat.le_refl _)
        (fun _ _ => rfl)
  | mod =>
      exact binary_stepsTo hsize hr ho rfl he hlen toNat_mod
        (fun a b t hs hov => mod_xstep hr.bytes rfl hdec hs hov) (by decide) (Nat.le_refl _)
        (fun _ _ => rfl)
  | lt =>
      exact binary_stepsTo hsize hr ho rfl he hlen toNat_ltWord
        (fun a b t hs hov => lt_xstep hr.bytes rfl hdec hs hov) (by decide) (Nat.le_refl _)
        (fun _ _ => rfl)
  | gt =>
      exact binary_stepsTo hsize hr ho rfl he hlen toNat_gtWord
        (fun a b t hs hov => gt_xstep hr.bytes rfl hdec hs hov) (by decide) (Nat.le_refl _)
        (fun _ _ => rfl)
  | eq =>
      exact binary_stepsTo hsize hr ho rfl he hlen toNat_eqWord
        (fun a b t hs hov => eq_xstep hr.bytes rfl hdec hs hov) (by decide) (Nat.le_refl _)
        (fun _ _ => rfl)
  | iszero =>
      obtain ⟨a', t', hstk, hm'⟩ := Machine.unary_eq_some he
      cases hm'
      obtain ⟨a, t, hs, rfl, rfl⟩ := stack_one (hstk.symm.trans hr.stack)
      exact stepsTo_next hsize hr ho hlen
        (iszero_xstep hr.bytes rfl hdec hs (by simpa using hlen)) (by decide) (Nat.le_refl _)
        rfl rfl rfl rfl rfl rfl (by simp [stIsZero, toNat_isZero])
  | callvalue =>
      cases he
      exact stepsTo_next hsize hr ho hlen
        (callvalue_xstep hr.bytes rfl hdec rfl (by simpa [hr.stack] using hlen)) (by decide)
        (Nat.le_refl _) rfl rfl rfl rfl rfl rfl (by simp [stCallvalue, hr.callvalue, hr.stack])
  | calldataload =>
      obtain ⟨a', t', hstk, hm'⟩ := Machine.unary_eq_some he
      cases hm'
      obtain ⟨a, t, hs, rfl, rfl⟩ := stack_one (hstk.symm.trans hr.stack)
      exact stepsTo_next hsize hr ho hlen
        (calldataload_xstep hr.bytes rfl hdec hs (by simpa using hlen)) (by decide) (Nat.le_refl _)
        rfl rfl rfl rfl rfl rfl (by simp [stCalldataload, hr.calldata a])
  | calldatasize =>
      cases he
      exact stepsTo_next hsize hr ho hlen
        (calldatasize_xstep hr.bytes rfl hdec rfl (by simpa [hr.stack] using hlen)) (by decide)
        (Nat.le_refl _) rfl rfl rfl rfl rfl rfl
        (by simp [stCalldatasize, hr.calldataSize, hr.stack, toNat_ofNat])
  | pop =>
      obtain ⟨a', t', hstk, hm'⟩ := Machine.pop_eq_some he
      cases hm'
      obtain ⟨a, t, hs, rfl, rfl⟩ := stack_one (hstk.symm.trans hr.stack)
      exact stepsTo_next hsize hr ho hlen
        (pop_xstep hr.bytes rfl hdec hs (by simpa using hlen)) (by decide) (Nat.le_refl _)
        rfl rfl rfl rfl rfl rfl (by simp [stPop])
  | jumpdest =>
      cases he
      exact stepsTo_next hsize hr ho hlen
        (jumpdest_xstep hr.bytes rfl hdec (by simpa [hr.stack] using hlen)) (by decide)
        (Nat.le_refl _) rfl rfl rfl rfl rfl rfl (by simp [stJumpdest, hr.stack])
  | push0 =>
      cases he
      exact stepsTo_next hsize hr ho hlen
        (push0_xstep hr.bytes rfl hdec rfl (by simpa [hr.stack] using hlen)) (by decide)
        (Nat.le_refl _) rfl rfl rfl rfl rfl rfl (by simp [stPush0, hr.stack])
  | push w v =>
      cases he
      obtain ⟨op, hop, hne⟩ : ∃ op, (Opcode.push w v).operation = .Push op ∧ op ≠ .PUSH0 := by
        unfold Opcode.operation
        fin_cases w <;> exact ⟨_, rfl, by decide⟩
      have hdec' : decode (codeBytes code) s.machineState.pc
          = some (.Push op, some (UInt256.ofNat (v % 256 ^ (w.val + 1)), w.val + 1)) := by
        rw [hdec, hop]; rfl
      exact stepsTo_next hsize hr ho hlen
        (pushConst_xstep hr.bytes rfl hne hdec' rfl (by simpa [hr.stack] using hlen)) (by decide)
        (Nat.le_refl _) rfl rfl rfl rfl rfl rfl
        (by
          have hlt : v % 256 ^ (w.val + 1) < wordMod :=
            Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide)))
              (by rw [show wordMod = 256 ^ 32 from by decide]
                  exact Nat.pow_le_pow_right (by decide) (by omega))
          simp [stPushConst, hr.stack, toNat_ofNat, wrap256, Nat.mod_eq_of_lt hlt])
  | jump =>
      obtain ⟨a', t', k, hstk, hk, hm'⟩ := Machine.jump_eq_some he
      cases hm'
      obtain ⟨a, t, hs, rfl, rfl⟩ := stack_one (hstk.symm.trans hr.stack)
      have hjd : (D_J (codeBytes code) 0).contains a = true := by
        have := D_J_contains hk
        rwa [u256_ofNat_toNat] at this
      exact stepsTo_frame hr ho hlen
        (jump_xstep hr.bytes rfl hdec hs hjd (by simpa using hlen)) (by decide) (Nat.le_refl _)
        rfl rfl rfl rfl rfl (jumpTarget_spec hk).1.symm (by simp [stJump])
  | jumpi =>
      obtain ⟨a', b', t', hstk, hcase⟩ := Machine.jumpi_eq_some he
      obtain ⟨a, b, t, hs, rfl, rfl, rfl⟩ := stack_two (hstk.symm.trans hr.stack)
      rcases hcase with ⟨hbz, hm'⟩ | ⟨hbz, k, hk, hm'⟩
      · cases hm'
        have hb0 : b = ⟨0⟩ := uint256_toNat_eq_zero hbz
        subst hb0
        exact stepsTo_next hsize hr ho hlen
          (jumpi_nt_xstep hr.bytes rfl hdec hs (by simpa using hlen)) (by decide) (Nat.le_refl _)
          rfl rfl rfl rfl rfl rfl (by simp [stJumpiNT])
      · cases hm'
        have hjd : (D_J (codeBytes code) 0).contains a = true := by
          have := D_J_contains hk
          rwa [u256_ofNat_toNat] at this
        have hb0 : b ≠ ⟨0⟩ := fun e => hbz (by rw [e]; rfl)
        exact stepsTo_frame hr ho hlen
          (jumpi_t_xstep hr.bytes rfl hdec hs hb0 hjd (by simpa using hlen)) (by decide)
          (Nat.le_refl _) rfl rfl rfl rfl rfl (jumpTarget_spec hk).1.symm (by simp [stJumpiT])
  | sload =>
      obtain ⟨a', t', hstk, hm'⟩ := Machine.unary_eq_some he
      cases hm'
      obtain ⟨a, t, hs, rfl, rfl⟩ := stack_one (hstk.symm.trans hr.stack)
      exact stepsTo_next hsize hr ho hlen
        (sload_xstep hr.bytes rfl hdec hs (by simpa using hlen))
        (by unfold Csload; split <;> decide)
        (by
          unfold Csload
          split
          · exact (by decide : (100 : Nat) ≤ 2100)
          · exact (by decide : (2100 : Nat) ≤ 2100))
        rfl rfl rfl rfl rfl rfl
        (by
          show m.storage a.toNat :: t.map UInt256.toNat
            = List.map UInt256.toNat ((s.accountMap.get? s.executionEnv.codeOwner |>.option ⟨0⟩
                fun acc => acc.storage.getD a ⟨0⟩) :: t)
          rw [List.map_cons, hr.storage a])
  | stop => cases he
  | ret =>
      obtain ⟨_, _, _, _, _, _, hm'⟩ := Machine.ret_eq_some he
      cases hm'
  | revert =>
      obtain ⟨_, _, _, _, _, hm'⟩ := Machine.revert_eq_some he
      cases hm'
  | dup n =>
      refine dup_stepsTo hsize hr ho he hlen ?_
      fin_cases n
      · exact fun g v t hs hov => dup1_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup2_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup3_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup4_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup5_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup6_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup7_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup8_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup9_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup10_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup11_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup12_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup13_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup14_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup15_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun g v t hs hov => dup16_xstep hr.bytes rfl hdec hs (by simpa using hov)
  | swap n =>
      refine swap_stepsTo hsize hr ho he hlen ?_
      fin_cases n
      · exact fun a g v t hs hov => swap1_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap2_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap3_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap4_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap5_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap6_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap7_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap8_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap9_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap10_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap11_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap12_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap13_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap14_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap15_xstep hr.bytes rfl hdec hs (by simpa using hov)
      · exact fun a g v t hs hov => swap16_xstep hr.bytes rfl hdec hs (by simpa using hov)
  | mload =>
      obtain ⟨a', t', hstk, ha, hm'⟩ := Machine.mload_eq_some he
      cases hm'
      obtain ⟨a, t, hs, rfl, rfl⟩ := stack_one (hstk.symm.trans hr.stack)
      obtain ⟨ws, hws, hmem⟩ := hr.memory
      have halt := toNat_lt_wordMod a
      have hawlt : m.activeWords < wordMod := by
        rw [← hr.activeWords]; exact toNat_lt_wordMod _
      have hM : MachineState.M s.machineState.activeWords.toNat a.toNat 32
          = maxNat m.activeWords (a.toNat / 32 + 1) := by
        show max _ ((a.toNat + 32 + 31) / 32) = _
        rw [hr.activeWords]
        unfold maxNat
        split_ifs <;> omega
      have hMlt : maxNat m.activeWords (a.toNat / 32 + 1) < wordMod := by
        have h32 : 32 < wordMod := by decide
        unfold maxNat; split_ifs <;> omega
      have haw : (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat a.toNat 32)).toNat
          = maxNat m.activeWords (a.toNat / 32 + 1) := by
        rw [hM, toNat_ofNat, wrap256, Nat.mod_eq_of_lt hMlt]
      have hexp : memoryExpansionCost s .MLOAD
          = memoryGas (maxNat m.activeWords (a.toNat / 32 + 1)) - memoryGas m.activeWords := by
        show Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat
            s.machineState.stack[0]!.toNat 32)) - Cₘ s.machineState.activeWords = _
        rw [hs]
        show Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat a.toNat 32))
          - Cₘ s.machineState.activeWords = _
        unfold Cₘ
        rw [haw, hr.activeWords]
        rfl
      have hval : (if a.toNat ≥ s.machineState.memory.size then (⟨0⟩ : UInt256)
          else UInt256.ofNat (fromByteArrayBigEndian
            (s.machineState.memory.readWithPadding a.toNat 32))).toNat
          = memRead m.memory (a.toNat / 32) := by
        rw [hmem, hws]
        by_cases hi : a.toNat / 32 < ws.length
        · have h32a : a.toNat = 32 * (a.toNat / 32) := by omega
          have hlt : a.toNat < (wordsBytes ws).size := by rw [size_wordsBytes]; omega
          have hread : (wordsBytes ws).readWithPadding a.toNat 32 = ws[a.toNat / 32].toByteArray := by
            conv => lhs; arg 2; rw [h32a]
            exact wordsBytes_readWord ws (a.toNat / 32) hi
          rw [mloadWordValue_of_readWithPadding hlt hread]
          unfold memRead nthD
          rw [nth?_eq_getElem?, List.getElem?_map, List.getElem?_eq_getElem hi]
          rfl
        · have hge : a.toNat ≥ (wordsBytes ws).size := by rw [size_wordsBytes]; omega
          rw [if_pos hge]
          unfold memRead nthD
          rw [nth?_eq_getElem?, List.getElem?_map, List.getElem?_eq_none (by omega)]
          rfl
      refine ⟨memoryExpansionCost s .MLOAD + 3, memoryExpansionCost s .MLOAD + 3,
        stMLoad s a t, mload_xstep hr.bytes rfl hdec hs (by simpa using hlen), by omega,
        Nat.le_refl _, ?_, ?_, ?_⟩
      · unfold Machine.gasBound
        rw [ho, hstk, hexp]
        show _ ≤ 3 + _
        omega
      · show (s.machineState.gasAvailable.subNat (memoryExpansionCost s .MLOAD)).subNat 3 = _
        rw [Sat256.subNat_sub_add_of_sub_sub]
      · exact
          { env := rfl
            codeEq := hr.codeEq
            write := hr.write
            pc := pc_add hsize ho hr.pc
            stack := by
              show memRead m.memory (a.toNat / 32) :: t.map UInt256.toNat = _
              rw [stMLoad, List.map_cons, hval]
            depth := by simpa using hlen
            memory := ⟨ws, hws, hmem⟩
            memLeActive := by
              dsimp only
              have := hr.memLeActive
              unfold maxNat; split_ifs <;> omega
            activeWords := haw
            accountAt := hr.accountAt
            storageAt := hr.storageAt }
  | mstore =>
      obtain ⟨a', b', t', hstk, ha, hm'⟩ := Machine.mstore_eq_some he
      cases hm'
      obtain ⟨a, b, t, hs, rfl, rfl, rfl⟩ := stack_two (hstk.symm.trans hr.stack)
      obtain ⟨ws, hws, hmem⟩ := hr.memory
      have halt := toNat_lt_wordMod a
      have hawlt : m.activeWords < wordMod := by
        rw [← hr.activeWords]; exact toNat_lt_wordMod _
      have hM : MachineState.M s.machineState.activeWords.toNat a.toNat 32
          = maxNat m.activeWords (a.toNat / 32 + 1) := by
        show max _ ((a.toNat + 32 + 31) / 32) = _
        rw [hr.activeWords]
        unfold maxNat
        split_ifs <;> omega
      have hMlt : maxNat m.activeWords (a.toNat / 32 + 1) < wordMod := by
        have h32 : 32 < wordMod := by decide
        unfold maxNat; split_ifs <;> omega
      have haw : (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat a.toNat 32)).toNat
          = maxNat m.activeWords (a.toNat / 32 + 1) := by
        rw [hM, toNat_ofNat, wrap256, Nat.mod_eq_of_lt hMlt]
      have hexp : memoryExpansionCost s .MSTORE
          = memoryGas (maxNat m.activeWords (a.toNat / 32 + 1)) - memoryGas m.activeWords := by
        show Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat
            s.machineState.stack[0]!.toNat 32)) - Cₘ s.machineState.activeWords = _
        rw [hs]
        show Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat a.toNat 32))
          - Cₘ s.machineState.activeWords = _
        unfold Cₘ
        rw [haw, hr.activeWords]
        rfl
      refine ⟨memoryExpansionCost s .MSTORE + 3, memoryExpansionCost s .MSTORE + 3,
        stMStore s a b t, mstore_xstep hr.bytes rfl hdec hs (by simpa using hlen), by omega,
        Nat.le_refl _, ?_, ?_, ?_⟩
      · unfold Machine.gasBound
        rw [ho, hstk, hexp]
        show _ ≤ 3 + _
        omega
      · show (s.machineState.gasAvailable.subNat (memoryExpansionCost s .MSTORE)).subNat 3 = _
        rw [Sat256.subNat_sub_add_of_sub_sub]
      · exact
          { env := rfl
            codeEq := hr.codeEq
            write := hr.write
            pc := pc_add hsize ho hr.pc
            stack := rfl
            depth := by simpa using hlen
            memory := ⟨wsWrite ws (a.toNat / 32) b, by rw [wsWrite_map, hws], by
              show b.toByteArray.write 0 s.machineState.memory a.toNat 32 = _
              rw [hmem, wordsBytes_wsWrite]
              congr 1; omega⟩
            memLeActive := by
              dsimp only
              rw [length_memWrite]
              have := hr.memLeActive
              unfold maxNat; split_ifs <;> omega
            activeWords := haw
            accountAt := hr.accountAt
            storageAt := hr.storageAt }
  | sstore =>
      obtain ⟨k', v', t', hstk, hm'⟩ := Machine.sstore_eq_some he
      cases hm'
      obtain ⟨k, v, t, hs, rfl, rfl, rfl⟩ := stack_two (hstk.symm.trans hr.stack)
      obtain ⟨acc, hacc⟩ := hr.account
      refine ⟨max (Csstore s) (GasConstants.Gcallstipend + 1), Csstore s, stSStore s k v t,
        sstore_xstep hr.bytes rfl hdec hr.perm hs (by simpa using hlen),
        Reasoning.Theory.Csstore_pos s,
        Nat.le_max_left _ _, ?_, stSStore_gas s k v t, ?_⟩
      · unfold Machine.gasBound
        rw [ho]
        exact Nat.max_le.mpr
          ⟨Csstore_le s, (by decide : GasConstants.Gcallstipend + 1 ≤ 22100)⟩
      · exact
          { env := rfl
            codeEq := hr.codeEq
            write := hr.write
            pc := pc_add hsize ho hr.pc
            stack := rfl
            depth := by simpa using hlen
            memory := hr.memory
            memLeActive := hr.memLeActive
            activeWords := hr.activeWords
            accountAt := sstoreAccountMap_get?_owner_some_of_some _ _ k v hacc
            storageAt := fun j => by
              show (if j.toNat = k.toNat then v.toNat else m.storage j.toNat)
                = (((sstoreAccountMap s.executionEnv.codeOwner s.accountMap k v).get?
                      s.executionEnv.codeOwner).option (⟨0⟩ : UInt256)
                    fun acc => acc.storage.getD j ⟨0⟩).toNat
              by_cases hj : j = k
              · subst hj
                rw [if_pos rfl, sstoreAccountMap_storage_getD_self_zero_present _ _ _ _ hacc]
              · rw [if_neg (fun e => hj (u256_inj e)), hr.storage j]
                exact congrArg _ (sstoreAccountMap_storage_getD_ne _ _ j k v hj).symm }

/-! ## The end of a run -/

/-- The end of a run of the EVM with the returned words `data` and the storage `σ` of the
contract: the output `out` is the bytes of the words, and the storage of the account of the
contract in the account map `σ'` is `σ`. -/
structure Returned (I : ExecutionEnv) (data : List Nat) (σ : Nat → Nat) (σ' : AccountMap)
    (out : ByteArray) : Prop where
  data : ∃ ws : List UInt256, data = ws.map UInt256.toNat ∧ out = wordsBytes ws
  storage : ∀ k : UInt256, σ k.toNat
    = ((σ'.get? I.codeOwner).option (⟨0⟩ : UInt256) fun acc => acc.storage.getD k ⟨0⟩).toNat

/-- A step of the machine that ends the run with returned words is a step of the EVM that ends
the run with a success. -/
theorem step_returned {I : ExecutionEnv} {code : List Opcode} {m : Machine} {s : State}
    {data : List Nat} {σ : Nat → Nat}
    (hsize : codeSize code < 2 ^ 64) (hr : Represents I code m s)
    (h : m.step (callDataOf I) code = some (.returned data σ)) :
    ∃ (need : Nat) (s' : State) (out : ByteArray),
      Xstep (D_J (codeBytes code) 0) s
        = (if s.machineState.gasAvailable.toNat < need then .error .OutOfGass
           else .ok (s', .some (.success, out)))
      ∧ need ≤ m.gasBound code ∧ Returned I data σ s'.accountMap out := by
  obtain ⟨o, st', ho, he, hb⟩ := Machine.step_eq_some h
  cases Machine.bounded_returned hb
  have hdec := decode_codeBytes hsize ho hr.pc
  rcases Machine.exec_returned he with rfl | rfl
  · cases he
    refine ⟨0, stStop s, ByteArray.empty, ?_, Nat.zero_le _, ⟨[], rfl, rfl⟩, hr.storageAt⟩
    rw [if_neg (Nat.not_lt_zero _)]
    exact stop_xstep hr.bytes rfl hdec rfl hr.depth
  · obtain ⟨a', b', t', hstk, ha, hb', hm'⟩ := Machine.ret_eq_some he
    cases hm'
    obtain ⟨a, b, t, hs, rfl, rfl, rfl⟩ := stack_two (hstk.symm.trans hr.stack)
    obtain ⟨ws, hws, hmem⟩ := hr.memory
    have hdepth : t.length ≤ 1024 := by
      have := hr.depth; rw [hs] at this; simp at this; omega
    have hbound : memoryExpansionCost s .RETURN ≤ m.gasBound code := by
      unfold Machine.gasBound
      rw [ho, hstk]
      show Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat
          s.machineState.stack[0]!.toNat s.machineState.stack[1]!.toNat))
        - Cₘ s.machineState.activeWords ≤ _
      rw [hs]
      show Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat))
        - Cₘ s.machineState.activeWords ≤
        if b.toNat = 0 then 0
        else memoryGas (maxNat m.activeWords (a.toNat / 32 + b.toNat / 32))
          - memoryGas m.activeWords
      by_cases hb0 : b.toNat = 0
      · rw [if_pos hb0, hb0]
        show Cₘ (UInt256.ofNat s.machineState.activeWords.toNat) - Cₘ s.machineState.activeWords ≤ 0
        rw [u256_ofNat_toNat, Nat.sub_self]
      · rw [if_neg hb0]
        have halt := toNat_lt_wordMod a
        have hblt := toNat_lt_wordMod b
        have hawlt : m.activeWords < wordMod := by
          rw [← hr.activeWords]; exact toNat_lt_wordMod _
        have hM : MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat =
            maxNat m.activeWords (a.toNat / 32 + b.toNat / 32) := by
          unfold MachineState.M
          split
          · omega
          · rw [hr.activeWords]
            unfold maxNat; split_ifs <;> omega
        have hMlt : maxNat m.activeWords (a.toNat / 32 + b.toNat / 32) < wordMod := by
          unfold maxNat; split_ifs <;> omega
        have haw : (UInt256.ofNat
            (MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat)).toNat =
            maxNat m.activeWords (a.toNat / 32 + b.toNat / 32) := by
          rw [hM, toNat_ofNat, wrap256, Nat.mod_eq_of_lt hMlt]
        unfold Cₘ
        rw [haw, hr.activeWords]
        exact Nat.le_refl _
    refine ⟨memoryExpansionCost s .RETURN, stReturn s a b t, _,
      return_xstep hr.bytes rfl hdec hs hdepth, hbound,
      ⟨wsSlice ws (a.toNat / 32) (b.toNat / 32), by rw [hws, wsSlice_map], ?_⟩, hr.storageAt⟩
    rw [hmem]
    conv => lhs; arg 2; rw [show a.toNat = 32 * (a.toNat / 32) by omega]
    conv => lhs; arg 3; rw [show b.toNat = 32 * (b.toNat / 32) by omega]
    exact (wordsBytes_wsSlice ws (a.toNat / 32) (b.toNat / 32)).symm

/-- A step of the machine that ends the run with a revert is a step of the EVM that ends the
run with a revert and no output. -/
theorem step_reverted {I : ExecutionEnv} {code : List Opcode} {m : Machine} {s : State}
    (hsize : codeSize code < 2 ^ 64) (hr : Represents I code m s)
    (h : m.step (callDataOf I) code = some .reverted) :
    ∃ (need : Nat) (s' : State),
      Xstep (D_J (codeBytes code) 0) s
        = (if s.machineState.gasAvailable.toNat < need then .error .OutOfGass
           else .ok (s', .some (.revert, ByteArray.empty)))
      ∧ need ≤ m.gasBound code := by
  obtain ⟨o, st', ho, he, hb⟩ := Machine.step_eq_some h
  cases Machine.bounded_reverted hb
  have hdec := decode_codeBytes hsize ho hr.pc
  cases Machine.exec_reverted he
  obtain ⟨a', b', t', hstk, hb', -⟩ := Machine.revert_eq_some he
  obtain ⟨a, b, t, hs, rfl, rfl, rfl⟩ := stack_two (hstk.symm.trans hr.stack)
  have hdepth : t.length ≤ 1024 := by
    have := hr.depth; rw [hs] at this; simp at this; omega
  have hexp : memoryExpansionCost s .REVERT = 0 := by
    show Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat
        s.machineState.stack[0]!.toNat s.machineState.stack[1]!.toNat))
      - Cₘ s.machineState.activeWords = _
    rw [hs]
    show Cₘ (UInt256.ofNat (MachineState.M s.machineState.activeWords.toNat a.toNat b.toNat))
      - Cₘ s.machineState.activeWords = _
    rw [hb']
    show Cₘ (UInt256.ofNat s.machineState.activeWords.toNat) - _ = _
    rw [u256_ofNat_toNat, Nat.sub_self]
  have hx := revert_xstep hr.bytes rfl hdec hs hdepth
  rw [hb', byteArray_readWithPadding_zero] at hx
  exact ⟨memoryExpansionCost s .REVERT, stRevert s a b t, hx, by rw [hexp]; exact Nat.zero_le _⟩

/-! ## Runs -/

/-- `Reached bytes g s0 B P`: the run of the EVM from `s0` with the gas `g` comes to a state
with the property `P` after a use of at most `B` of the gas, or the gas is below `B` and the run
has no gas left. -/
def Reached (bytes : ByteArray) (g : Sat256) (s0 : State) (B : Nat) (P : State → Prop) : Prop :=
  (g.toNat < B ∧ X (g.toNat + 1) (D_J bytes 0) s0 = .error .OutOfGass)
  ∨ ∃ (s : State) (k C : Nat),
      X (g.toNat + 1) (D_J bytes 0) s0 = X (g.toNat + 1 - k) (D_J bytes 0) s
      ∧ s.machineState.gasAvailable = g.subNat C ∧ k ≤ C ∧ C ≤ g.toNat ∧ C ≤ B ∧ P s

theorem Reached.start {bytes : ByteArray} {s0 : State} {P : State → Prop} (hP : P s0) :
    Reached bytes s0.machineState.gasAvailable s0 0 P :=
  .inr ⟨s0, 0, 0, rfl, rfl, Nat.le_refl _, Nat.zero_le _, Nat.le_refl _, hP⟩

/-- A step of the EVM from each state with the property `P` to a state with the property `Q`
takes a run that reaches `P` to a run that reaches `Q`. -/
theorem Reached.step {bytes : ByteArray} {g : Sat256} {s0 : State} {B bound : Nat}
    {P Q : State → Prop} (h : Reached bytes g s0 B P)
    (hstep : ∀ s, P s → ∃ (need cost : Nat) (s' : State),
      Xstep (D_J bytes 0) s
        = (if s.machineState.gasAvailable.toNat < need then .error .OutOfGass
           else .ok (s', .none))
      ∧ 1 ≤ cost ∧ cost ≤ need ∧ need ≤ bound
      ∧ s'.machineState.gasAvailable = s.machineState.gasAvailable.subNat cost ∧ Q s') :
    Reached bytes g s0 (B + bound) Q := by
  rcases h with ⟨hlt, hoog⟩ | ⟨s, k, C, hX, hgas, hk, hC, hB, hP⟩
  · exact .inl ⟨by omega, hoog⟩
  · obtain ⟨need, cost, s', hx, h1, hcn, hnb, hgas', hQ⟩ := hstep s hP
    by_cases hg : g.toNat < C + need
    · exact .inl ⟨by omega, hX.trans (stepOOG hgas hx hk hC hg)⟩
    · refine .inr ⟨s', k + 1, C + cost, hX.trans (stepContinue hgas hx hk (by omega)), ?_,
        by omega, by omega, by omega, hQ⟩
      rw [hgas', hgas, Sat256.subNat_sub_add_of_sub_sub]

/-- A run of the machine between two configurations is a run of the EVM between states at
these configurations. -/
theorem reaches_evm {I : ExecutionEnv} {code : List Opcode} {m m' : Machine} {c : Nat}
    (hsize : codeSize code < 2 ^ 64) (h : Machine.Reaches (callDataOf I) code m c m')
    {g : Sat256} {s0 : State} {B : Nat}
    (hr : Reached (codeBytes code) g s0 B (Represents I code m)) :
    Reached (codeBytes code) g s0 (B + c) (Represents I code m') := by
  induction h generalizing B with
  | refl m => exact hr
  | step hs _ ih =>
      rw [← Nat.add_assoc]
      exact ih (hr.step fun s hP => step_next hsize hP hs)

/-- The end of a run of the EVM from `s0` with the gas `g`: a success with the returned words
and the storage of the contract, or a revert with no output. -/
def EndsAt (I : ExecutionEnv) (code : List Opcode) (g : Sat256) (s0 : State) :
    Option (List Nat × (Nat → Nat)) → Prop
  | some (data, σ) =>
      ∃ (s' : State) (out : ByteArray),
        X (g.toNat + 1) (D_J (codeBytes code) 0) s0 = .ok (.success s' out)
          ∧ Returned I data σ s'.accountMap out
  | none =>
      ∃ gas, X (g.toNat + 1) (D_J (codeBytes code) 0) s0 = .ok (.revert gas ByteArray.empty)

/-- A step with less gas than it needs ends the iteration with no gas left. -/
theorem X_outOfGas {vj : Array UInt256} {s : State} {f need : Nat}
    {y : Except EVM.ExecutionException (State × Option (HaltCause × ByteArray))}
    (hx : Xstep vj s
      = (if s.machineState.gasAvailable.toNat < need then .error .OutOfGass else y))
    (hlt : s.machineState.gasAvailable.toNat < need) :
    X (f + 1) vj s = .error .OutOfGass :=
  Xstep_X_X_except f s vj _ (by rw [hx, if_pos hlt])

/-- A run of the machine to its end is a run of the EVM to the same end, or the gas is below
the bound of the run and the EVM has no gas left. -/
theorem ends_reached {I : ExecutionEnv} {code : List Opcode} {m : Machine} {c : Nat}
    {r : Option (List Nat × (Nat → Nat))}
    (hsize : codeSize code < 2 ^ 64) (h : Machine.Ends (callDataOf I) code m c r)
    {g : Sat256} {s0 : State} {B : Nat}
    (hr : Reached (codeBytes code) g s0 B (Represents I code m)) :
    (g.toNat < B + c ∧ X (g.toNat + 1) (D_J (codeBytes code) 0) s0 = .error .OutOfGass)
      ∨ EndsAt I code g s0 r := by
  induction h generalizing B with
  | step hs _ ih =>
      rw [← Nat.add_assoc]
      exact ih (hr.step fun s hP => step_next hsize hP hs)
  | @returned m data σ hs =>
      rcases hr with ⟨hlt, hoog⟩ | ⟨s, k, C, hX, hgas, hk, hC, hB, hP⟩
      · exact .inl ⟨by omega, hoog⟩
      · obtain ⟨need, s', out, hx, hnb, hret⟩ := step_returned hsize hP hs
        have hfuel : g.toNat + 1 - k = (g.toNat - k) + 1 := by omega
        have hgn : s.machineState.gasAvailable.toNat = g.toNat - C := by rw [hgas]; rfl
        by_cases hg : g.toNat < C + need
        · exact .inl ⟨by omega, by
            rw [hX, hfuel]; exact X_outOfGas hx (by rw [hgn]; omega)⟩
        · exact .inr ⟨s', out, hX.trans (stepHaltSuccess hgas hx hk (by omega)), hret⟩
  | @reverted m hs =>
      rcases hr with ⟨hlt, hoog⟩ | ⟨s, k, C, hX, hgas, hk, hC, hB, hP⟩
      · exact .inl ⟨by omega, hoog⟩
      · obtain ⟨need, s', hx, hnb⟩ := step_reverted hsize hP hs
        have hfuel : g.toNat + 1 - k = (g.toNat - k) + 1 := by omega
        have hgn : s.machineState.gasAvailable.toNat = g.toNat - C := by rw [hgas]; rfl
        by_cases hg : g.toNat < C + need
        · exact .inl ⟨by omega, by
            rw [hX, hfuel]; exact X_outOfGas hx (by rw [hgn]; omega)⟩
        · exact .inr ⟨_, hX.trans (stepHaltRevert hgas hx hk (by omega))⟩

/-- A run of a program on the machine and its run on the EVM. The state `s0` of the EVM is at
the first configuration `m` of the run of the machine, with the gas `g`. The EVM comes to the
end of the run of the machine, or the gas is below the bound `c` of the run and the EVM has no
gas left. -/
theorem ends_evm {I : ExecutionEnv} {code : List Opcode} {m : Machine} {c : Nat}
    {r : Option (List Nat × (Nat → Nat))} {s0 : State}
    (hsize : codeSize code < 2 ^ 64) (h : Machine.Ends (callDataOf I) code m c r)
    (hr : Represents I code m s0) :
    (s0.machineState.gasAvailable.toNat < c ∧
        X (s0.machineState.gasAvailable.toNat + 1) (D_J (codeBytes code) 0) s0
          = .error .OutOfGass)
      ∨ EndsAt I code s0.machineState.gasAvailable s0 r := by
  have := ends_reached hsize h (Reached.start (bytes := codeBytes code) hr)
  rwa [Nat.zero_add] at this

/-- The EVM with a gas of at least the bound of a run of the machine comes to the end of this
run. -/
theorem ends_evm_of_gas {I : ExecutionEnv} {code : List Opcode} {m : Machine} {c : Nat}
    {r : Option (List Nat × (Nat → Nat))} {s0 : State}
    (hsize : codeSize code < 2 ^ 64) (h : Machine.Ends (callDataOf I) code m c r)
    (hr : Represents I code m s0) (hgas : c ≤ s0.machineState.gasAvailable.toNat) :
    EndsAt I code s0.machineState.gasAvailable s0 r := by
  rcases ends_evm hsize h hr with ⟨hlt, _⟩ | hend
  · omega
  · exact hend

/-! ## The run of a call -/

/-- The storage of an account of an account map, by the number of the slot. -/
def storageOf (σ : AccountMap) (a : AccountAddress) : Nat → Nat :=
  fun k => ((σ.get? a).option (⟨0⟩ : UInt256)
    fun acc => acc.storage.getD (UInt256.ofNat k) ⟨0⟩).toNat

/-- The first configuration of the run of a call: the first opcode, no words on the stack, no
words in the memory, and the storage of the account of the contract. -/
def entry (σ : AccountMap) (I : ExecutionEnv) : Machine :=
  { pc := 0, stack := [], memory := [], activeWords := 0, storage := storageOf σ I.codeOwner }

/-- The first state of the code execution function `Ξ` is at the first configuration of the
run. -/
theorem represents_initState {code : List Opcode} {σ σ₀ : AccountMap} {g : Sat256}
    {A : Substate} {I : ExecutionEnv} (hcode : I.code = codeBytes code) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc) :
    Represents I code (entry σ I) (initState σ σ₀ g A I) where
  env := rfl
  codeEq := hcode
  write := hperm
  pc := by
    show _ = offset code 0
    rw [offset_zero]
    rfl
  stack := rfl
  depth := Nat.zero_le _
  memory := ⟨[], rfl, rfl⟩
  memLeActive := Nat.le_refl 0
  activeWords := rfl
  accountAt := hacc
  storageAt := fun k => by
    show ((σ.get? I.codeOwner).option (⟨0⟩ : UInt256)
        fun acc => acc.storage.getD (UInt256.ofNat k.toNat) ⟨0⟩).toNat = _
    rw [u256_ofNat_toNat]
    rfl

/-- The end of the code execution function `Ξ`: a success with the returned words and the
storage of the contract, or a revert with no output. -/
def XiEnds (I : ExecutionEnv) (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) :
    Option (List Nat × (Nat → Nat)) → Prop
  | some (data, st) =>
      ∃ (σ' : AccountMap) (g' : UInt256) (A' : Substate) (out : ByteArray),
        Ξ σ σ₀ g A I = .ok (.success (σ', g', A') out) ∧ Returned I data st σ' out
  | none => ∃ g', Ξ σ σ₀ g A I = .ok (.revert g' ByteArray.empty)

/-- The code execution function `Ξ` of the EVM on the bytes of a program. The call starts at the
first opcode with no words on the stack and no words in the memory, in an account map with the
account of the contract and in an execution environment that can write the storage. For a run
of the machine from the first configuration to its end with the bound `c` of its gas, `Ξ` comes
to the same end, or the gas is below `c` and `Ξ` has no gas left. -/
theorem Xi_ends {code : List Opcode} {σ σ₀ : AccountMap} {A : Substate} {I : ExecutionEnv}
    {g : UInt256} {c : Nat} {r : Option (List Nat × (Nat → Nat))}
    (hsize : codeSize code < 2 ^ 64) (hcode : I.code = codeBytes code) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc)
    (h : Machine.Ends (callDataOf I) code (entry σ I) c r) :
    (g.toNat < c ∧ Ξ σ σ₀ g A I = .error .OutOfGass) ∨ XiEnds I σ σ₀ g A r := by
  have hrep := represents_initState (σ₀ := σ₀) (g := .ofUInt256 g) (A := A) hcode hperm hacc
  rcases ends_evm hsize h hrep with ⟨hlt, hoog⟩ | hend
  · exact .inl ⟨hlt, Xi_error_of_X (by rw [hcode]; exact hoog)⟩
  · refine .inr ?_
    cases r with
    | none =>
        obtain ⟨g', hX⟩ := hend
        exact ⟨g', Xi_revert_of_X (by rw [hcode]; exact hX)⟩
    | some p =>
        obtain ⟨data, st⟩ := p
        obtain ⟨s', out, hX, hret⟩ := hend
        exact ⟨_, _, _, out, Xi_success_of_X (by rw [hcode]; exact hX), hret⟩

/-- `Ξ` with a gas of at least the bound of a run of the machine comes to the end of this
run. -/
theorem Xi_ends_of_gas {code : List Opcode} {σ σ₀ : AccountMap} {A : Substate}
    {I : ExecutionEnv} {g : UInt256} {c : Nat} {r : Option (List Nat × (Nat → Nat))}
    (hsize : codeSize code < 2 ^ 64) (hcode : I.code = codeBytes code) (hperm : I.perm = true)
    (hacc : ∃ acc, σ.get? I.codeOwner = some acc)
    (h : Machine.Ends (callDataOf I) code (entry σ I) c r) (hgas : c ≤ g.toNat) :
    XiEnds I σ σ₀ g A r := by
  rcases Xi_ends (σ₀ := σ₀) (A := A) (g := g) hsize hcode hperm hacc h with ⟨hlt, _⟩ | hend
  · omega
  · exact hend

end Sonatina
