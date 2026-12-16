import Init

/-!
# EVM opcodes and their bytes

`Opcode` is the list of the EVM opcodes that the backend emits. A program is a list of
opcodes, and `encode` gives its bytes: the byte of each opcode, and for a `PUSH` the bytes of
its value after it, the most significant byte first.

`offset code k` is the position of the first byte of opcode `k`, and `indexAt code a` is the
opcode whose first byte is at the position `a`. A jump goes to a position, and the positions
of the `JUMPDEST` opcodes are its valid targets.

Reference: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Appendix H.2 (the instruction set).
-/

set_option autoImplicit false

namespace Sonatina

universe u

/-- Axiom-free list lookup by index (avoids `GetElem?`'s `propext` dependency in Lean 4). -/
def nth? {α : Type u} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth? xs n

/-- Axiom-free list lookup with a default value. -/
def nthD {α : Type u} (xs : List α) (n : Nat) (d : α) : α :=
  match nth? xs n with
  | some x => x
  | none => d

@[simp] theorem nth?_eq_getElem? {α : Type u} (xs : List α) (n : Nat) :
    nth? xs n = xs[n]? := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ k => simpa [nth?] using ih k

/-- The EVM opcodes of the backend. `push w v` is `PUSH(w + 1)` with the value `v` modulo
`256 ^ (w + 1)`, `dup n` is `DUP(n + 1)`, and `swap n` is `SWAP(n + 1)`. -/
inductive Opcode where
  | stop
  | add
  | mul
  | sub
  | div
  | mod
  | lt
  | gt
  | eq
  | iszero
  | callvalue
  | calldataload
  | calldatasize
  | pop
  | mload
  | mstore
  | sload
  | sstore
  | jump
  | jumpi
  | jumpdest
  | push0
  | push (width : Fin 32) (value : Nat)
  | dup (n : Fin 16)
  | swap (n : Fin 16)
  | ret
  | revert
  deriving DecidableEq

/-- Accumulator helper for big-endian byte encoding (tail-recursive, O(w)). -/
def beBytesAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | w + 1, v, acc => beBytesAux w (v / 256) (UInt8.ofNat (v % 256) :: acc)

/-- The `w` bytes of `v` modulo `256 ^ w`, the most significant byte first. -/
def beBytes (w v : Nat) : List UInt8 :=
  beBytesAux w v []

namespace Opcode

/-- The byte of an opcode. -/
def byte : Opcode → UInt8
  | .stop => 0x00
  | .add => 0x01
  | .mul => 0x02
  | .sub => 0x03
  | .div => 0x04
  | .mod => 0x06
  | .lt => 0x10
  | .gt => 0x11
  | .eq => 0x14
  | .iszero => 0x15
  | .callvalue => 0x34
  | .calldataload => 0x35
  | .calldatasize => 0x36
  | .pop => 0x50
  | .mload => 0x51
  | .mstore => 0x52
  | .sload => 0x54
  | .sstore => 0x55
  | .jump => 0x56
  | .jumpi => 0x57
  | .jumpdest => 0x5b
  | .push0 => 0x5f
  | .push w _ => UInt8.ofNat (0x60 + w.val)
  | .dup n => UInt8.ofNat (0x80 + n.val)
  | .swap n => UInt8.ofNat (0x90 + n.val)
  | .ret => 0xf3
  | .revert => 0xfd

/-- The number of the bytes of the value of an opcode after its byte. -/
def width : Opcode → Nat
  | .stop => 0
  | .add => 0
  | .mul => 0
  | .sub => 0
  | .div => 0
  | .mod => 0
  | .lt => 0
  | .gt => 0
  | .eq => 0
  | .iszero => 0
  | .callvalue => 0
  | .calldataload => 0
  | .calldatasize => 0
  | .pop => 0
  | .mload => 0
  | .mstore => 0
  | .sload => 0
  | .sstore => 0
  | .jump => 0
  | .jumpi => 0
  | .jumpdest => 0
  | .push0 => 0
  | .push w _ => w.val + 1
  | .dup _ => 0
  | .swap _ => 0
  | .ret => 0
  | .revert => 0

/-- The value of an opcode: the value of a `PUSH`, and `0` for each other opcode. -/
def value : Opcode → Nat
  | .stop => 0
  | .add => 0
  | .mul => 0
  | .sub => 0
  | .div => 0
  | .mod => 0
  | .lt => 0
  | .gt => 0
  | .eq => 0
  | .iszero => 0
  | .callvalue => 0
  | .calldataload => 0
  | .calldatasize => 0
  | .pop => 0
  | .mload => 0
  | .mstore => 0
  | .sload => 0
  | .sstore => 0
  | .jump => 0
  | .jumpi => 0
  | .jumpdest => 0
  | .push0 => 0
  | .push _ v => v
  | .dup _ => 0
  | .swap _ => 0
  | .ret => 0
  | .revert => 0

/-- The bytes of an opcode: its byte, and the bytes of its value. -/
def bytes (o : Opcode) : List UInt8 := o.byte :: beBytes o.width o.value

/-- The number of the bytes of an opcode. -/
def size (o : Opcode) : Nat := o.width + 1

end Opcode

/-- The bytes of a program. -/
def encode : List Opcode → List UInt8
  | [] => []
  | o :: code => o.bytes ++ encode code

/-- The bytes of a program as a byte array: the code of an account of the EVM. -/
def codeBytes (code : List Opcode) : ByteArray := ⟨(encode code).toArray⟩

/-- The number of the bytes of a program. -/
def codeSize : List Opcode → Nat
  | [] => 0
  | o :: code => o.size + codeSize code

/-- The position of the first byte of opcode `k` of a program. -/
def offset : List Opcode → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | o :: code, k + 1 => o.size + offset code k

/-- The opcode of a program whose first byte is at the position `a`. -/
def indexAt : List Opcode → Nat → Option Nat
  | [], _ => none
  | _ :: _, 0 => some 0
  | o :: code, a + 1 =>
      if o.size ≤ a + 1 then (indexAt code (a + 1 - o.size)).map (· + 1) else none

/-- The opcode at a valid target of a jump to the position `a`: the opcode at this position is
a `JUMPDEST`. -/
def jumpTarget (code : List Opcode) (a : Nat) : Option Nat :=
  match indexAt code a with
  | none => none
  | some k => if nth? code k = some .jumpdest then some k else none

theorem length_beBytesAux : ∀ (w v : Nat) (acc : List UInt8),
    (beBytesAux w v acc).length = w + acc.length
  | 0, _, acc => (Nat.zero_add acc.length).symm
  | w + 1, v, acc => by
      rw [beBytesAux, length_beBytesAux w (v / 256) (UInt8.ofNat (v % 256) :: acc),
        List.length_cons]
      exact (Nat.succ_add _ _).symm

theorem length_beBytes (w v : Nat) : (beBytes w v).length = w := by
  rw [beBytes, length_beBytesAux, List.length_nil, Nat.add_zero]

theorem Opcode.length_bytes (o : Opcode) : o.bytes.length = o.size := by
  rw [Opcode.bytes, List.length_cons, length_beBytes, Opcode.size]

theorem length_encode : ∀ code : List Opcode, (encode code).length = codeSize code
  | [] => rfl
  | o :: code => by
      have length (xs : List UInt8) :
          (xs ++ encode code).length = xs.length + (encode code).length := by
        induction xs with
        | nil => exact (Nat.zero_add _).symm
        | cons x xs ih => rw [List.cons_append, List.length_cons, ih, List.length_cons, Nat.succ_add]
      rw [encode, length, o.length_bytes, length_encode code, codeSize]

/-- The bytes of a program from the position of opcode `k` are the bytes of this opcode and the
bytes of the opcodes after it. -/
theorem drop_offset_encode : ∀ (code : List Opcode) (k : Nat) (o : Opcode),
    nth? code k = some o →
    (encode code).drop (offset code k) = o.bytes ++ encode (code.drop (k + 1))
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | o' :: code, k + 1, o, h => by
      have ih := drop_offset_encode code k o h
      show ((o'.bytes ++ encode code).drop (o'.size + offset code k)) = _
      rw [← o'.length_bytes, List.drop_length_add_append]
      exact ih

theorem offset_add_size_le : ∀ (code : List Opcode) (k : Nat) (o : Opcode),
    nth? code k = some o → offset code k + o.size ≤ codeSize code
  | [], _, _, h => by cases h
  | o' :: code, 0, _, h => by
      cases h
      show 0 + o'.size ≤ o'.size + codeSize code
      omega
  | o' :: code, k + 1, o, h => by
      have ih := offset_add_size_le code k o h
      show o'.size + offset code k + o.size ≤ o'.size + codeSize code
      omega

theorem offset_zero (code : List Opcode) : offset code 0 = 0 := by cases code <;> rfl

theorem offset_succ : ∀ (code : List Opcode) (k : Nat) (o : Opcode), nth? code k = some o →
    offset code (k + 1) = offset code k + o.size
  | [], _, _, h => by cases h
  | o' :: code, 0, _, h => by
      cases h
      cases code with
      | nil => show o'.size + 0 = 0 + o'.size; omega
      | cons _ _ => show o'.size + 0 = 0 + o'.size; omega
  | o' :: code, k + 1, o, h => by
      have ih := offset_succ code k o h
      show o'.size + offset code (k + 1) = o'.size + offset code k + o.size
      omega

/-- A program with opcode `j` has each opcode before it. -/
theorem nth?_of_le : ∀ (code : List Opcode) (k j : Nat) (o : Opcode),
    k ≤ j → nth? code j = some o → ∃ o', nth? code k = some o'
  | [], _, _, _, _, h => by cases h
  | o' :: _, 0, _, _, _, _ => ⟨o', rfl⟩
  | _ :: code, k + 1, j + 1, o, hle, h => nth?_of_le code k j o (Nat.le_of_succ_le_succ hle) h

private theorem cancelSize (sz a : Nat) : sz + a - sz = a := by
  induction sz with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ n ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

/-- The opcode that `indexAt` gives for a position has its first byte at this position. -/
theorem indexAt_spec : ∀ (code : List Opcode) (a k : Nat), indexAt code a = some k →
    offset code k = a ∧ ∃ o, nth? code k = some o
  | [], _, _, h => by cases h
  | o :: _, 0, _, h => by cases h; exact ⟨rfl, o, rfl⟩
  | o :: code, a + 1, k, h => by
      rw [indexAt] at h
      split at h
      · rename_i le
        cases hi : indexAt code (a + 1 - o.size) with
        | none => rw [hi] at h; cases h
        | some k' =>
            rw [hi] at h
            cases h
            obtain ⟨hoff, o', ho'⟩ := indexAt_spec code _ k' hi
            refine ⟨?_, o', ho'⟩
            show o.size + offset code k' = a + 1
            obtain ⟨n, hn⟩ := Nat.le.dest le
            rw [hoff, ← hn, cancelSize]
      · cases h

/-- Every instruction has strictly positive byte size. -/
theorem Opcode.size_pos (o : Opcode) : 0 < o.size := by
  rw [Opcode.size]
  exact Nat.succ_pos _

/-- `indexAt` is the left-inverse of `offset` at every valid instruction index. -/
theorem indexAt_offset : ∀ (code : List Opcode) (k : Nat) (o : Opcode),
    nth? code k = some o → indexAt code (offset code k) = some k
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | o' :: code, k + 1, o, h => by
      have hnth : nth? code k = some o := h
      have ih := indexAt_offset code k o hnth
      have hoff : offset (o' :: code) (k + 1) = o'.size + offset code k := rfl
      rw [hoff, Opcode.size, Nat.succ_add, indexAt, Nat.add_right_comm o'.width _ 1,
        Opcode.size, if_pos (Nat.le_add_right _ _), cancelSize, ih]
      rfl

/-- A valid target of a jump is the position of the first byte of a `JUMPDEST`. -/
theorem jumpTarget_spec {code : List Opcode} {a k : Nat} (h : jumpTarget code a = some k) :
    offset code k = a ∧ nth? code k = some .jumpdest := by
  unfold jumpTarget at h
  cases hi : indexAt code a with
  | none => rw [hi] at h; cases h
  | some k' =>
      rw [hi] at h
      dsimp only at h
      split at h
      · rename_i hj
        cases h
        exact ⟨(indexAt_spec code a _ hi).1, hj⟩
      · cases h

end Sonatina
