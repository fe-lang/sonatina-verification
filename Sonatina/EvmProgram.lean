import Sonatina.EvmMachine
import Sonatina.EvmTarget

/-!
# Runs of the machine on a part of a program

`CodeAt code p frag` says that the opcodes `frag` are the opcodes of the program `code` from
the index `p`. `Machine.Goes` is a run of the machine with some bound of the gas. Each opcode of
the backend has a lemma for its step at an index of the program (`Machine.goes_push`,
`Machine.goes_dup`, `Machine.goes_lt`, `Machine.goes_mstore`, …), the three opcodes that end
the run have a lemma for the end (`Machine.ends_stop`, `Machine.ends_return`,
`Machine.ends_revert`), and three sequences have a lemma for their run:

- a `PUSH` of an address and a `JUMP`, with the step of the `JUMPDEST` at the address
  (`Machine.goes_goto`);
- a `PUSH` of an address and a `JUMPI`, with the step of the `JUMPDEST` on a flag that is not
  zero (`Machine.goes_iftrue_taken`, `Machine.goes_iftrue_skipped`);
- two `PUSH0` and a `REVERT` (`Machine.ends_push0_revert`).

`shuffle n srcs` synthesizes in-place `DUP`, `SWAP`, and `POP` code that replaces the top `n`
words `st` of the stack by the words `gather st srcs`, dropping dead/surplus words before
duplicating so peak stack depth stays within `max n srcs.length` whenever all indices fit in
`DUP16`/`SWAP16` reach, and validates the sequence with the symbolic stack evaluator `runSym`
and peak tracker `peakSym`. The constructive run of the code is `shuffle_stackRun` of
`Sonatina.EvmStackRun`.

Reference: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Section 9 (the execution model) and Appendix H.2.
-/

set_option autoImplicit false

namespace Sonatina

/-! ### Lists -/

/-- An element of the second part of a list, at its index after the length of the first. -/
theorem nth?_append_add {α : Type} : ∀ (xs ys : List α) (i : Nat),
    nth? (xs ++ ys) (xs.length + i) = nth? ys i
  | [], ys, i => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: xs, ys, i => by
      rw [List.cons_append, List.length_cons, Nat.add_right_comm]
      exact nth?_append_add xs ys i

/-- An element of the first part of a list is the element of the list at the same index. -/
theorem nth?_append_of_some {α : Type} : ∀ {xs : List α} {i : Nat} {x : α} (ys : List α),
    nth? xs i = some x → nth? (xs ++ ys) i = some x
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, _, h => h
  | _ :: xs, i + 1, _, ys, h => nth?_append_of_some (xs := xs) ys h

/-- At an index below the length, `nth?` gives the element of `nthD`. -/
theorem nth?_nthD {α : Type} : ∀ (xs : List α) (i : Nat) (d : α), i < xs.length →
    nth? xs i = some (nthD xs i d)
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, i + 1, d, h => nth?_nthD xs i d (Nat.lt_of_succ_lt_succ h)

/-- The write of the element after the first part of a list. -/
theorem set_append_length {α : Type} : ∀ (xs : List α) (x y : α) (ys : List α),
    (xs ++ x :: ys).set xs.length y = xs ++ y :: ys
  | [], _, _, _ => rfl
  | a :: xs, x, y, ys => congrArg (a :: ·) (set_append_length xs x y ys)

/-- The exchange of the first word of a stack with the word after the next `t.length` words. -/
theorem exchange_append (a : Nat) (t : List Nat) (x : Nat) (u : List Nat) :
    exchange (a :: (t ++ x :: u)) t.length = some (x :: (t ++ a :: u)) := by
  show (nth? (t ++ x :: u) t.length).map (fun v => v :: (t ++ x :: u).set t.length a) = _
  rw [nth?_append_length, set_append_length]
  rfl

/-- `exchange_append` at a number `n` that is the length of `t`. -/
theorem exchange_append_of_length {a : Nat} {t : List Nat} {x : Nat} {u : List Nat} {n : Nat}
    (h : t.length = n) : exchange (a :: (t ++ x :: u)) n = some (x :: (t ++ a :: u)) :=
  h ▸ exchange_append a t x u

/-! ### Parts of a program -/

/-- The opcodes `frag` are the opcodes of the program `code` from the index `p`. -/
def CodeAt (code : List Opcode) (p : Nat) (frag : List Opcode) : Prop :=
  ∃ pre post, code = pre ++ frag ++ post ∧ pre.length = p

namespace CodeAt

variable {code : List Opcode} {p : Nat}

/-- The opcode `i` of the part is the opcode `p + i` of the program. -/
theorem nth {frag : List Opcode} (h : CodeAt code p frag) {i : Nat} {o : Opcode}
    (hi : nth? frag i = some o) : nth? code (p + i) = some o := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  rw [List.append_assoc, nth?_append_add]
  exact nth?_append_of_some post hi

/-- The first opcode of the part is the opcode `p` of the program. -/
theorem head {o : Opcode} {frag : List Opcode} (h : CodeAt code p (o :: frag)) :
    nth? code p = some o :=
  h.nth (i := 0) rfl

/-- The first of two parts in sequence is at the index of the sequence. -/
theorem left {a b : List Opcode} (h : CodeAt code p (a ++ b)) : CodeAt code p a := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre, b ++ post, by simp only [List.append_assoc], rfl⟩

/-- The second of two parts in sequence is at the index after the first. -/
theorem right {a b : List Opcode} (h : CodeAt code p (a ++ b)) :
    CodeAt code (p + a.length) b := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  exact ⟨pre ++ a, post, by simp only [List.append_assoc], List.length_append⟩

/-- The opcodes after the first opcode of the part are at the next index. -/
theorem tail {o : Opcode} {frag : List Opcode} (h : CodeAt code p (o :: frag)) :
    CodeAt code (p + 1) frag :=
  right (a := [o]) h

end CodeAt

/-! ### Runs with some bound of the gas -/

namespace Machine

/-- The program goes from `m` to `m'`, with some bound of the gas. -/
def Goes (cd : CallData) (code : List Opcode) (m m' : Machine) : Prop :=
  ∃ g, Reaches cd code m g m'

variable {cd : CallData} {code : List Opcode}

/-- The run of no step. -/
theorem Goes.refl (m : Machine) : Goes cd code m m := ⟨0, .refl m⟩

/-- Two runs in sequence. -/
theorem Goes.trans {m m' m'' : Machine} (h : Goes cd code m m') (h' : Goes cd code m' m'') :
    Goes cd code m m'' := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g + g', hg.trans hg'⟩

/-- A run to a configuration where the run ends is a run that ends. -/
theorem Goes.ends {m m' : Machine} {r : Option (List Nat × (Nat → Nat))}
    (h : Goes cd code m m') (h' : ∃ g, Ends cd code m' g r) : ∃ g, Ends cd code m g r := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨g', hg'⟩ := h'
  exact ⟨g + g', hg.ends hg'⟩

/-- One step to a next configuration in the bound of the stack. -/
theorem Goes.step {m m' : Machine} {o : Opcode} (ho : nth? code m.pc = some o)
    (he : m.exec cd code o = some (.next m')) (hb : m'.stack.length ≤ 1024) :
    Goes cd code m m' := by
  refine ⟨_, .step ?_ (.refl m')⟩
  unfold Machine.step
  rw [ho]
  show (m.exec cd code o).bind bounded = _
  rw [he]
  show bounded (.next m') = _
  rw [bounded, if_pos hb]

/-! ### The steps of the opcodes -/

section Opcodes

variable {p : Nat} {st : List Nat} {mem : List Nat} {aw : Nat} {σ : Nat → Nat}

/-- `PUSH` of a value in `w + 1` bytes. -/
theorem goes_push (w : Fin 32) (v : Nat) (ho : nth? code p = some (.push w v))
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, v % 256 ^ (w.val + 1) :: st, mem, aw, σ⟩ :=
  Goes.step ho rfl hb

/-- `PUSH0`. -/
theorem goes_push0 (ho : nth? code p = some .push0) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, 0 :: st, mem, aw, σ⟩ :=
  Goes.step ho rfl hb

/-- `CALLVALUE`: the word of the value of the call. -/
theorem goes_callvalue (ho : nth? code p = some .callvalue) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, wrap256 cd.callvalue :: st, mem, aw, σ⟩ :=
  Goes.step ho rfl hb

/-- `DUP` of the word `n` of the stack. -/
theorem goes_dup (n : Fin 16) {v : Nat} (ho : nth? code p = some (.dup n))
    (hv : nth? st n.val = some v) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, v :: st, mem, aw, σ⟩ := by
  refine Goes.step ho ?_ hb
  show (nth? st n.val).map _ = _
  rw [hv]
  rfl

/-- `SWAP` of the first word with the word `n + 1` of the stack. -/
theorem goes_swap (n : Fin 16) {st' : List Nat} (ho : nth? code p = some (.swap n))
    (hx : exchange st n.val = some st') (hb : st'.length ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, st', mem, aw, σ⟩ := by
  refine Goes.step ho ?_ hb
  show (exchange st n.val).map _ = _
  rw [hx]
  rfl

/-- `POP`. -/
theorem goes_pop {a : Nat} (ho : nth? code p = some .pop) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, aw, σ⟩ ⟨p + 1, st, mem, aw, σ⟩ :=
  Goes.step ho rfl hb

/-- The step of an opcode from two words to one word. -/
theorem goes_binary {o : Opcode} {f : Nat → Nat → Nat} {a b : Nat}
    (ho : nth? code p = some o) (hf : ∀ m : Machine, m.exec cd code o = m.binary f)
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩ ⟨p + 1, f a b :: st, mem, aw, σ⟩ :=
  Goes.step ho (by rw [hf]; rfl) hb

/-- The step of an opcode from one word to one word. -/
theorem goes_unary {o : Opcode} {f : Nat → Nat} {a : Nat}
    (ho : nth? code p = some o) (hf : ∀ m : Machine, m.exec cd code o = m.unary f)
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, aw, σ⟩ ⟨p + 1, f a :: st, mem, aw, σ⟩ :=
  Goes.step ho (by rw [hf]; rfl) hb

/-- `ADD`: the sum modulo `2 ^ 256`. -/
theorem goes_add {a b : Nat} (ho : nth? code p = some .add) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩ ⟨p + 1, wrap256 (a + b) :: st, mem, aw, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `MUL`: the product modulo `2 ^ 256`. -/
theorem goes_mul {a b : Nat} (ho : nth? code p = some .mul) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩ ⟨p + 1, wrap256 (a * b) :: st, mem, aw, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `SUB`: the first word less the second, modulo `2 ^ 256`. -/
theorem goes_sub {a b : Nat} (ho : nth? code p = some .sub) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩
      ⟨p + 1, wrap256 (a + wordMod - b) :: st, mem, aw, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `DIV`: the quotient of the first word by the second, and `0` at the divisor `0`. -/
theorem goes_div {a b : Nat} (ho : nth? code p = some .div) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩ ⟨p + 1, a / b :: st, mem, aw, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `MOD`: the remainder of the first word by the second, and `0` at the divisor `0`. -/
theorem goes_mod {a b : Nat} (ho : nth? code p = some .mod) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩
      ⟨p + 1, (if b = 0 then 0 else a % b) :: st, mem, aw, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `LT`: `1` when the first word is below the second, and `0` when it is not. -/
theorem goes_lt {a b : Nat} (ho : nth? code p = some .lt) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩
      ⟨p + 1, (if a < b then 1 else 0) :: st, mem, aw, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `GT`: `1` when the second word is below the first, and `0` when it is not. -/
theorem goes_gt {a b : Nat} (ho : nth? code p = some .gt) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩
      ⟨p + 1, (if b < a then 1 else 0) :: st, mem, aw, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `EQ`: `1` when the two words are equal, and `0` when they are not. -/
theorem goes_eq {a b : Nat} (ho : nth? code p = some .eq) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, aw, σ⟩
      ⟨p + 1, (if a = b then 1 else 0) :: st, mem, aw, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `ISZERO`: `1` at the word `0`, and `0` at each other word. -/
theorem goes_iszero {a : Nat} (ho : nth? code p = some .iszero) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, aw, σ⟩
      ⟨p + 1, (if a = 0 then 1 else 0) :: st, mem, aw, σ⟩ :=
  goes_unary ho (fun _ => rfl) hb

/-- `CALLDATASIZE`: the word of the size of the data of the call. -/
theorem goes_calldatasize (ho : nth? code p = some .calldatasize)
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, wrap256 cd.size :: st, mem, aw, σ⟩ :=
  Goes.step ho rfl hb

/-- `CALLDATALOAD`: the word of the data of the call at the position on the stack. -/
theorem goes_calldataload {a : Nat} (ho : nth? code p = some .calldataload)
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, aw, σ⟩ ⟨p + 1, wrap256 (cd.word a) :: st, mem, aw, σ⟩ :=
  goes_unary ho (fun _ => rfl) hb

/-- `MLOAD`: the word at word-aligned slot `i`. -/
theorem goes_mload {i : Nat} (ho : nth? code p = some .mload) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, 32 * i :: st, mem, aw, σ⟩
      ⟨p + 1, memRead mem i :: st, mem, maxNat aw (i + 1), σ⟩ := by
  refine Goes.step ho ?_ hb
  show (if (32 * i) % 32 = 0 then
    some (Step.next ⟨p + 1, memRead mem ((32 * i) / 32) :: st, mem,
      maxNat aw ((32 * i) / 32 + 1), σ⟩) else none) = _
  rw [if_pos (Nat.mul_mod_right 32 i), Nat.mul_div_cancel_left i (by decide)]

/-- `MSTORE` of a word at word-aligned slot `i`. -/
theorem goes_mstore_at {i b : Nat} (ho : nth? code p = some .mstore) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, 32 * i :: b :: st, mem, aw, σ⟩
      ⟨p + 1, st, memWrite mem i b, maxNat aw (i + 1), σ⟩ := by
  refine Goes.step ho ?_ hb
  show (if (32 * i) % 32 = 0 then
    some (Step.next ⟨p + 1, st, memWrite mem ((32 * i) / 32) b,
      maxNat aw ((32 * i) / 32 + 1), σ⟩) else none) = _
  rw [if_pos (Nat.mul_mod_right 32 i), Nat.mul_div_cancel_left i (by decide)]

/-- `MSTORE` of a word at the end of the memory. -/
theorem goes_mstore {b : Nat} (ho : nth? code p = some .mstore) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, 32 * mem.length :: b :: st, mem, aw, σ⟩
      ⟨p + 1, st, mem ++ [b], maxNat aw (mem.length + 1), σ⟩ := by
  have h := goes_mstore_at (cd := cd) (code := code) (p := p) (st := st) (mem := mem) (aw := aw)
    (σ := σ) (i := mem.length) (b := b) ho hb
  have hw : memWrite mem mem.length b = mem ++ [b] := by
    unfold memWrite
    rw [if_neg (Nat.lt_irrefl mem.length), Nat.sub_self, List.replicate_zero, List.append_nil]
  rwa [hw] at h

/-- `SLOAD`: the word of the storage at the key on the stack. -/
theorem goes_sload {k : Nat} (ho : nth? code p = some .sload) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, k :: st, mem, aw, σ⟩ ⟨p + 1, σ k :: st, mem, aw, σ⟩ :=
  Goes.step ho rfl hb

/-- `SSTORE`: the write of the second word of the stack at the key on top of the stack. -/
theorem goes_sstore {k v : Nat} (ho : nth? code p = some .sstore) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, k :: v :: st, mem, aw, σ⟩
      ⟨p + 1, st, mem, aw, fun j => if j = k then v else σ j⟩ :=
  Goes.step ho rfl hb

/-- `JUMPDEST`: a step with no effect. -/
theorem goes_jumpdest (ho : nth? code p = some .jumpdest) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, st, mem, aw, σ⟩ :=
  Goes.step ho rfl hb

/-- A `JUMP` to an address on the stack, with the step of the `JUMPDEST` at the address. -/
theorem goes_jump {a k : Nat} (ho : nth? code p = some .jump)
    (hk : jumpTarget code a = some k) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, aw, σ⟩ ⟨k + 1, st, mem, aw, σ⟩ := by
  have hjump : Goes cd code ⟨p, a :: st, mem, aw, σ⟩ ⟨k, st, mem, aw, σ⟩ := by
    refine Goes.step ho ?_ hb
    show (jumpTarget code a).map _ = _
    rw [hk]
    rfl
  exact hjump.trans (goes_jumpdest (jumpTarget_spec hk).2 hb)

/-- A `JUMPI` on a flag that is not zero, with the step of the `JUMPDEST` at the address. -/
theorem goes_jumpi_taken {a k flag : Nat} (ho : nth? code p = some .jumpi)
    (hk : jumpTarget code a = some k) (hflag : flag ≠ 0) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, a :: flag :: st, mem, aw, σ⟩ ⟨k + 1, st, mem, aw, σ⟩ := by
  have hjump : Goes cd code ⟨p, a :: flag :: st, mem, aw, σ⟩ ⟨k, st, mem, aw, σ⟩ := by
    refine Goes.step ho ?_ hb
    show (if flag = 0 then _ else (jumpTarget code a).map _) = _
    rw [if_neg hflag, hk]
    rfl
  exact hjump.trans (goes_jumpdest (jumpTarget_spec hk).2 hb)

/-- A `JUMPI` on the flag zero. -/
theorem goes_jumpi_skipped {a : Nat} (ho : nth? code p = some .jumpi)
    (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, a :: 0 :: st, mem, aw, σ⟩ ⟨p + 1, st, mem, aw, σ⟩ :=
  Goes.step ho rfl hb

/-- The push of an address below `2 ^ 16`. -/
theorem goes_pushAddress {a : Nat} (ho : nth? code p = some (pushAddress a))
    (ha : a < 2 ^ 16) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, a :: st, mem, aw, σ⟩ := by
  have hmod : a % 256 ^ (1 + 1) = a := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq ha (by decide))
  refine Goes.step ho ?_ hb
  show some (Step.next ⟨p + 1, a % 256 ^ (1 + 1) :: st, mem, aw, σ⟩) = _
  rw [hmod]

/-- The push of an address and a `JUMP`, with the step of the `JUMPDEST` at the address. -/
theorem goes_goto {a k : Nat} (hc : CodeAt code p [pushAddress a, .jump]) (ha : a < 2 ^ 16)
    (hk : jumpTarget code a = some k) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨k + 1, st, mem, aw, σ⟩ :=
  (goes_pushAddress hc.head ha hb).trans
    (goes_jump hc.tail.head hk (Nat.le_of_succ_le hb))

/-- The push of an address and a `JUMPI` on a flag that is not zero, with the step of the
`JUMPDEST` at the address. -/
theorem goes_iftrue_taken {a k flag : Nat} (hc : CodeAt code p [pushAddress a, .jumpi])
    (ha : a < 2 ^ 16) (hk : jumpTarget code a = some k) (hflag : flag ≠ 0)
    (hb : st.length + 2 ≤ 1024) :
    Goes cd code ⟨p, flag :: st, mem, aw, σ⟩ ⟨k + 1, st, mem, aw, σ⟩ :=
  (goes_pushAddress (st := flag :: st) hc.head ha hb).trans
    (goes_jumpi_taken hc.tail.head hk hflag (Nat.le_of_succ_le (Nat.le_of_succ_le hb)))

/-- The push of an address and a `JUMPI` on the flag zero. -/
theorem goes_iftrue_skipped {a : Nat} (hc : CodeAt code p [pushAddress a, .jumpi])
    (ha : a < 2 ^ 16) (hb : st.length + 2 ≤ 1024) :
    Goes cd code ⟨p, 0 :: st, mem, aw, σ⟩ ⟨p + 2, st, mem, aw, σ⟩ :=
  (goes_pushAddress (st := 0 :: st) hc.head ha hb).trans
    (goes_jumpi_skipped hc.tail.head (Nat.le_of_succ_le (Nat.le_of_succ_le hb)))

/-- `STOP` ends the run with no words and the storage. -/
theorem ends_stop (ho : nth? code p = some .stop) :
    ∃ g, Ends cd code ⟨p, st, mem, aw, σ⟩ g (some ([], σ)) := by
  refine ⟨_, .returned ?_⟩
  unfold Machine.step
  rw [show nth? code (Machine.mk p st mem aw σ).pc = some Opcode.stop from ho]
  rfl

/-- `RETURN` of a word-aligned memory slice ends the run with these words and the storage. -/
theorem ends_return_slice {off len : Nat} (ho : nth? code p = some .ret) :
    ∃ g, Ends cd code ⟨p, 32 * off :: 32 * len :: st, mem, aw, σ⟩ g
      (some (memSlice mem off len, σ)) := by
  refine ⟨_, .returned ?_⟩
  unfold Machine.step
  rw [show nth? code (Machine.mk p (32 * off :: 32 * len :: st) mem aw σ).pc = some Opcode.ret
    from ho]
  show (Option.bind (if (32 * off) % 32 = 0 then
    if (32 * len) % 32 = 0 then
      some (Step.returned (memSlice mem ((32 * off) / 32) ((32 * len) / 32)) σ)
    else none else none) bounded) = _
  rw [if_pos (Nat.mul_mod_right 32 off), if_pos (Nat.mul_mod_right 32 len),
    Nat.mul_div_cancel_left off (by decide), Nat.mul_div_cancel_left len (by decide)]
  rfl

private theorem memSlice_cons_shift (x : Nat) (xs : List Nat) :
    ∀ (n k : Nat), memSlice (x :: xs) (k + 1) n = memSlice xs k n
  | 0, _ => rfl
  | n + 1, k => congrArg (memRead xs k :: ·) (memSlice_cons_shift x xs n (k + 1))

private theorem memSlice_full : ∀ (mem : List Nat), memSlice mem 0 mem.length = mem
  | [] => rfl
  | x :: xs => by
      show x :: memSlice (x :: xs) 1 xs.length = x :: xs
      rw [memSlice_cons_shift x xs xs.length 0]
      exact congrArg (x :: ·) (memSlice_full xs)

/-- `RETURN` of all the words of the memory ends the run with these words and the storage. -/
theorem ends_return (ho : nth? code p = some .ret) :
    ∃ g, Ends cd code ⟨p, 0 :: 32 * mem.length :: st, mem, aw, σ⟩ g (some (mem, σ)) := by
  have h := ends_return_slice (cd := cd) (code := code) (p := p) (st := st) (mem := mem)
    (aw := aw) (σ := σ) (off := 0) (len := mem.length) ho
  rwa [memSlice_full mem] at h

/-- `REVERT` with no data ends the run with a revert. -/
theorem ends_revert {a : Nat} (ho : nth? code p = some .revert) :
    ∃ g, Ends cd code ⟨p, a :: 0 :: st, mem, aw, σ⟩ g none := by
  refine ⟨_, .reverted ?_⟩
  unfold Machine.step
  rw [show nth? code (Machine.mk p (a :: 0 :: st) mem aw σ).pc = some Opcode.revert from ho]
  rfl

/-- Two `PUSH0` and a `REVERT` end the run with a revert. -/
theorem ends_push0_revert (hc : CodeAt code p [.push0, .push0, .revert])
    (hb : st.length + 2 ≤ 1024) : ∃ g, Ends cd code ⟨p, st, mem, aw, σ⟩ g none :=
  ((goes_push0 hc.head (Nat.le_of_succ_le hb)).trans (goes_push0 hc.tail.head hb)).ends
    (ends_revert hc.tail.tail.head)

end Opcodes

end Machine

/-! ### The stack shuffle -/

/-- The words of a stack at a list of indices, with the word `0` at an index outside the
stack. -/
def gather (st : List Nat) (idxs : List Nat) : List Nat :=
  idxs.map fun i => nthD st i 0

/-- A list with its first element moved to its end. -/
def rotateOnce {α : Type} : List α → List α
  | [] => []
  | x :: t => t ++ [x]

/-- `DUP(i + 1)`, for `i` below 16. -/
def dupOpcode (i : Nat) : Option Opcode :=
  if h : i < 16 then some (.dup ⟨i, h⟩) else none

/-- `SWAP(i + 1)`, for `i` below 16. -/
def swapOpcode (i : Nat) : Option Opcode :=
  if h : i < 16 then some (.swap ⟨i, h⟩) else none

/-! #### Symbolic stack evaluator and in-place shuffle synthesis -/

set_option backward.match.sparseCases false in
/-- Symbolic step of `POP`, `DUP`, or `SWAP` on a stack of source indices. -/
def stepSym (o : Opcode) (cur : List Nat) : Option (List Nat) :=
  match o with
  | .pop =>
      match cur with
      | _ :: t => some t
      | [] => none
  | .dup k =>
      (nth? cur k.val).map fun idx => idx :: cur
  | .swap k =>
      exchange cur k.val
  | _ => none

/-- Symbolic execution of a list of stack opcodes on a stack of source indices. -/
def runSym : List Opcode → List Nat → Option (List Nat)
  | [], cur => some cur
  | o :: ops, cur =>
      match stepSym o cur with
      | none => none
      | some cur' => runSym ops cur'

set_option backward.match.sparseCases false in
/-- Stack depth after one stack opcode from depth `d`. -/
def nextDepth (o : Opcode) (d : Nat) : Nat :=
  match o with
  | .pop => d - 1
  | .dup _ => d + 1
  | _ => d

/-- Peak stack depth reached during a sequence of stack opcodes from initial depth `d`. -/
def peakSym : List Opcode → Nat → Nat
  | [], d => d
  | o :: ops, d => maxNat d (peakSym ops (nextDepth o d))

/-- Number of occurrences of `v` in `xs`. -/
private def countVal (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == v then 1 else 0) + countVal v xs

/-- Element at bottom-relative index `b` (`0` = bottom, `xs.length - 1` = top). -/
private def atBottom (xs : List Nat) (b : Nat) : Option Nat :=
  if b < xs.length then nth? xs (xs.length - 1 - b) else none

/-- First index `i < lim` (from top) in `xs` satisfying `p i x`. -/
private def findIdxLim (p : Nat → Nat → Bool) (lim : Nat) : Nat → List Nat → Option Nat
  | _, [] => none
  | i, x :: xs =>
      if i < lim then
        if p i x then some i else findIdxLim p lim (i + 1) xs
      else none

/-- Best swap index `k` (`1 ≤ k ≤ 16`) for placing `topVal` into a misplaced target slot `b`,
preferring a slot currently occupied by a surplus value so the next step pops it. -/
private def findSwapForTop (cur dst : List Nat) (topVal : Nat) : Option Nat :=
  let L := cur.length
  let M := dst.length
  let p1 (k v : Nat) : Bool :=
    if k == 0 then false
    else
      let b := L - 1 - k
      if b < M then
        match atBottom dst b with
        | some want => (want == topVal) && (v != topVal) && (countVal v dst < countVal v cur)
        | none => false
      else false
  match findIdxLim p1 17 0 cur with
  | some k => some k
  | none =>
      let p2 (k v : Nat) : Bool :=
        if k == 0 then false
        else
          let b := L - 1 - k
          if b < M then
            match atBottom dst b with
            | some want => (want == topVal) && (v != topVal)
            | none => false
          else false
      findIdxLim p2 17 0 cur

/-- Whether `cur[0]` already matches the target element at bottom slot `cur.length - 1`. -/
private def topInPlace (cur dst : List Nat) : Bool :=
  match cur with
  | [] => false
  | topVal :: _ =>
      match atBottom dst (cur.length - 1) with
      | some want => want == topVal
      | none => false

/-- Shallowest index `i < 16` in `cur` of an under-supplied value, preferring the value wanted
at the new top slot `cur.length`. -/
private def findDupIdx (cur dst : List Nat) : Option Nat :=
  let exactTry : Option Nat :=
    match atBottom dst cur.length with
    | some want =>
        if countVal want cur < countVal want dst then
          findIdxLim (fun _ x => x == want) 16 0 cur
        else none
    | none => none
  match exactTry with
  | some idx => some idx
  | none => findIdxLim (fun _ x => countVal x cur < countVal x dst) 16 0 cur

/-- Buried surplus element at `1 ≤ k ≤ 16` to swap to top (preferring one misplaced in `dst`). -/
private def findBuriedSurplus (cur dst : List Nat) : Option Nat :=
  let L := cur.length
  let pBad (k v : Nat) : Bool :=
    if k == 0 then false
    else if countVal v dst < countVal v cur then
      let b := L - 1 - k
      match atBottom dst b with
      | some want => want != v
      | none => true
    else false
  match findIdxLim pBad 17 0 cur with
  | some k => some k
  | none => findIdxLim (fun k v => (k != 0) && (countVal v dst < countVal v cur)) 17 0 cur

/-- Any misplaced element at `1 ≤ k ≤ 16` distinct from `topVal`, to start a permutation cycle. -/
private def findMisplaced (cur dst : List Nat) (topVal : Nat) : Option Nat :=
  let L := cur.length
  let p (k v : Nat) : Bool :=
    if k == 0 || v == topVal then false
    else
      let b := L - 1 - k
      match atBottom dst b with
      | some want => want != v
      | none => true
  findIdxLim p 17 0 cur

/-- One step of the surplus-first in-place stack-shuffle synthesizer. -/
private def chooseShuffleStep (cur dst : List Nat) : Option Opcode :=
  match cur with
  | [] => none
  | topVal :: _ =>
      if countVal topVal dst < countVal topVal cur then
        some .pop
      else
        let trySwap :=
          if !topInPlace cur dst then findSwapForTop cur dst topVal else none
        match trySwap with
        | some k => swapOpcode (k - 1)
        | none =>
            match findBuriedSurplus cur dst with
            | some k => swapOpcode (k - 1)
            | none =>
                match findDupIdx cur dst with
                | some idx => dupOpcode idx
                | none =>
                    match findMisplaced cur dst topVal with
                    | some k => swapOpcode (k - 1)
                    | none => none

/-- Fuel-bounded synthesis loop producing an in-place `DUP`/`SWAP`/`POP` sequence. -/
private def synthShuffleLoop : Nat → List Nat → List Nat → List Opcode → Option (List Opcode)
  | 0, _, _, _ => none
  | fuel + 1, cur, dst, acc =>
      if cur == dst then some acc.reverse
      else
        match chooseShuffleStep cur dst with
        | none => none
        | some op =>
            match stepSym op cur with
            | none => none
            | some cur' => synthShuffleLoop fuel cur' dst (op :: acc)

/-- In-place `DUP`/`SWAP`/`POP` synthesizer from `List.range n` to `srcs`. -/
def synthShuffle (n : Nat) (srcs : List Nat) : Option (List Opcode) :=
  synthShuffleLoop (4 * (n + srcs.length) + 16) (List.range n) srcs []

/-- Code that replaces the top `n` words `st` of the stack by the words `gather st srcs`. The
code is empty for the indices `0, …, n - 1`, `n` `POP`s for `[]`, and otherwise an in-place
synthesized sequence validated by `runSym` and bounded by `peakSym ops n ≤ n + srcs.length`. -/
def shuffle (n : Nat) (srcs : List Nat) : Option (List Opcode) :=
  if srcs = List.range n then some []
  else if srcs.all (fun i => decide (i < n)) = true then
    match srcs with
    | [] => some (List.replicate n .pop)
    | _ :: _ =>
        match synthShuffle n srcs with
        | none => none
        | some ops =>
            if runSym ops (List.range n) = some srcs then
              if peakSym ops n ≤ n + srcs.length then some ops
              else none
            else none
  else none

/-! #### Gathered words and rotations -/

/-- The gathered words have the number of the indices. -/
theorem length_gather (st idxs : List Nat) : (gather st idxs).length = idxs.length :=
  List.length_map ..

/-- The words at two lists of indices in sequence. -/
theorem gather_append (st a b : List Nat) : gather st (a ++ b) = gather st a ++ gather st b :=
  List.map_append ..

/-- At an index below the length, `nthD` gives the element of the list. -/
theorem nthD_eq_getElem {α : Type} (xs : List α) (i : Nat) (d : α) (h : i < xs.length) :
    nthD xs i d = xs[i] := by
  unfold nthD
  rw [nth?_eq_getElem?, List.getElem?_eq_getElem h]

/-- The words of a stack at all its indices in order are the stack. -/
theorem gather_range (st : List Nat) : gather st (List.range st.length) = st := by
  apply List.ext_getElem
  · simp [gather]
  · intro i _ h₂
    simp [gather, nthD_eq_getElem _ _ _ h₂]

/-- A move of the first element to the end commutes with a map. -/
theorem rotateOnce_map {α β : Type} (f : α → β) (xs : List α) :
    rotateOnce (xs.map f) = (rotateOnce xs).map f := by
  cases xs with
  | nil => rfl
  | cons x t => simp [rotateOnce]

/-- A move of the first element to the end keeps the elements. -/
theorem mem_rotateOnce {α : Type} {x : α} {xs : List α} : x ∈ rotateOnce xs ↔ x ∈ xs := by
  cases xs with
  | nil => exact Iff.rfl
  | cons y t => simp [rotateOnce, or_comm]

/-- A move of the first element to the end keeps the length. -/
theorem length_rotateOnce {α : Type} (xs : List α) : (rotateOnce xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons y t => simp [rotateOnce]

/-! #### The opcodes of the code -/

/-- `dupOpcode i` is the `DUP` of the index `i` below 16. -/
theorem dupOpcode_eq_some {i : Nat} {d : Opcode} (h : dupOpcode i = some d) :
    ∃ hi : i < 16, d = .dup ⟨i, hi⟩ := by
  unfold dupOpcode at h
  split at h
  · rename_i hi
    cases h
    exact ⟨hi, rfl⟩
  · cases h

/-- `swapOpcode i` is the `SWAP` of the index `i` below 16. -/
theorem swapOpcode_eq_some {i : Nat} {d : Opcode} (h : swapOpcode i = some d) :
    ∃ hi : i < 16, d = .swap ⟨i, hi⟩ := by
  unfold swapOpcode at h
  split at h
  · rename_i hi
    cases h
    exact ⟨hi, rfl⟩
  · cases h

/-! ### Pushing words of minimal width -/

/-- The number of the bytes of a value less one, at most `fuel`. -/
def byteWidth : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, v => if v < 256 then 0 else byteWidth fuel (v / 256) + 1

/-- The `PUSH` of a value with the least width: `PUSH0` for `0`, and `PUSH32` for a value of
more than 31 bytes. -/
def pushWord (v : Nat) : Opcode :=
  if v = 0 then .push0 else .push ⟨byteWidth 31 v % 32, Nat.mod_lt _ (by decide)⟩ v

/-! ### Symbolic spill-slot evaluator and boundary-window spill shuffle -/

/-- Symbolic word tracked by the memory-aware stack-shuffle evaluator: either an index into the
initial logical value vector or a literal word. -/
inductive SymWord where
  | src (idx : Nat)
  | lit (val : Nat)
  deriving DecidableEq

/-- Concrete evaluation of a symbolic word against the initial logical vector `srcAll`. -/
def SymWord.eval (srcAll : List Nat) : SymWord → Nat
  | .src i => nthD srcAll i 0
  | .lit v => v

/-- Polymorphic stack exchange of the top element with the element at index `k` below it. -/
def exchangeList {α : Type} : List α → Nat → Option (List α)
  | [], _ => none
  | a :: t, k => (nth? t k).map fun b => b :: t.set k a

set_option backward.match.sparseCases false in
/-- Symbolic step of a spill-shuffle opcode (`POP`, `DUP`, `SWAP`, `PUSH0`, `PUSH`, `MLOAD`,
`MSTORE`) on `(symStk, symMem)` with `K` spill slots. -/
def stepMemSym (K : Nat) (o : Opcode) (s : List SymWord × List (Option SymWord)) :
    Option (List SymWord × List (Option SymWord)) :=
  match o with
  | .pop =>
      match s.1 with
      | _ :: t => some (t, s.2)
      | [] => none
  | .dup k =>
      (nth? s.1 k.val).map fun w => (w :: s.1, s.2)
  | .swap k =>
      (exchangeList s.1 k.val).map fun stk' => (stk', s.2)
  | .push0 => some (.lit 0 :: s.1, s.2)
  | .push w v => some (.lit (v % 256 ^ (w.val + 1)) :: s.1, s.2)
  | .mload =>
      match s.1 with
      | .lit a :: t =>
          if a % 32 = 0 ∧ a / 32 < K then
            match nth? s.2 (a / 32) with
            | some (some w) => some (w :: t, s.2)
            | some none => none
            | none => none
          else none
      | [] => none
      | .src _ :: _ => none
  | .mstore =>
      match s.1 with
      | [] => none
      | .src _ :: _ => none
      | [.lit _] => none
      | .lit a :: w :: t =>
          if a % 32 = 0 ∧ a / 32 < K then
            some (t, s.2.set (a / 32) (some w))
          else none
  | _ => none

/-- Symbolic execution of a spill-shuffle opcode sequence on `(symStk, symMem)`. -/
def runMemSym (K : Nat) : List Opcode → List SymWord × List (Option SymWord) →
    Option (List SymWord × List (Option SymWord))
  | [], s => some s
  | o :: ops, s =>
      match stepMemSym K o s with
      | none => none
      | some s' => runMemSym K ops s'

set_option backward.match.sparseCases false in
/-- Stack depth after one spill-shuffle opcode from depth `d`. -/
def nextMemDepth (o : Opcode) (d : Nat) : Nat :=
  match o with
  | .pop => d - 1
  | .dup _ => d + 1
  | .push0 => d + 1
  | .push _ _ => d + 1
  | .mstore => d - 2
  | _ => d

/-- Peak stack depth reached during a spill-shuffle opcode sequence from initial depth `d`. -/
def peakMemSym : List Opcode → Nat → Nat
  | [], d => d
  | o :: ops, d => maxNat d (peakMemSym ops (nextMemDepth o d))

/-- Initial symbolic stack `[.src start, ..., .src (start + n - 1)]`. -/
def initSymStk : Nat → Nat → List SymWord
  | _, 0 => []
  | start, n + 1 => .src start :: initSymStk (start + 1) n

/-- Initial symbolic spill memory of length `K`: slots `0 .. nMem - 1` hold
`some (.src (nStk + j))`, remaining slots hold `none`. -/
def initSymMem : Nat → Nat → Nat → List (Option SymWord)
  | 0, _, _ => []
  | K + 1, nStk, 0 => none :: initSymMem K nStk 0
  | K + 1, nStk, nMem + 1 => some (.src nStk) :: initSymMem K (nStk + 1) nMem

private def memNat (v : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => if x == v then true else memNat v xs

private def filterNat (p : Nat → Bool) : List Nat → List Nat
  | [] => []
  | x :: xs => if p x then x :: filterNat p xs else filterNat p xs

private def dedupNat : List Nat → List Nat → List Nat
  | _, [] => []
  | seen, x :: xs =>
      if memNat x seen then dedupNat seen xs else x :: dedupNat (x :: seen) xs

private def posInNat (v : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | i, x :: xs => if x == v then i else posInNat v (i + 1) xs

private def pushSrcOps (nStk src : Nat) : Option (List Opcode) :=
  if src < nStk then
    (dupOpcode src).map fun o => [o]
  else
    some [pushWord (32 * (src - nStk)), .mload]

/-- Split destination spill slots into direct writes (`j ≥ nMem`) and overlapped dirty writes
(`j < nMem` and `src ≠ nStk + j`). Clean slots (`j < nMem ∧ src = nStk + j`) emit no code. -/
private def splitDirty (nStk nMem : Nat) : Nat → List Nat → List (Nat × Nat) × List (Nat × Nat)
  | _, [] => ([], [])
  | j, src :: rest =>
      let pair := splitDirty nStk nMem (j + 1) rest
      if j < nMem then
        if src == nStk + j then pair else (pair.1, (j, src) :: pair.2)
      else
        ((j, src) :: pair.1, pair.2)

private def emitDirect (nStk : Nat) : List (Nat × Nat) → Option (List Opcode)
  | [] => some []
  | (j, src) :: rest =>
      match pushSrcOps nStk src with
      | none => none
      | some p =>
          match emitDirect nStk rest with
          | none => none
          | some c => some (p ++ [pushWord (32 * j), .mstore] ++ c)

private def emitStage (nStk stageBase : Nat) : Nat → List (Nat × Nat) → Option (List Opcode)
  | _, [] => some []
  | k, (_, src) :: rest =>
      match pushSrcOps nStk src with
      | none => none
      | some p =>
          match emitStage nStk stageBase (k + 1) rest with
          | none => none
          | some c => some (p ++ [pushWord (32 * (stageBase + k)), .mstore] ++ c)

private def emitLoadMem (nStk : Nat) : List Nat → List Opcode
  | [] => []
  | src :: rest => emitLoadMem nStk rest ++ [pushWord (32 * (src - nStk)), .mload]

private def emitCommit (stageBase : Nat) : Nat → List (Nat × Nat) → List Opcode
  | _, [] => []
  | k, (j, _) :: rest =>
      [pushWord (32 * (stageBase + k)), .mload, pushWord (32 * j), .mstore] ++
        emitCommit stageBase (k + 1) rest

/-- Synthesize a 3-phase spill-aware transfer from `(nStk, nMem)` to `(dstStkIdxs, dstMemIdxs)`:
stage/write dirty spill slots, build the destination stack, and commit staged spill slots. -/
def synthSpillShuffle (nStk nMem : Nat) (dstStkIdxs dstMemIdxs : List Nat) :
    Option (List Opcode) :=
  let pair := splitDirty nStk nMem 0 dstMemIdxs
  let stageBase := maxNat nMem dstMemIdxs.length
  match emitDirect nStk pair.1 with
  | none => none
  | some cDir =>
      match emitStage nStk stageBase 0 pair.2 with
      | none => none
      | some cStage =>
          let keepStk := dedupNat [] (filterNat (fun i => decide (i < nStk)) dstStkIdxs)
          let needMem := dedupNat [] (filterNat (fun i => decide (nStk ≤ i)) dstStkIdxs)
          let loadedStk := needMem ++ keepStk
          let c2b := emitLoadMem nStk needMem
          let c3 := emitCommit stageBase 0 pair.2
          match needMem with
          | [] =>
              match shuffle nStk dstStkIdxs with
              | none => none
              | some c2 => some (cDir ++ cStage ++ c2 ++ c3)
          | _ :: _ =>
              match shuffle nStk keepStk with
              | none => none
              | some c2a =>
                  match shuffle loadedStk.length
                    (dstStkIdxs.map (fun i => posInNat i 0 loadedStk)) with
                  | none => none
                  | some c2c => some (cDir ++ cStage ++ c2a ++ c2b ++ c2c ++ c3)

/-- Validated spill-aware transfer over `K` spill slots: synthesizes opcodes with
`synthSpillShuffle` and validates them with `runMemSym` and `peakMemSym ≤ 1024`. -/
def spillShuffle (K nStk nMem : Nat) (dstStkIdxs dstMemIdxs : List Nat) : Option (List Opcode) :=
  if nMem ≤ K ∧ dstMemIdxs.length ≤ K then
    match synthSpillShuffle nStk nMem dstStkIdxs dstMemIdxs with
    | none => none
    | some ops =>
        match runMemSym K ops (initSymStk 0 nStk, initSymMem K nStk nMem) with
        | none => none
        | some (stk₁, mem₁) =>
            if stk₁ = dstStkIdxs.map .src ∧
               mem₁.take dstMemIdxs.length = dstMemIdxs.map (fun i => some (.src i)) ∧
               peakMemSym ops nStk ≤ 1024 then
              some ops
            else none
  else none

end Sonatina
