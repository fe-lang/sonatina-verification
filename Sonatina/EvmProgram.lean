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

`shuffle n srcs` is code of `DUP`, `SWAP`, and `POP` that replaces the top `n` words `st` of
the stack by the words `gather st srcs`, the words of `st` at the indices `srcs`. The code
copies each word of the result to the top of the stack, from the last to the first, and then
removes the `n` words below the copies. Each `SWAP` and `POP` removes one word and moves the
first copy to the end of the copies, so the code makes the copies in the order that `n` such
moves bring to the order of the result. `shuffle_goes` is the run of the code, with the words
below the top `n` words, the memory, and the storage as they are.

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

variable {p : Nat} {st : List Nat} {mem : List Nat} {σ : Nat → Nat}

/-- `PUSH` of a value in `w + 1` bytes. -/
theorem goes_push (w : Fin 32) (v : Nat) (ho : nth? code p = some (.push w v))
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, v % 256 ^ (w.val + 1) :: st, mem, σ⟩ :=
  Goes.step ho rfl hb

/-- `PUSH0`. -/
theorem goes_push0 (ho : nth? code p = some .push0) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, 0 :: st, mem, σ⟩ :=
  Goes.step ho rfl hb

/-- `CALLVALUE`: the word of the value of the call. -/
theorem goes_callvalue (ho : nth? code p = some .callvalue) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, wrap256 cd.callvalue :: st, mem, σ⟩ :=
  Goes.step ho rfl hb

/-- `DUP` of the word `n` of the stack. -/
theorem goes_dup (n : Fin 16) {v : Nat} (ho : nth? code p = some (.dup n))
    (hv : nth? st n.val = some v) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, v :: st, mem, σ⟩ := by
  refine Goes.step ho ?_ hb
  show (nth? st n.val).map _ = _
  rw [hv]
  rfl

/-- `SWAP` of the first word with the word `n + 1` of the stack. -/
theorem goes_swap (n : Fin 16) {st' : List Nat} (ho : nth? code p = some (.swap n))
    (hx : exchange st n.val = some st') (hb : st'.length ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, st', mem, σ⟩ := by
  refine Goes.step ho ?_ hb
  show (exchange st n.val).map _ = _
  rw [hx]
  rfl

/-- `POP`. -/
theorem goes_pop {a : Nat} (ho : nth? code p = some .pop) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, σ⟩ ⟨p + 1, st, mem, σ⟩ :=
  Goes.step ho rfl hb

/-- The step of an opcode from two words to one word. -/
theorem goes_binary {o : Opcode} {f : Nat → Nat → Nat} {a b : Nat}
    (ho : nth? code p = some o) (hf : ∀ m : Machine, m.exec cd code o = m.binary f)
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩ ⟨p + 1, f a b :: st, mem, σ⟩ :=
  Goes.step ho (by rw [hf]; rfl) hb

/-- The step of an opcode from one word to one word. -/
theorem goes_unary {o : Opcode} {f : Nat → Nat} {a : Nat}
    (ho : nth? code p = some o) (hf : ∀ m : Machine, m.exec cd code o = m.unary f)
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, σ⟩ ⟨p + 1, f a :: st, mem, σ⟩ :=
  Goes.step ho (by rw [hf]; rfl) hb

/-- `ADD`: the sum modulo `2 ^ 256`. -/
theorem goes_add {a b : Nat} (ho : nth? code p = some .add) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩ ⟨p + 1, wrap256 (a + b) :: st, mem, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `MUL`: the product modulo `2 ^ 256`. -/
theorem goes_mul {a b : Nat} (ho : nth? code p = some .mul) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩ ⟨p + 1, wrap256 (a * b) :: st, mem, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `SUB`: the first word less the second, modulo `2 ^ 256`. -/
theorem goes_sub {a b : Nat} (ho : nth? code p = some .sub) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩ ⟨p + 1, wrap256 (a + wordMod - b) :: st, mem, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `DIV`: the quotient of the first word by the second, and `0` at the divisor `0`. -/
theorem goes_div {a b : Nat} (ho : nth? code p = some .div) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩ ⟨p + 1, a / b :: st, mem, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `MOD`: the remainder of the first word by the second, and `0` at the divisor `0`. -/
theorem goes_mod {a b : Nat} (ho : nth? code p = some .mod) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩
      ⟨p + 1, (if b = 0 then 0 else a % b) :: st, mem, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `LT`: `1` when the first word is below the second, and `0` when it is not. -/
theorem goes_lt {a b : Nat} (ho : nth? code p = some .lt) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩ ⟨p + 1, (if a < b then 1 else 0) :: st, mem, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `GT`: `1` when the second word is below the first, and `0` when it is not. -/
theorem goes_gt {a b : Nat} (ho : nth? code p = some .gt) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩ ⟨p + 1, (if b < a then 1 else 0) :: st, mem, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `EQ`: `1` when the two words are equal, and `0` when they are not. -/
theorem goes_eq {a b : Nat} (ho : nth? code p = some .eq) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: b :: st, mem, σ⟩ ⟨p + 1, (if a = b then 1 else 0) :: st, mem, σ⟩ :=
  goes_binary ho (fun _ => rfl) hb

/-- `ISZERO`: `1` at the word `0`, and `0` at each other word. -/
theorem goes_iszero {a : Nat} (ho : nth? code p = some .iszero) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, σ⟩ ⟨p + 1, (if a = 0 then 1 else 0) :: st, mem, σ⟩ :=
  goes_unary ho (fun _ => rfl) hb

/-- `CALLDATASIZE`: the word of the size of the data of the call. -/
theorem goes_calldatasize (ho : nth? code p = some .calldatasize)
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, wrap256 cd.size :: st, mem, σ⟩ :=
  Goes.step ho rfl hb

/-- `CALLDATALOAD`: the word of the data of the call at the position on the stack. -/
theorem goes_calldataload {a : Nat} (ho : nth? code p = some .calldataload)
    (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, σ⟩ ⟨p + 1, wrap256 (cd.word a) :: st, mem, σ⟩ :=
  goes_unary ho (fun _ => rfl) hb

/-- `MSTORE` of a word at the end of the memory. -/
theorem goes_mstore {b : Nat} (ho : nth? code p = some .mstore) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, 32 * mem.length :: b :: st, mem, σ⟩ ⟨p + 1, st, mem ++ [b], σ⟩ := by
  refine Goes.step ho ?_ hb
  show (if 32 * mem.length = 32 * mem.length then _ else _) = _
  rw [if_pos rfl]

/-- `SLOAD`: the word of the storage at the key on the stack. -/
theorem goes_sload {k : Nat} (ho : nth? code p = some .sload) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, k :: st, mem, σ⟩ ⟨p + 1, σ k :: st, mem, σ⟩ :=
  Goes.step ho rfl hb

/-- `SSTORE`: the write of the second word of the stack at the key on top of the stack. -/
theorem goes_sstore {k v : Nat} (ho : nth? code p = some .sstore) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, k :: v :: st, mem, σ⟩
      ⟨p + 1, st, mem, fun j => if j = k then v else σ j⟩ :=
  Goes.step ho rfl hb

/-- `JUMPDEST`: a step with no effect. -/
theorem goes_jumpdest (ho : nth? code p = some .jumpdest) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, st, mem, σ⟩ :=
  Goes.step ho rfl hb

/-- A `JUMP` to an address on the stack, with the step of the `JUMPDEST` at the address. -/
theorem goes_jump {a k : Nat} (ho : nth? code p = some .jump)
    (hk : jumpTarget code a = some k) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, a :: st, mem, σ⟩ ⟨k + 1, st, mem, σ⟩ := by
  have hjump : Goes cd code ⟨p, a :: st, mem, σ⟩ ⟨k, st, mem, σ⟩ := by
    refine Goes.step ho ?_ hb
    show (jumpTarget code a).map _ = _
    rw [hk]
    rfl
  exact hjump.trans (goes_jumpdest (jumpTarget_spec hk).2 hb)

/-- A `JUMPI` on a flag that is not zero, with the step of the `JUMPDEST` at the address. -/
theorem goes_jumpi_taken {a k flag : Nat} (ho : nth? code p = some .jumpi)
    (hk : jumpTarget code a = some k) (hflag : flag ≠ 0) (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, a :: flag :: st, mem, σ⟩ ⟨k + 1, st, mem, σ⟩ := by
  have hjump : Goes cd code ⟨p, a :: flag :: st, mem, σ⟩ ⟨k, st, mem, σ⟩ := by
    refine Goes.step ho ?_ hb
    show (if flag = 0 then _ else (jumpTarget code a).map _) = _
    rw [if_neg hflag, hk]
    rfl
  exact hjump.trans (goes_jumpdest (jumpTarget_spec hk).2 hb)

/-- A `JUMPI` on the flag zero. -/
theorem goes_jumpi_skipped {a : Nat} (ho : nth? code p = some .jumpi)
    (hb : st.length ≤ 1024) :
    Goes cd code ⟨p, a :: 0 :: st, mem, σ⟩ ⟨p + 1, st, mem, σ⟩ :=
  Goes.step ho rfl hb

/-- The push of an address below `2 ^ 16`. -/
theorem goes_pushAddress {a : Nat} (ho : nth? code p = some (pushAddress a))
    (ha : a < 2 ^ 16) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨p + 1, a :: st, mem, σ⟩ := by
  have hmod : a % 256 ^ (1 + 1) = a := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq ha (by decide))
  refine Goes.step ho ?_ hb
  show some (Step.next ⟨p + 1, a % 256 ^ (1 + 1) :: st, mem, σ⟩) = _
  rw [hmod]

/-- The push of an address and a `JUMP`, with the step of the `JUMPDEST` at the address. -/
theorem goes_goto {a k : Nat} (hc : CodeAt code p [pushAddress a, .jump]) (ha : a < 2 ^ 16)
    (hk : jumpTarget code a = some k) (hb : st.length + 1 ≤ 1024) :
    Goes cd code ⟨p, st, mem, σ⟩ ⟨k + 1, st, mem, σ⟩ :=
  (goes_pushAddress hc.head ha hb).trans
    (goes_jump hc.tail.head hk (Nat.le_of_succ_le hb))

/-- The push of an address and a `JUMPI` on a flag that is not zero, with the step of the
`JUMPDEST` at the address. -/
theorem goes_iftrue_taken {a k flag : Nat} (hc : CodeAt code p [pushAddress a, .jumpi])
    (ha : a < 2 ^ 16) (hk : jumpTarget code a = some k) (hflag : flag ≠ 0)
    (hb : st.length + 2 ≤ 1024) :
    Goes cd code ⟨p, flag :: st, mem, σ⟩ ⟨k + 1, st, mem, σ⟩ :=
  (goes_pushAddress (st := flag :: st) hc.head ha hb).trans
    (goes_jumpi_taken hc.tail.head hk hflag (Nat.le_of_succ_le (Nat.le_of_succ_le hb)))

/-- The push of an address and a `JUMPI` on the flag zero. -/
theorem goes_iftrue_skipped {a : Nat} (hc : CodeAt code p [pushAddress a, .jumpi])
    (ha : a < 2 ^ 16) (hb : st.length + 2 ≤ 1024) :
    Goes cd code ⟨p, 0 :: st, mem, σ⟩ ⟨p + 2, st, mem, σ⟩ :=
  (goes_pushAddress (st := 0 :: st) hc.head ha hb).trans
    (goes_jumpi_skipped hc.tail.head (Nat.le_of_succ_le (Nat.le_of_succ_le hb)))

/-- `STOP` ends the run with no words and the storage. -/
theorem ends_stop (ho : nth? code p = some .stop) :
    ∃ g, Ends cd code ⟨p, st, mem, σ⟩ g (some ([], σ)) := by
  refine ⟨_, .returned ?_⟩
  unfold Machine.step
  rw [show nth? code (Machine.mk p st mem σ).pc = some Opcode.stop from ho]
  rfl

/-- `RETURN` of all the words of the memory ends the run with these words and the storage. -/
theorem ends_return (ho : nth? code p = some .ret) :
    ∃ g, Ends cd code ⟨p, 0 :: 32 * mem.length :: st, mem, σ⟩ g (some (mem, σ)) := by
  refine ⟨_, .returned ?_⟩
  unfold Machine.step
  rw [show nth? code (Machine.mk p (0 :: 32 * mem.length :: st) mem σ).pc = some Opcode.ret
    from ho]
  show (Option.bind (if (0 : Nat) = 0 then
    (if 32 * mem.length = 32 * mem.length then some (Step.returned mem σ) else none)
    else none) bounded) = _
  rw [if_pos rfl, if_pos rfl]
  rfl

/-- `REVERT` with no data ends the run with a revert. -/
theorem ends_revert {a : Nat} (ho : nth? code p = some .revert) :
    ∃ g, Ends cd code ⟨p, a :: 0 :: st, mem, σ⟩ g none := by
  refine ⟨_, .reverted ?_⟩
  unfold Machine.step
  rw [show nth? code (Machine.mk p (a :: 0 :: st) mem σ).pc = some Opcode.revert from ho]
  rfl

/-- Two `PUSH0` and a `REVERT` end the run with a revert. -/
theorem ends_push0_revert (hc : CodeAt code p [.push0, .push0, .revert])
    (hb : st.length + 2 ≤ 1024) : ∃ g, Ends cd code ⟨p, st, mem, σ⟩ g none :=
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

/-- A list with its last element moved to its start. -/
def unrotateOnce {α : Type} (xs : List α) : List α :=
  (rotateOnce xs.reverse).reverse

/-- A list after `n` moves of its first element to its end. -/
def rotateBy {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | n + 1, xs => rotateBy n (rotateOnce xs)

/-- A list after `n` moves of its last element to its start. -/
def unrotateBy {α : Type} : Nat → List α → List α
  | 0, xs => xs
  | n + 1, xs => unrotateOnce (unrotateBy n xs)

/-- `DUP(i + 1)`, for `i` below 16. -/
def dupOpcode (i : Nat) : Option Opcode :=
  if h : i < 16 then some (.dup ⟨i, h⟩) else none

/-- `SWAP(i + 1)`, for `i` below 16. -/
def swapOpcode (i : Nat) : Option Opcode :=
  if h : i < 16 then some (.swap ⟨i, h⟩) else none

/-- Code that puts the words of a stack at the indices `ys` on top of the stack: a `DUP` for
each index, from the last to the first. -/
def copyCode : List Nat → Option (List Opcode)
  | [] => some []
  | y :: ys =>
      match copyCode ys with
      | none => none
      | some c =>
          match dupOpcode (y + ys.length) with
          | none => none
          | some d => some (c ++ [d])

/-- Code that removes `n` words below the top words, with the `SWAP` `sw` of the number of the
top words: each `SWAP` and `POP` removes one word and moves the first of the top words to
their end. -/
def removeCode (sw : Opcode) : Nat → List Opcode
  | 0 => []
  | n + 1 => sw :: .pop :: removeCode sw n

/-- Code that replaces the top `n` words `st` of the stack by the words `gather st srcs`. The
code is empty for the indices `0, …, n - 1`. There is no code when an index is not below `n`,
or when a word is out of the reach of `DUP16` and `SWAP16`. -/
def shuffle (n : Nat) (srcs : List Nat) : Option (List Opcode) :=
  if srcs = List.range n then some []
  else if srcs.all (fun i => decide (i < n)) = true then
    match srcs with
    | [] => some (List.replicate n .pop)
    | _ :: rest =>
        match swapOpcode rest.length with
        | none => none
        | some sw =>
            match copyCode (unrotateBy n srcs) with
            | none => none
            | some c => some (c ++ removeCode sw n)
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

/-- `n` moves of the first element to the end commute with a map. -/
theorem rotateBy_map {α β : Type} (f : α → β) : ∀ (n : Nat) (xs : List α),
    rotateBy n (xs.map f) = (rotateBy n xs).map f
  | 0, _ => rfl
  | n + 1, xs => by
      show rotateBy n (rotateOnce (xs.map f)) = (rotateBy n (rotateOnce xs)).map f
      rw [rotateOnce_map, rotateBy_map f n]

/-- The move of the first element to the end is the inverse of the move of the last element to
the start. -/
theorem rotateOnce_unrotateOnce {α : Type} (xs : List α) :
    rotateOnce (unrotateOnce xs) = xs := by
  unfold unrotateOnce
  cases h : xs.reverse with
  | nil =>
    have hx : xs = [] := by simpa using h
    subst hx
    rfl
  | cons y t =>
    have hx : xs = t.reverse ++ [y] := by
      rw [← List.reverse_reverse xs, h, List.reverse_cons]
    simp [rotateOnce, hx]

/-- `n` moves of the first element to the end are the inverse of `n` moves of the last element
to the start. -/
theorem rotateBy_unrotateBy {α : Type} : ∀ (n : Nat) (xs : List α),
    rotateBy n (unrotateBy n xs) = xs
  | 0, _ => rfl
  | n + 1, xs => by
      show rotateBy n (rotateOnce (unrotateOnce (unrotateBy n xs))) = xs
      rw [rotateOnce_unrotateOnce, rotateBy_unrotateBy n]

/-- A move of the first element to the end keeps the elements. -/
theorem mem_rotateOnce {α : Type} {x : α} {xs : List α} : x ∈ rotateOnce xs ↔ x ∈ xs := by
  cases xs with
  | nil => exact Iff.rfl
  | cons y t => simp [rotateOnce, or_comm]

/-- `n` moves of the last element to the start keep the elements. -/
theorem mem_unrotateBy {α : Type} {x : α} : ∀ {n : Nat} {xs : List α},
    x ∈ unrotateBy n xs ↔ x ∈ xs
  | 0, _ => Iff.rfl
  | n + 1, xs => by
      show x ∈ (rotateOnce (unrotateBy n xs).reverse).reverse ↔ x ∈ xs
      rw [List.mem_reverse, mem_rotateOnce, List.mem_reverse, mem_unrotateBy]

/-- A move of the first element to the end keeps the length. -/
theorem length_rotateOnce {α : Type} (xs : List α) : (rotateOnce xs).length = xs.length := by
  cases xs with
  | nil => rfl
  | cons y t => simp [rotateOnce]

/-- `n` moves of the last element to the start keep the length. -/
theorem length_unrotateBy {α : Type} : ∀ (n : Nat) (xs : List α),
    (unrotateBy n xs).length = xs.length
  | 0, _ => rfl
  | n + 1, xs => by
      show (rotateOnce (unrotateBy n xs).reverse).reverse.length = xs.length
      rw [List.length_reverse, length_rotateOnce, List.length_reverse, length_unrotateBy n]

/-- The code that removes `n` words has `2 * n` opcodes. -/
theorem length_removeCode (sw : Opcode) : ∀ n : Nat, (removeCode sw n).length = 2 * n
  | 0 => rfl
  | n + 1 => by
      show (removeCode sw n).length + 1 + 1 = 2 * (n + 1)
      rw [length_removeCode sw n]
      omega

/-! #### The run of the code -/

section Run

open Machine

variable {cd : CallData} {code : List Opcode} {st rest : List Nat} {mem : List Nat}
  {σ : Nat → Nat}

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

/-- The copies of the words at the indices `ys` go on top of the stack. -/
theorem copyCode_goes : ∀ {ys : List Nat} {c : List Opcode} {p : Nat}, copyCode ys = some c →
    CodeAt code p c → (∀ y ∈ ys, y < st.length) →
    st.length + ys.length + rest.length ≤ 1024 →
    Goes cd code ⟨p, st ++ rest, mem, σ⟩ ⟨p + c.length, gather st ys ++ (st ++ rest), mem, σ⟩
  | [], c, p, h, _, _, _ => by
      cases h
      exact Goes.refl _
  | y :: ys, c, p, h, hc, hys, hb => by
      simp only [copyCode] at h
      cases hc₀ : copyCode ys with
      | none => rw [hc₀] at h; cases h
      | some c₀ =>
        rw [hc₀] at h
        cases hd : dupOpcode (y + ys.length) with
        | none => rw [hd] at h; cases h
        | some d =>
          rw [hd] at h
          cases h
          obtain ⟨hi, rfl⟩ := dupOpcode_eq_some hd
          have hb' : st.length + ys.length + rest.length ≤ 1024 := by
            rw [List.length_cons] at hb
            omega
          have ih := copyCode_goes hc₀ hc.left
            (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy')) hb'
          have hy : y < st.length := hys y (List.mem_cons_self ..)
          have hv : nth? (gather st ys ++ (st ++ rest)) (y + ys.length) =
              some (nthD st y 0) := by
            rw [Nat.add_comm, ← length_gather st ys, nth?_append_add]
            exact nth?_append_of_some rest (nth?_nthD st y 0 hy)
          have hstep := goes_dup (cd := cd) (mem := mem) (σ := σ) ⟨y + ys.length, hi⟩
            hc.right.head hv (by
              rw [List.length_append, length_gather, List.length_append]
              rw [List.length_cons] at hb
              omega)
          rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
          exact ih.trans hstep

/-- Each `SWAP` and `POP` removes one word below the top words. -/
theorem removeCode_goes {k : Nat} (hk : k < 16) : ∀ (old top : List Nat) (p : Nat),
    top.length = k + 1 → CodeAt code p (removeCode (.swap ⟨k, hk⟩) old.length) →
    top.length + old.length + rest.length ≤ 1024 →
    Goes cd code ⟨p, top ++ (old ++ rest), mem, σ⟩
      ⟨p + (removeCode (.swap ⟨k, hk⟩) old.length).length, rotateBy old.length top ++ rest,
        mem, σ⟩
  | [], _, _, _, _, _ => Goes.refl _
  | s :: old, top, p, htop, hc, hb => by
      cases top with
      | nil => cases htop
      | cons x t =>
        have ht : t.length = k := Nat.succ.inj htop
        have hc' : CodeAt code p (.swap ⟨k, hk⟩ :: .pop :: removeCode (.swap ⟨k, hk⟩) old.length) :=
          hc
        rw [List.length_cons, List.length_cons] at hb
        have hswap := goes_swap (cd := cd) (mem := mem) (σ := σ) (p := p)
          (st := x :: (t ++ (s :: (old ++ rest)))) ⟨k, hk⟩ hc'.head
          (exchange_append_of_length ht)
          (by simp only [List.length_cons, List.length_append]; omega)
        have hpop := goes_pop (cd := cd) (mem := mem) (σ := σ) (p := p + 1)
          (st := t ++ x :: (old ++ rest)) (a := s) hc'.tail.head
          (by simp only [List.length_cons, List.length_append]; omega)
        have ih := removeCode_goes hk old
          (t ++ [x]) (p + 1 + 1) (by rw [List.length_append, List.length_singleton, ht])
          hc'.tail.tail (by rw [List.length_append, List.length_singleton]; omega)
        rw [List.append_assoc] at ih
        have hlen : p + (removeCode (.swap ⟨k, hk⟩) (s :: old).length).length =
            p + 1 + 1 + (removeCode (.swap ⟨k, hk⟩) old.length).length := by
          show p + ((removeCode (.swap ⟨k, hk⟩) old.length).length + 1 + 1) = _
          omega
        rw [hlen]
        exact (hswap.trans hpop).trans ih

/-- A `POP` for each word removes the words. -/
theorem pops_goes : ∀ (old : List Nat) (p : Nat),
    CodeAt code p (List.replicate old.length Opcode.pop) → old.length + rest.length ≤ 1024 →
    Goes cd code ⟨p, old ++ rest, mem, σ⟩ ⟨p + old.length, rest, mem, σ⟩
  | [], _, _, _ => Goes.refl _
  | s :: old, p, hc, hb => by
      have hc' : CodeAt code p (.pop :: List.replicate old.length Opcode.pop) := hc
      rw [List.length_cons] at hb
      have hpop := goes_pop (cd := cd) (mem := mem) (σ := σ) (p := p) (st := old ++ rest)
        (a := s) hc'.head (by rw [List.length_append]; omega)
      have ih := pops_goes old (p + 1) hc'.tail (by omega)
      rw [List.length_cons, show p + (old.length + 1) = p + 1 + old.length by omega]
      exact hpop.trans ih

/-- The run of the shuffle: the top `n` words `st` become the words `gather st srcs`, and the
words below them, the memory, and the storage stay as they are. -/
theorem shuffle_goes {n : Nat} {srcs : List Nat} {frag : List Opcode} {p : Nat}
    (h : shuffle n srcs = some frag) (hc : CodeAt code p frag) (hst : st.length = n)
    (hb : n + srcs.length + rest.length ≤ 1024) :
    Goes cd code ⟨p, st ++ rest, mem, σ⟩ ⟨p + frag.length, gather st srcs ++ rest, mem, σ⟩ := by
  subst hst
  unfold shuffle at h
  split at h
  · rename_i hid
    cases h
    rw [hid, gather_range]
    exact Goes.refl _
  · split at h
    · rename_i hall
      have hlt : ∀ y ∈ srcs, y < st.length := by
        intro y hy
        have := List.all_eq_true.mp hall y hy
        exact of_decide_eq_true this
      cases srcs with
      | nil =>
        cases h
        rw [List.length_replicate]
        exact pops_goes st p hc (by rw [List.length_nil] at hb; omega)
      | cons y ys =>
        simp only at h
        cases hsw : swapOpcode ys.length with
        | none => rw [hsw] at h; cases h
        | some sw =>
          rw [hsw] at h
          cases hcp : copyCode (unrotateBy st.length (y :: ys)) with
          | none => rw [hcp] at h; cases h
          | some c =>
            rw [hcp] at h
            cases h
            obtain ⟨hk, rfl⟩ := swapOpcode_eq_some hsw
            have hcopy := copyCode_goes (cd := cd) (rest := rest) (mem := mem) (σ := σ) hcp
              hc.left (fun y' hy' => hlt y' (mem_unrotateBy.mp hy'))
              (by rw [length_unrotateBy]; exact hb)
            have hrem := removeCode_goes (cd := cd) (rest := rest) (mem := mem) (σ := σ) hk st
              (gather st (unrotateBy st.length (y :: ys))) (p + c.length)
              (by rw [length_gather, length_unrotateBy]; rfl) hc.right
              (by rw [length_gather, length_unrotateBy]; omega)
            have hrot : rotateBy st.length (gather st (unrotateBy st.length (y :: ys))) =
                gather st (y :: ys) := by
              unfold gather
              rw [rotateBy_map, rotateBy_unrotateBy]
            rw [hrot] at hrem
            rw [List.length_append, ← Nat.add_assoc]
            exact hcopy.trans hrem
    · cases h

end Run

end Sonatina
