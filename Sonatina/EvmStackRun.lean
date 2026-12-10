import Sonatina.EvmStructural
import Sonatina.EvmLower
import Sonatina.VerifiedBytecode
import Sonatina.ListNat
import Prelude.Eq

/-!
# Runs of opcodes on the stack

`StackRun cd mem c st st'` is a run of the opcodes `c` from the stack `st` to the stack `st'`
by the steps of the structural semantics (`EvmState.pureStep`): there is no program counter,
no opcode of the run reads or writes the storage or leaves to an address, and each step keeps
the memory `mem`. A run is data: a list of steps, each with the identity of the step of its
opcode and the next stack. `StackRun.length` is the number of its steps.

`DUP`, `SWAP`, and `POP` have a run of one opcode (`StackRun.dup`, `StackRun.swap`,
`StackRun.pop`). `shuffle_stackRun` is the run of the code `shuffle n srcs`: the top `n` words
`st` of the stack become the words `gather st srcs`, and the words below them stay as they are.

`StackRun.OfCode cd mem code st st'` is a run of the opcodes of an optional code, and no data
when there is no code. `copyCodeRun` and `shuffleRun` are the runs of `copyCode ys` and of
`shuffle st.length srcs` in this form. Each one is a function of the indices and of the words
of the stack above `rest`, by recursion on the lists, so the steps of a run of a closed code are
the same for each word of the stack. `StackRun.ofCode` gives the run of the opcodes `c` from an
equation `code = some c`.

The steps of `evmSemantics` on a state with a stack, a memory, and a heap, each as an identity:

- `evmSemantics_plain_next`, `evmSemantics_plain_pure`: an opcode with no use of the storage
  and no address has the step of the machine on the stack and the memory, with the same heap;
- `evmSemantics_goto`, `evmSemantics_iftrue_taken`, `evmSemantics_iftrue_skipped`,
  `evmSemantics_pushLabel`: the instructions with a reference to a label;
- `evmSemantics_leave`: a `JUMP` leaves to the address on the stack;
- `evmSemantics_revert`: a `REVERT` of no bytes stops the run.

`firstAt_of_mem` gives the reference of a return point at the address of a label, when no other
reference of the point has this address, and `firstAtOfMem` gives this reference as data.

Reference: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Section 9 (the execution model) and Appendix H.2.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude ListNat
open scoped Prelude

/-! ### Rotations and ranges -/

/-- The reverse of a list before a list `acc` is the reverse of the list, and `acc` after
it. -/
private def reverseAuxAppend {α : Type} :
    (t acc : List α) → List.reverseAux t acc ≡ List.reverseAux t [] ++ acc
  | [], _ => .refl
  | z :: t, acc =>
    (reverseAuxAppend t (z :: acc)).trans
      ((appendSingleAppend z acc (List.reverseAux t [])).symm.trans
        (Identity.cong (· ++ acc) (reverseAuxAppend t [z]).symm))

/-- The reverse of a list with a last element `y` has the first element `y`. -/
private def reverseAuxSnoc {α : Type} (y : α) :
    (t acc : List α) → List.reverseAux (t ++ [y]) acc ≡ y :: List.reverseAux t acc
  | [], _ => .refl
  | z :: t, acc => reverseAuxSnoc y t (z :: acc)

/-- The reverse of the reverse of a list before `acc`, before `acc'`, is the reverse of `acc`
before the list and `acc'`. -/
private def reverseAuxReverseAux {α : Type} :
    (xs acc acc' : List α) →
      List.reverseAux (List.reverseAux xs acc) acc' ≡ List.reverseAux acc (xs ++ acc')
  | [], _, _ => .refl
  | z :: t, acc, acc' => reverseAuxReverseAux t (z :: acc) acc'

/-- The reverse of the reverse of a list is the list. -/
private def reverseReverse {α : Type} (xs : List α) : xs.reverse.reverse ≡ xs :=
  (reverseAuxReverseAux xs [] []).trans (appendNil xs)

/-- The move of the first element to the end, the reverse, and the move of the first element to
the end give the reverse. -/
private def rotateOnceReverseRotateOnce {α : Type} :
    (zs : List α) → rotateOnce (rotateOnce zs).reverse ≡ zs.reverse
  | [] => .refl
  | y :: t =>
    (Identity.cong rotateOnce (reverseAuxSnoc y t [])).trans (reverseAuxAppend t [y]).symm

/-- The move of the first element to the end is the inverse of the move of the last element to
the start. -/
private def rotateOnceUnrotateOnce {α : Type} (xs : List α) :
    rotateOnce (unrotateOnce xs) ≡ xs :=
  (rotateOnceReverseRotateOnce xs.reverse).trans (reverseReverse xs)

/-- `n` moves of the first element to the end are the inverse of `n` moves of the last element
to the start. -/
private def rotateByUnrotateBy {α : Type} :
    (n : Nat) → (xs : List α) → rotateBy n (unrotateBy n xs) ≡ xs
  | 0, _ => .refl
  | n + 1, xs =>
    (Identity.cong (rotateBy n) (rotateOnceUnrotateOnce (unrotateBy n xs))).trans
      (rotateByUnrotateBy n xs)

/-- A move of the first element to the end commutes with a map. -/
private def rotateOnceMap {α β : Type} (f : α → β) :
    (xs : List α) → rotateOnce (xs.map f) ≡ (rotateOnce xs).map f
  | [] => .refl
  | x :: t => (mapAppend f t [x]).symm

/-- `n` moves of the first element to the end commute with a map. -/
private def rotateByMap {α β : Type} (f : α → β) :
    (n : Nat) → (xs : List α) → rotateBy n (xs.map f) ≡ (rotateBy n xs).map f
  | 0, _ => .refl
  | n + 1, xs =>
    (Identity.cong (rotateBy n) (rotateOnceMap f xs)).trans (rotateByMap f n (rotateOnce xs))

/-- The words at the indices `srcs` after `n` moves of the last index to the start, after `n`
moves of the first word to the end, are the words at the indices `srcs`. -/
private def rotateByGatherUnrotateBy (st : List Nat) (n : Nat) (srcs : List Nat) :
    rotateBy n (gather st (unrotateBy n srcs)) ≡ gather st srcs :=
  (rotateByMap (fun i => nthD st i 0) n (unrotateBy n srcs)).trans
    (Identity.cong (gather st) (rotateByUnrotateBy n srcs))

/-- The numbers below `k` before a list `acc` are the numbers below `k`, and `acc` after
them. -/
private def rangeLoopAppend :
    (k : Nat) → (acc : List Nat) → List.range.loop k acc ≡ List.range.loop k [] ++ acc
  | 0, _ => .refl
  | k + 1, acc =>
    (rangeLoopAppend k (k :: acc)).trans
      ((appendSingleAppend k acc (List.range.loop k [])).symm.trans
        (Identity.cong (· ++ acc) (rangeLoopAppend k [k]).symm))

/-- The first `k + 1` words of a stack with more than `k` words are its first `k` words and
its word `k`. -/
private def takeSucc :
    (st : List Nat) → (k : Nat) → k < st.length →
      List.take (k + 1) st ≡ List.take k st ++ [nthD st k 0]
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => .refl
  | x :: t, k + 1, h => Identity.cong (x :: ·) (takeSucc t k (Nat.lt_of_succ_lt_succ h))

/-- The words of a stack at the indices below `k` are its first `k` words, for `k` at most the
number of its words. -/
private def gatherRangeTake (st : List Nat) :
    (k : Nat) → k ≤ st.length → gather st (List.range k) ≡ List.take k st
  | 0, _ => .refl
  | k + 1, h =>
    (Identity.cong (gather st) (rangeLoopAppend k [k])).trans
      ((mapAppend (fun i => nthD st i 0) (List.range k) [k]).trans
        ((Identity.cong (· ++ [nthD st k 0])
            (gatherRangeTake st k (Nat.le_of_succ_le h))).trans
          (takeSucc st k h).symm))

/-- The first words of a stack, as many as the stack has, are the stack. -/
private def takeLength : (st : List Nat) → List.take st.length st ≡ st
  | [] => .refl
  | x :: t => Identity.cong (x :: ·) (takeLength t)

/-- The words of a stack at all its indices in order are the stack. -/
private def gatherRange (st : List Nat) : gather st (List.range st.length) ≡ st :=
  (gatherRangeTake st st.length (Nat.le_refl _)).trans (takeLength st)

/-- The gathered words have the number of the indices. -/
private theorem length_gather_eq (st : List Nat) :
    ∀ idxs : List Nat, (gather st idxs).length = idxs.length
  | [] => rfl
  | _ :: idxs => congrArg Nat.succ (length_gather_eq st idxs)

/-- A move of the first element to the end keeps the length. -/
private theorem length_rotateOnce_eq {α : Type} :
    ∀ xs : List α, (rotateOnce xs).length = xs.length
  | [] => rfl
  | x :: t => length_append_add t [x]

/-- `n` moves of the first element to the end keep the length. -/
private theorem length_rotateBy_eq {α : Type} :
    ∀ (n : Nat) (xs : List α), (rotateBy n xs).length = xs.length
  | 0, _ => rfl
  | n + 1, xs => (length_rotateBy_eq n (rotateOnce xs)).trans (length_rotateOnce_eq xs)

/-- `n` moves of the last element to the start keep the length. -/
private theorem length_unrotateBy_eq {α : Type} (n : Nat) (xs : List α) :
    (unrotateBy n xs).length = xs.length :=
  (length_rotateBy_eq n (unrotateBy n xs)).symm.trans
    (congrArg List.length (rotateByUnrotateBy n xs).toEq)

/-- A move of the first element to the end keeps each element. -/
private theorem mem_rotateOnce_of_mem {α : Type} {x : α} :
    ∀ {xs : List α}, x ∈ xs → x ∈ rotateOnce xs
  | y :: t, h => by
    cases h with
    | head => exact List.mem_append_right t (List.mem_cons_self ..)
    | tail _ h' => exact List.mem_append_left [y] h'

/-- `n` moves of the first element to the end keep each element. -/
private theorem mem_rotateBy_of_mem {α : Type} {x : α} :
    ∀ (n : Nat) {xs : List α}, x ∈ xs → x ∈ rotateBy n xs
  | 0, _, h => h
  | n + 1, _, h => mem_rotateBy_of_mem n (mem_rotateOnce_of_mem h)

/-- An element of a list after `n` moves of the last element to the start is an element of the
list. -/
private theorem mem_of_mem_unrotateBy {α : Type} {x : α} {n : Nat} {xs : List α}
    (h : x ∈ unrotateBy n xs) : x ∈ xs :=
  Identity.transport (fun l : List α => x ∈ l) (rotateByUnrotateBy n xs)
    (mem_rotateBy_of_mem n h)

/-- Each element of a list with the test of all its elements below `n` is below `n`. -/
private theorem lt_of_all_lt {n : Nat} :
    ∀ {xs : List Nat}, xs.all (fun i => decide (i < n)) = true → ∀ y ∈ xs, y < n
  | _, h, _, hy => of_decide_eq_true (all_of_mem (p := fun i => decide (i < n)) h hy)

/-- The length of a stack with the words `top` above the words `st` and `rest`. -/
private theorem length_stack_eq (top st rest : List Nat) :
    (top ++ (st ++ rest)).length = st.length + top.length + rest.length :=
  (length_append_add top (st ++ rest)).trans
    ((congrArg (top.length + ·) (length_append_add st rest)).trans
      ((Nat.add_left_comm top.length st.length rest.length).trans
        (Nat.add_assoc st.length top.length rest.length).symm))

/-! ### The step of an opcode on the stack -/

/-- The step of an opcode on the stack and the memory, from its step on the machine with no
program: a next configuration in the bound of the stack gives the stack and the memory of the
configuration. -/
def EvmState.pureStep_next {cd : CallData} {o : Opcode} {st mem : List Nat} {m' : Machine}
    (he : (⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] o ≡ some (.next m'))
    (hb : m'.stack.length ≤ 1024) :
    EvmState.pureStep cd o (st, mem) ≡ .inr (.inr (none, (m'.stack, m'.memory))) :=
  Identity.cong
    (fun r : Option Step =>
      (match r with
        | none => .inl .fault
        | some (.next m) => .inr (.inr (none, (m.stack, m.memory)))
        | some (.returned d _) => .inr (.inl d)
        | some .reverted => .inl .stop : EvmState.Pure (Option Nat)))
    ((Identity.cong (fun r : Option Step => r.bind Machine.bounded) he).trans (iteTrue _ hb))

/-! ### Runs -/

/-- The opcodes `c` take the stack `st` to the stack `st'` with the memory `mem`: each opcode
has no use of the storage and no address, and its step keeps the memory. -/
inductive StackRun (cd : CallData) (mem : List Nat) :
    List Opcode → List Nat → List Nat → Type
  /-- The run of no opcode keeps the stack. -/
  | nil (st : List Nat) : StackRun cd mem [] st st
  /-- The step of an opcode from `st` to `st'`, and a run of the next opcodes from `st'`. -/
  | cons {o : Opcode} {c : List Opcode} {st st' st'' : List Nat} : o.kind ≡ .other →
      EvmState.pureStep cd o (st, mem) ≡ .inr (.inr (none, (st', mem))) →
      StackRun cd mem c st' st'' → StackRun cd mem (o :: c) st st''

namespace StackRun

variable {cd : CallData} {mem : List Nat}

/-- The number of the steps of a run. -/
def length {c : List Opcode} {st st' : List Nat} : StackRun cd mem c st st' → Nat
  | .nil _ => 0
  | .cons _ _ r => r.length + 1

/-- Two runs in sequence. -/
def append {st : List Nat} {c c' : List Opcode} {st' st'' : List Nat}
    (h : StackRun cd mem c st st') (h' : StackRun cd mem c' st' st'') :
    StackRun cd mem (c ++ c') st st'' :=
  match h, h' with
  | .nil _, h' => h'
  | .cons hk hs r, h' => .cons hk hs (r.append h')

variable {st : List Nat}

/-- The run of one opcode, from its step. -/
def one {o : Opcode} {st' : List Nat} (hk : o.kind ≡ .other)
    (hs : EvmState.pureStep cd o (st, mem) ≡ .inr (.inr (none, (st', mem)))) :
    StackRun cd mem [o] st st' :=
  .cons hk hs (.nil st')

/-- `DUP` of the word `n` of the stack. -/
def dup (n : Fin 16) {v : Nat} (hv : nth? st n.val = some v) (hb : st.length + 1 ≤ 1024) :
    StackRun cd mem [.dup n] st (v :: st) :=
  one .refl
    (EvmState.pureStep_next (m' := ⟨0 + 1, v :: st, mem, fun _ => 0⟩)
      (Identity.cong
        (fun o : Option Nat =>
          o.map fun w => Machine.advance ⟨0, st, mem, fun _ => 0⟩ (w :: st))
        (Identity.ofEq hv))
      hb)

/-- `SWAP` of the first word with the word `n + 1` of the stack. -/
def swap (n : Fin 16) {st' : List Nat} (hx : exchange st n.val = some st')
    (hb : st'.length ≤ 1024) : StackRun cd mem [.swap n] st st' :=
  one .refl
    (EvmState.pureStep_next (m' := ⟨0 + 1, st', mem, fun _ => 0⟩)
      (Identity.cong
        (fun o : Option (List Nat) => o.map (Machine.advance ⟨0, st, mem, fun _ => 0⟩))
        (Identity.ofEq hx))
      hb)

/-- `POP`. -/
def pop {a : Nat} (hb : st.length ≤ 1024) : StackRun cd mem [.pop] (a :: st) st :=
  one .refl (EvmState.pureStep_next (m' := ⟨0 + 1, st, mem, fun _ => 0⟩) .refl hb)

/-- A run of the opcodes of `code` from the stack `st` to the stack `st'` when `code` has a
value, and no data when it has none. -/
def OfCode (cd : CallData) (mem : List Nat) (code : Option (List Opcode))
    (st st' : List Nat) : Type :=
  match code with
  | some c => StackRun cd mem c st st'
  | none => Unit

/-- The run of the opcodes `c`, from a run of a code with the value `c`. -/
def ofCode {code : Option (List Opcode)} {c : List Opcode} {st' : List Nat}
    (h : code = some c) (r : OfCode cd mem code st st') : StackRun cd mem c st st' :=
  Eq.rec (motive := fun o _ => OfCode cd mem o st st') r h

end StackRun

/-! ### The stack shuffle -/

section Shuffle

variable {cd : CallData} {mem st rest : List Nat}

/-- A run of a code and the `DUP` of the word `i` of its last stack, when this `DUP` is an
opcode. -/
private def copyStepRun {s₀ s₁ : List Nat} {v : Nat} (i : Nat) (hv : nth? s₁ i = some v)
    (hb : s₁.length + 1 ≤ 1024) :
    (o : Option (List Opcode)) → StackRun.OfCode cd mem o s₀ s₁ →
      StackRun.OfCode cd mem
        (match o with
          | none => none
          | some c =>
            match dupOpcode i with
            | none => none
            | some d => some (c ++ [d]))
        s₀ (v :: s₁)
  | none, _ => ()
  | some c, r =>
    diteElim
      (M := fun od : Option Opcode =>
        StackRun.OfCode cd mem
          (match od with
            | none => none
            | some d => some (c ++ [d]))
          s₀ (v :: s₁))
      _
      (fun hi =>
        StackRun.append (show StackRun cd mem c s₀ s₁ from r) (StackRun.dup ⟨i, hi⟩ hv hb))
      (fun _ => ())

/-- The run of the code `copyCode ys`: the copies of the words at the indices `ys` go on top of
the stack. The stack with the copies has at most 1024 words. -/
def copyCodeRun : (ys : List Nat) → (∀ y ∈ ys, y < st.length) →
    (gather st ys ++ (st ++ rest)).length ≤ 1024 →
    StackRun.OfCode cd mem (copyCode ys) (st ++ rest) (gather st ys ++ (st ++ rest))
  | [], _, _ => StackRun.nil (st ++ rest)
  | y :: ys, hys, hb =>
    have hy : y < st.length := hys y (List.mem_cons_self ..)
    have hidx : (gather st ys).length + y = y + ys.length :=
      (congrArg (· + y) (length_gather_eq st ys)).trans (Nat.add_comm ys.length y)
    have hv : nth? (gather st ys ++ (st ++ rest)) (y + ys.length) = some (nthD st y 0) :=
      hidx ▸ (nth?_append_add (gather st ys) (st ++ rest) y).trans
        (nth?_append_of_some rest (nth?_nthD st y 0 hy))
    copyStepRun (y + ys.length) hv hb (copyCode ys)
      (copyCodeRun ys (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy'))
        (Nat.le_of_succ_le hb))

/-- The copies of the words at the indices `ys` go on top of the stack. -/
def copyCode_stackRun {ys : List Nat} {c : List Opcode} (h : copyCode ys = some c)
    (hys : ∀ y ∈ ys, y < st.length) (hb : st.length + ys.length + rest.length ≤ 1024) :
    StackRun cd mem c (st ++ rest) (gather st ys ++ (st ++ rest)) :=
  StackRun.ofCode h
    (copyCodeRun ys hys
      (Nat.le_trans
        (Nat.le_of_eq
          ((length_stack_eq (gather st ys) st rest).trans
            (congrArg (fun m => st.length + m + rest.length) (length_gather_eq st ys))))
        hb))

/-- The run of the code that removes the words `old` below the words `top`: each `SWAP` and
`POP` removes one word and moves the first of the top words to their end. The stack has at
most 1024 words. -/
def removeCodeRun {k : Nat} (hk : k < 16) : (old top : List Nat) → top.length = k + 1 →
    (top ++ (old ++ rest)).length ≤ 1024 →
    StackRun cd mem (removeCode (.swap ⟨k, hk⟩) old.length) (top ++ (old ++ rest))
      (rotateBy old.length top ++ rest)
  | [], top, _, _ => StackRun.nil (top ++ rest)
  | _ :: _, [], htop, _ => (zero_ne_succ htop).elim
  | s :: old, x :: t, htop, hb =>
    have ht : t.length = k := Nat.succ.inj htop
    have hswapped : (s :: (t ++ x :: (old ++ rest))).length ≤ 1024 :=
      Nat.le_trans
        (Nat.le_of_eq (congrArg Nat.succ (length_append_cons_swap x s (old ++ rest) t))) hb
    have hpopped : (t ++ x :: (old ++ rest)).length ≤ 1024 := Nat.le_of_succ_le hswapped
    have moved : (t ++ [x]) ++ (old ++ rest) ≡ t ++ x :: (old ++ rest) :=
      appendSingleAppend x (old ++ rest) t
    (StackRun.swap (st := x :: (t ++ s :: (old ++ rest))) ⟨k, hk⟩
        (exchange_append_of_length ht) hswapped).append
      ((StackRun.pop (st := t ++ x :: (old ++ rest)) (a := s) hpopped).append
        (Identity.transport
          (fun stack : List Nat =>
            StackRun cd mem (removeCode (.swap ⟨k, hk⟩) old.length) stack
              (rotateBy old.length (t ++ [x]) ++ rest))
          moved
          (removeCodeRun hk old (t ++ [x])
            ((length_append_add t [x]).trans (congrArg Nat.succ ht))
            (Identity.transport (fun stack : List Nat => stack.length ≤ 1024) moved.symm
              hpopped))))

/-- Each `SWAP` and `POP` removes one word below the top words. -/
def removeCode_stackRun {k : Nat} (hk : k < 16) (old top : List Nat)
    (htop : top.length = k + 1) (hb : top.length + old.length + rest.length ≤ 1024) :
    StackRun cd mem (removeCode (.swap ⟨k, hk⟩) old.length) (top ++ (old ++ rest))
      (rotateBy old.length top ++ rest) :=
  removeCodeRun hk old top htop
    (Nat.le_trans
      (Nat.le_of_eq
        ((length_append_add top (old ++ rest)).trans
          ((congrArg (top.length + ·) (length_append_add old rest)).trans
            (Nat.add_assoc top.length old.length rest.length).symm)))
      hb)

/-- The run of a `POP` for each word of `old`. The stack has at most 1024 words. -/
def popsRun : (old : List Nat) → (old ++ rest).length ≤ 1024 →
    StackRun cd mem (List.replicate old.length Opcode.pop) (old ++ rest) rest
  | [], _ => StackRun.nil rest
  | s :: old, hb =>
    (StackRun.pop (st := old ++ rest) (a := s) (Nat.le_of_succ_le hb)).append
      (popsRun old (Nat.le_of_succ_le hb))

/-- A `POP` for each word removes the words. -/
def pops_stackRun (old : List Nat) (hb : old.length + rest.length ≤ 1024) :
    StackRun cd mem (List.replicate old.length Opcode.pop) (old ++ rest) rest :=
  popsRun old (Nat.le_trans (Nat.le_of_eq (length_append_add old rest)) hb)

/-- A run of a code and a run of the opcodes `c'` in sequence. -/
private def appendCodeRun {s₀ s₁ s₂ : List Nat} {c' : List Opcode} :
    (o : Option (List Opcode)) → StackRun.OfCode cd mem o s₀ s₁ → StackRun cd mem c' s₁ s₂ →
      StackRun.OfCode cd mem
        (match o with
          | none => none
          | some c => some (c ++ c'))
        s₀ s₂
  | none, _, _ => ()
  | some c, r, r' => StackRun.append (show StackRun cd mem c s₀ s₁ from r) r'

/-- The run of the code of a shuffle with indices below the number of the top words: a `POP`
for each word when there is no index, and the copies and the removal of the words below them
when there is one. -/
private def shuffleMoveRun (st rest : List Nat) : (srcs : List Nat) →
    (∀ y ∈ srcs, y < st.length) → st.length + srcs.length + rest.length ≤ 1024 →
    StackRun.OfCode cd mem
      (match srcs with
        | [] => some (List.replicate st.length .pop)
        | _ :: tail =>
          match swapOpcode tail.length with
          | none => none
          | some sw =>
            match copyCode (unrotateBy st.length srcs) with
            | none => none
            | some c => some (c ++ removeCode sw st.length))
      (st ++ rest) (gather st srcs ++ rest)
  | [], _, hb => popsRun st (Nat.le_trans (Nat.le_of_eq (length_append_add st rest)) hb)
  | y :: ys, hlt, hb =>
    have hlen : (gather st (unrotateBy st.length (y :: ys)) ++ (st ++ rest)).length ≤ 1024 :=
      Nat.le_trans
        (Nat.le_of_eq
          ((length_stack_eq (gather st (unrotateBy st.length (y :: ys))) st rest).trans
            (congrArg (fun m => st.length + m + rest.length)
              ((length_gather_eq st (unrotateBy st.length (y :: ys))).trans
                (length_unrotateBy_eq st.length (y :: ys))))))
        hb
    diteElim
      (M := fun osw : Option Opcode =>
        StackRun.OfCode cd mem
          (match osw with
            | none => none
            | some sw =>
              match copyCode (unrotateBy st.length (y :: ys)) with
              | none => none
              | some c => some (c ++ removeCode sw st.length))
          (st ++ rest) (gather st (y :: ys) ++ rest))
      _
      (fun hk =>
        appendCodeRun (copyCode (unrotateBy st.length (y :: ys)))
          (copyCodeRun (unrotateBy st.length (y :: ys))
            (fun y' hy' => hlt y' (mem_of_mem_unrotateBy hy')) hlen)
          (Identity.transport
            (fun top : List Nat =>
              StackRun cd mem (removeCode (.swap ⟨ys.length, hk⟩) st.length)
                (gather st (unrotateBy st.length (y :: ys)) ++ (st ++ rest)) (top ++ rest))
            (rotateByGatherUnrotateBy st st.length (y :: ys))
            (removeCodeRun hk st (gather st (unrotateBy st.length (y :: ys)))
              ((length_gather_eq st (unrotateBy st.length (y :: ys))).trans
                (length_unrotateBy_eq st.length (y :: ys)))
              hlen)))
      (fun _ => ())

/-- The run of the code `shuffle st.length srcs`: the top words `st` become the words
`gather st srcs`, and the words `rest` below them and the memory stay as they are. -/
def shuffleRun (st rest : List Nat) (srcs : List Nat)
    (hb : st.length + srcs.length + rest.length ≤ 1024) :
    StackRun.OfCode cd mem (shuffle st.length srcs) (st ++ rest) (gather st srcs ++ rest) :=
  iteElim (fun code => StackRun.OfCode cd mem code (st ++ rest) (gather st srcs ++ rest)) _
    (fun hid =>
      Identity.transport
        (fun top : List Nat => StackRun cd mem [] (st ++ rest) (top ++ rest))
        ((Identity.cong (gather st)
            (Dec.path (decideEq srcs (List.range st.length)) (Identity.ofEq hid))).trans
          (gatherRange st)).symm
        (StackRun.nil (st ++ rest)))
    (fun _ =>
      iteElim (fun code => StackRun.OfCode cd mem code (st ++ rest) (gather st srcs ++ rest))
        _ (fun hall => shuffleMoveRun st rest srcs (lt_of_all_lt hall) hb) (fun _ => ()))

end Shuffle

/-- The run of the shuffle: the top `n` words `st` become the words `gather st srcs`, and the
words below them and the memory stay as they are. -/
def shuffle_stackRun {cd : CallData} {mem st rest : List Nat} {n : Nat} {srcs : List Nat}
    {frag : List Opcode} (h : shuffle n srcs = some frag) (hst : st.length = n)
    (hb : n + srcs.length + rest.length ≤ 1024) :
    StackRun cd mem frag (st ++ rest) (gather st srcs ++ rest) :=
  StackRun.ofCode (hst ▸ h) (shuffleRun st rest srcs (hst ▸ hb))

/-! ### Binders and references of a listing -/

/-- A label with a binder in a listing is a binder of the listing. -/
theorem mem_binders_of_split {T : Target} {L : Type} {l a c : List (Point T L)} {ℓ : L}
    (h : l = a ++ .label ℓ :: c) : ℓ ∈ binders l :=
  h ▸ mem_binders_label a ℓ c

/-- The references of a return point of a listing are references of the listing. -/
theorem mem_references_ret {T : Target} {L : Type} {o : T.Plain} {ℓs : List L} {ℓ : L}
    (hℓ : ℓ ∈ ℓs) : ∀ {l a c : List (Point T L)}, l = a ++ .ret o ℓs :: c → ℓ ∈ references l
  | _, [], c, h => by
    subst h
    exact List.mem_append_left _ hℓ
  | _, p :: a, c, h => by
    subst h
    have ih := mem_references_ret hℓ (l := a ++ .ret o ℓs :: c) rfl
    cases p with
    | plain _ => exact ih
    | label _ => exact ih
    | jump _ _ => exact List.mem_cons_of_mem _ ih
    | ret _ _ => exact List.mem_append_right _ ih

/-! ### The first reference at an address -/

/-- The first label at the address `a` of a list with the first label `ℓ'` has a value, when
the rest of the list has one at each refutation of the address `a` of `ℓ'`. -/
private theorem firstAt_cons_isSome {L : Type} (addr : L → Nat) (a : Nat) (ℓ' : L)
    (ℓs : List L) :
    (d : Decidable (addr ℓ' = a)) → (o : Option (LabelIn ℓs)) →
      (¬addr ℓ' = a → ∃ x, o = some x) →
      ∃ z : LabelIn (ℓ' :: ℓs),
        (match d with
          | isTrue _ => some ⟨ℓ', .here⟩
          | isFalse _ =>
            match o with
            | none => none
            | some x => some ⟨x.1, .there x.2⟩ : Option (LabelIn (ℓ' :: ℓs))) = some z
  | isTrue _, _, _ => ⟨_, rfl⟩
  | isFalse _, some _, _ => ⟨_, rfl⟩
  | isFalse n, none, t => (t n).elim fun _ e => nomatch e

/-- A return point has a reference at the address of each of its references. -/
theorem firstAt_isSome_of_mem {L : Type} (addr : L → Nat) {ℓ : L} :
    ∀ {ℓs : List L}, ℓ ∈ ℓs → ∃ x : LabelIn ℓs, firstAt addr (addr ℓ) ℓs = some x
  | [], h => nomatch h
  | ℓ' :: ℓs, h =>
    firstAt_cons_isSome addr (addr ℓ) ℓ' ℓs (Nat.decEq (addr ℓ') (addr ℓ))
      (firstAt addr (addr ℓ) ℓs)
      (fun hne => firstAt_isSome_of_mem addr
        (mem_of_mem_cons_of_ne h fun e => hne (congrArg addr e.symm)))

/-- The first reference of a return point at the address of its reference `ℓ` is `ℓ`, when no
other reference of the point has this address. -/
theorem firstAt_of_mem {L : Type} (addr : L → Nat) {ℓ : L} {ℓs : List L} (hℓ : ℓ ∈ ℓs)
    (hinj : ∀ ℓ' ∈ ℓs, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    ∃ x : LabelIn ℓs, firstAt addr (addr ℓ) ℓs = some x ∧ x.1 = ℓ :=
  match firstAt_isSome_of_mem addr hℓ with
  | ⟨x, hx⟩ => ⟨x, hx, hinj x.1 (firstAt_spec ℓs x hx).2 (firstAt_spec ℓs x hx).1⟩

/-- The first reference of a return point at the address of its reference `ℓ`, when no other
reference of the point has this address: the reference with its position, the identity of the
first reference at the address and this reference, and the identity of its label and `ℓ`. -/
def firstAtOfMem {L : Type} (addr : L → Nat) {ℓ : L} {ℓs : List L} (hℓ : ℓ ∈ ℓs)
    (hinj : ∀ ℓ' ∈ ℓs, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    (x : LabelIn ℓs) × ((firstAt addr (addr ℓ) ℓs ≡ some x) × (x.1 ≡ ℓ)) :=
  let found := valueOfSome (firstAt addr (addr ℓ) ℓs) (firstAt_isSome_of_mem addr hℓ)
  ⟨found.1, found.2,
    Identity.ofEq
      (hinj found.1.1 (firstAt_spec ℓs found.1 found.2.toEq).2
        (firstAt_spec ℓs found.1 found.2.toEq).1)⟩

/-! ### The steps of the structural semantics -/

section Steps

variable {cd : CallData} {st mem : List Nat} {h : Heap Nat Nat}

/-- The step of an opcode with no use of the storage and no address keeps the heap. -/
def evmSemantics_plain_other {o : Opcode} (hk : o.kind ≡ .other)
    (x : List Nat × List Nat) :
    (evmSemantics cd).plain o (x, h) ≡ keepResource h (EvmState.pureStep cd o x) :=
  Identity.transport
    (fun u : OpcodeKind =>
      EvmState.stepOf cd o u (x, h) ≡ keepResource h (EvmState.pureStep cd o x))
    hk.symm .refl

/-- An opcode with no use of the storage and no address goes to the next stack and memory of
the machine, with the same heap. -/
def evmSemantics_plain_next {o : Opcode} (hk : o.kind ≡ .other) {m : Machine}
    (he : (⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] o ≡ some (.next m))
    (hb : m.stack.length ≤ 1024) :
    (evmSemantics cd).plain o ((st, mem), h) ≡ .inr (none, ((m.stack, m.memory), h)) :=
  (evmSemantics_plain_other hk (st, mem)).trans
    (Identity.cong (keepResource h) (EvmState.pureStep_next he hb))

/-- A step of the stack keeps the heap. -/
def evmSemantics_plain_pure {o : Opcode} (hk : o.kind ≡ .other) {st' : List Nat}
    (hs : EvmState.pureStep cd o (st, mem) ≡ .inr (.inr (none, (st', mem)))) :
    (evmSemantics cd).plain o ((st, mem), h) ≡ .inr (none, ((st', mem), h)) :=
  (evmSemantics_plain_other hk (st, mem)).trans (Identity.cong (keepResource h) hs)

/-- A jump to a label. -/
def evmSemantics_goto (a : Nat) (hb : st.length + 1 ≤ 1024) :
    (evmSemantics cd).jump .goto a ((st, mem), h) ≡ .inr (true, ((st, mem), h)) :=
  Identity.cong (keepResource h)
    (iteTrue (a := (.inr (.inr (true, (st, mem))) : EvmState.Pure Bool)) _ hb)

/-- A jump on a flag that is not zero. -/
def evmSemantics_iftrue_taken (a : Nat) {flag : Nat} (hflag : flag ≠ 0)
    (hb : st.length + 2 ≤ 1024) :
    (evmSemantics cd).jump .iftrue a ((flag :: st, mem), h) ≡ .inr (true, ((st, mem), h)) :=
  Identity.cong (keepResource h)
    ((iteTrue (b := (.inl Halt.fault : EvmState.Pure Bool)) _ hb).trans
      (iteFalse (b := (.inr (.inr (true, (st, mem))) : EvmState.Pure Bool)) _ hflag))

/-- A jump on the flag zero goes on. -/
def evmSemantics_iftrue_skipped (a : Nat) (hb : st.length + 2 ≤ 1024) :
    (evmSemantics cd).jump .iftrue a ((0 :: st, mem), h) ≡ .inr (false, ((st, mem), h)) :=
  Identity.cong (keepResource h)
    (iteTrue (a := (.inr (.inr (false, (st, mem))) : EvmState.Pure Bool)) _ hb)

/-- The push of the address of a label below `2 ^ 16`. -/
def evmSemantics_pushLabel {a : Nat} (ha : a < 2 ^ 16) (hb : st.length + 1 ≤ 1024) :
    (evmSemantics cd).jump .pushLabel a ((st, mem), h) ≡
      .inr (false, ((a :: st, mem), h)) :=
  Identity.cong (keepResource h)
    ((iteTrue (b := (.inl Halt.fault : EvmState.Pure Bool)) _ hb).trans
      (Identity.cong
        (fun w : Nat => (.inr (.inr (false, (w :: st, mem))) : EvmState.Pure Bool))
        (modSmall a (256 ^ (1 + 1)) ha)))

/-- A `JUMP` leaves to the address on the stack. -/
def evmSemantics_leave (a : Nat) :
    (evmSemantics cd).plain .jump ((a :: st, mem), h) ≡ .inr (some a, ((st, mem), h)) :=
  .refl

/-- A `REVERT` of no bytes stops the run. -/
def evmSemantics_revert (a : Nat) :
    (evmSemantics cd).plain .revert ((a :: 0 :: st, mem), h) ≡ .inl (.inl .stop) :=
  .refl

end Steps

end Sonatina
