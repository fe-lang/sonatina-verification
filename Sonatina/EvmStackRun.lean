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
`StackRun.pop`). `runSymStackRun` constructs a `StackRun` for any `DUP`/`SWAP`/`POP` sequence
validated by the symbolic stack evaluator `runSym` within peak stack bound `peakSym`.
`shuffle_stackRun` is the run of the code `shuffle n srcs`: the top `n` words `st` of the
stack become the words `gather st srcs`, and the words below them stay as they are.

`StackRun.OfCode cd mem code st st'` is a run of the opcodes of an optional code, and no data
when there is no code. `shuffleRun` is the run of `shuffle st.length srcs` in this form, so
the steps of a run of a closed code are uniform in the symbolic words of the stack.
`StackRun.ofCode` gives the run of the opcodes `c` from an equation `code = some c`.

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

/-! ### Ranges -/

/-- The numbers below `k` before a list `acc` are the numbers below `k`, and `acc` after
them. -/
private def rangeLoopAppend :
    (k : Nat) → (acc : List Nat) → List.range.loop k acc ≡ List.range.loop k [] ++ acc
  | 0, _ => .refl
  | k + 1, acc =>
    (rangeLoopAppend k (k :: acc)).trans
      ((appendSingleAppend k acc (List.range.loop k [])).symm.trans
        (Identity.cong (· ++ acc) (rangeLoopAppend k [k]).symm))

/-- The length of `List.range.loop k acc` is `k + acc.length`. -/
private theorem length_range_loop : ∀ (k : Nat) (acc : List Nat),
    (List.range.loop k acc).length = k + acc.length
  | 0, acc => (Nat.zero_add acc.length).symm
  | k + 1, acc =>
      (length_range_loop k (k :: acc)).trans (Nat.succ_add k acc.length).symm

/-- The length of `List.range k` is `k`. -/
private theorem length_range_eq (k : Nat) : (List.range k).length = k :=
  length_range_loop k []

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

/-! ### Symbolic stack validation and the stack shuffle -/

section Shuffle

variable {cd : CallData} {mem st rest : List Nat}

private theorem maxNat_ge_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue h => rw [if_pos h]; exact h
  | isFalse h => rw [if_neg h]; exact Nat.le_refl a

private theorem maxNat_ge_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue h => rw [if_pos h]; exact Nat.le_refl b
  | isFalse h =>
      rw [if_neg h]
      cases Nat.lt_or_ge b a with
      | inl hlt => exact Nat.le_of_lt hlt
      | inr hge => exact False.elim (h hge)

private theorem nth?_gather_append (st rest : List Nat) :
    ∀ (cur : List Nat) (k idx : Nat),
      nth? cur k = some idx → nth? (gather st cur ++ rest) k = some (nthD st idx 0)
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => congrArg some (congrArg (fun x => nthD st x 0) (Option.some.inj h))
  | _ :: cur, k + 1, idx, h => nth?_gather_append st rest cur k idx h

private theorem set_gather_append (st rest : List Nat) (a : Nat) :
    ∀ (cur : List Nat) (k : Nat), k < cur.length →
      (gather st cur ++ rest).set k (nthD st a 0) = gather st (cur.set k a) ++ rest
  | [], _, h => False.elim (Nat.not_lt_zero _ h)
  | _ :: _, 0, _ => rfl
  | x :: cur, k + 1, h =>
      congrArg (nthD st x 0 :: ·) (set_gather_append st rest a cur k (Nat.lt_of_succ_lt_succ h))

private theorem exchange_gather_append (st rest : List Nat) :
    ∀ (cur : List Nat) (k : Nat) (cur' : List Nat),
      exchange cur k = some cur' →
      exchange (gather st cur ++ rest) k = some (gather st cur' ++ rest)
  | [], _, _, h => nomatch h
  | a :: t, k, cur', h => by
      dsimp only [exchange] at h ⊢
      cases hv : nth? t k with
      | none => rw [hv] at h; cases h
      | some v =>
          rw [hv] at h
          cases h
          show (nth? (gather st t ++ rest) k).map
            (fun w => w :: (gather st t ++ rest).set k (nthD st a 0)) = _
          rw [nth?_gather_append st rest t k v hv,
            set_gather_append st rest a t k (nth?_lt_len hv)]
          rfl

private theorem length_set_eq {α : Type} : ∀ (xs : List α) (k : Nat) (v : α),
    (xs.set k v).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, v => congrArg Nat.succ (length_set_eq xs k v)

private theorem length_exchange_eq : ∀ {xs ys : List Nat} {k : Nat},
    exchange xs k = some ys → ys.length = xs.length
  | [], _, _, h => nomatch h
  | a :: t, ys, k, h => by
      dsimp only [exchange] at h
      cases hv : nth? t k with
      | none => rw [hv] at h; cases h
      | some v =>
          rw [hv] at h
          cases h
          exact congrArg Nat.succ (length_set_eq t k a)

private theorem stepSym_len {o : Opcode} {cur cur' : List Nat}
    (h : stepSym o cur = some cur') :
    cur'.length = nextDepth o cur.length := by
  cases o with
  | pop =>
      cases cur with
      | nil => cases h
      | cons _ t => cases h; rfl
  | dup k =>
      dsimp only [stepSym] at h
      cases hnth : nth? cur k.val with
      | none => rw [hnth] at h; cases h
      | some _ => rw [hnth] at h; cases h; rfl
  | swap k => exact length_exchange_eq h
  | stop | add | mul | sub | div | mod | lt | gt | eq | iszero | callvalue | calldataload
  | calldatasize | mstore | sload | sstore | jump | jumpi | jumpdest | push0 | push _ _
  | ret | revert => cases h

private theorem peakSym_ge : ∀ (ops : List Opcode) (d : Nat), d ≤ peakSym ops d
  | [], _ => Nat.le_refl _
  | _ :: _, _ => maxNat_ge_left _ _

/-- One symbolic stack step (`POP`, `DUP`, or `SWAP`) yields a concrete `StackRun` step on
`gather st cur ++ rest`. -/
private def stepSymRun (o : Opcode) (cur cur' : List Nat)
    (hstep : stepSym o cur = some cur') (hcur' : cur'.length + rest.length ≤ 1024) :
    StackRun cd mem [o] (gather st cur ++ rest) (gather st cur' ++ rest) :=
  match o, hstep with
  | .pop, h =>
      match cur, h with
      | [], h => False.elim (by cases h)
      | a :: t, h =>
          have hEq : t = cur' := Option.some.inj h
          have hb : (gather st t ++ rest).length ≤ 1024 :=
            Nat.le_trans
              (Nat.le_of_eq ((length_append_add (gather st t) rest).trans
                (congrArg (· + rest.length) (length_gather_eq st t))))
              (hEq ▸ hcur')
          Eq.rec (motive := fun x _ =>
            StackRun cd mem [.pop] (nthD st a 0 :: (gather st t ++ rest)) (gather st x ++ rest))
            (StackRun.pop (a := nthD st a 0) hb) hEq
  | .dup k, h =>
      match hnth : nth? cur k.val with
      | none => False.elim (by dsimp only [stepSym] at h; rw [hnth] at h; cases h)
      | some idx =>
          have hEq : idx :: cur = cur' := by
            dsimp only [stepSym] at h; rw [hnth] at h; exact Option.some.inj h
          have hcurLen : cur.length + 1 + rest.length ≤ 1024 :=
            Nat.le_trans (Nat.le_of_eq (congrArg (· + rest.length) (congrArg List.length hEq))) hcur'
          have hb : (gather st cur ++ rest).length + 1 ≤ 1024 :=
            Nat.le_trans
              (Nat.le_of_eq (congrArg (· + 1)
                ((length_append_add (gather st cur) rest).trans
                  (congrArg (· + rest.length) (length_gather_eq st cur)))))
              (Nat.le_trans (Nat.le_of_eq (Nat.succ_add cur.length rest.length).symm) hcurLen)
          Eq.rec (motive := fun x _ =>
            StackRun cd mem [.dup k] (gather st cur ++ rest) (gather st x ++ rest))
            (StackRun.dup k (nth?_gather_append st rest cur k.val idx hnth) hb) hEq
  | .swap k, h =>
      have hx := exchange_gather_append st rest cur k.val cur' h
      have hb : (gather st cur' ++ rest).length ≤ 1024 :=
        Nat.le_trans
          (Nat.le_of_eq ((length_append_add (gather st cur') rest).trans
            (congrArg (· + rest.length) (length_gather_eq st cur'))))
          hcur'
      StackRun.swap k hx hb
  | .stop, h => False.elim (by cases h)
  | .add, h => False.elim (by cases h)
  | .mul, h => False.elim (by cases h)
  | .sub, h => False.elim (by cases h)
  | .div, h => False.elim (by cases h)
  | .mod, h => False.elim (by cases h)
  | .lt, h => False.elim (by cases h)
  | .gt, h => False.elim (by cases h)
  | .eq, h => False.elim (by cases h)
  | .iszero, h => False.elim (by cases h)
  | .callvalue, h => False.elim (by cases h)
  | .calldataload, h => False.elim (by cases h)
  | .calldatasize, h => False.elim (by cases h)
  | .mstore, h => False.elim (by cases h)
  | .sload, h => False.elim (by cases h)
  | .sstore, h => False.elim (by cases h)
  | .jump, h => False.elim (by cases h)
  | .jumpi, h => False.elim (by cases h)
  | .jumpdest, h => False.elim (by cases h)
  | .push0, h => False.elim (by cases h)
  | .push _ _, h => False.elim (by cases h)
  | .ret, h => False.elim (by cases h)
  | .revert, h => False.elim (by cases h)

/-- Constructive `StackRun` witness for any `DUP`/`SWAP`/`POP` sequence validated by `runSym`
within the peak stack depth bound `peakSym`. -/
def runSymStackRun :
    (ops : List Opcode) → (cur dst : List Nat) →
    runSym ops cur = some dst →
    peakSym ops cur.length + rest.length ≤ 1024 →
    StackRun cd mem ops (gather st cur ++ rest) (gather st dst ++ rest)
  | [], cur, dst, h, _ =>
      Eq.rec (motive := fun x _ => StackRun cd mem [] (gather st cur ++ rest) (gather st x ++ rest))
        (StackRun.nil (gather st cur ++ rest)) (Option.some.inj h)
  | o :: ops, cur, dst, h, hpeak =>
      match hstep : stepSym o cur with
      | none => False.elim (by unfold runSym at h; rw [hstep] at h; cases h)
      | some cur' =>
          have hrest : runSym ops cur' = some dst := by
            unfold runSym at h; rw [hstep] at h; exact h
          have hlen' : cur'.length = nextDepth o cur.length := stepSym_len hstep
          have hpeak' : peakSym ops cur'.length + rest.length ≤ 1024 :=
            hlen' ▸ Nat.le_trans
              (Nat.add_le_add_right (maxNat_ge_right cur.length _) rest.length)
              hpeak
          have hcur' : cur'.length + rest.length ≤ 1024 :=
            Nat.le_trans (Nat.add_le_add_right (peakSym_ge ops cur'.length) rest.length) hpeak'
          (stepSymRun o cur cur' hstep hcur').append (runSymStackRun ops cur' dst hrest hpeak')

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

/-- Validation step of `shuffle` for a synthesized opcode option `mo`. -/
private def shuffleSynthRun (st rest srcs : List Nat)
    (hb : st.length + srcs.length + rest.length ≤ 1024) :
    (mo : Option (List Opcode)) →
    StackRun.OfCode cd mem
      (match mo with
        | none => none
        | some ops =>
          if runSym ops (List.range st.length) = some srcs then
            if peakSym ops st.length ≤ st.length + srcs.length then some ops
            else none
          else none)
      (st ++ rest) (gather st srcs ++ rest)
  | none => ()
  | some ops =>
      iteElim (fun code => StackRun.OfCode cd mem code (st ++ rest) (gather st srcs ++ rest)) _
        (fun hrun =>
          iteElim (fun code => StackRun.OfCode cd mem code (st ++ rest) (gather st srcs ++ rest)) _
            (fun hpk =>
              have hpeak : peakSym ops (List.range st.length).length + rest.length ≤ 1024 :=
                (length_range_eq st.length).symm ▸
                  Nat.le_trans (Nat.add_le_add_right hpk rest.length) hb
              Identity.transport
                (fun top : List Nat => StackRun cd mem ops (top ++ rest) (gather st srcs ++ rest))
                (gatherRange st)
                (runSymStackRun ops (List.range st.length) srcs hrun hpeak))
            (fun _ => ()))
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
      iteElim (fun code => StackRun.OfCode cd mem code (st ++ rest) (gather st srcs ++ rest)) _
        (fun _ =>
          match srcs, hb with
          | [], hb => popsRun st (Nat.le_trans (Nat.le_of_eq (length_append_add st rest)) hb)
          | y :: ys, hb => shuffleSynthRun st rest (y :: ys) hb (synthShuffle st.length (y :: ys)))
        (fun _ => ()))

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
