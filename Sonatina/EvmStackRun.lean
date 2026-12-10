import Sonatina.EvmStructural
import Sonatina.EvmLower

/-!
# Runs of opcodes on the stack

`StackRun cd mem c st st'` is a run of the opcodes `c` from the stack `st` to the stack `st'`
by the steps of the structural semantics (`EvmState.pureStep`): there is no program counter,
no opcode of the run reads or writes the storage or leaves to an address, and each step keeps
the memory `mem`.

`DUP`, `SWAP`, and `POP` have a run of one opcode (`StackRun.dup`, `StackRun.swap`,
`StackRun.pop`). `shuffle_stackRun` is the run of the code `shuffle n srcs`: the top `n` words
`st` of the stack become the words `gather st srcs`, and the words below them stay as they are.

Reference: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Section 9 (the execution model) and Appendix H.2.
-/

set_option autoImplicit false

namespace Sonatina

/-- The step of an opcode on the stack and the memory, from its step on the machine with no
program: a next configuration in the bound of the stack gives the stack and the memory of the
configuration. -/
theorem EvmState.pureStep_next {cd : CallData} {o : Opcode} {st mem : List Nat} {m' : Machine}
    (he : (⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] o = some (.next m'))
    (hb : m'.stack.length ≤ 1024) :
    EvmState.pureStep cd o (st, mem) = .inr (.inr (none, (m'.stack, m'.memory))) := by
  have hstep : ((⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] o).bind Machine.bounded =
      some (.next m') := by
    rw [he]
    show Machine.bounded (.next m') = _
    rw [Machine.bounded, if_pos hb]
  simp only [EvmState.pureStep, hstep]

/-- The opcodes `c` take the stack `st` to the stack `st'` with the memory `mem`: each opcode
has no use of the storage and no address, and its step keeps the memory. -/
inductive StackRun (cd : CallData) (mem : List Nat) :
    List Opcode → List Nat → List Nat → Prop
  /-- The run of no opcode keeps the stack. -/
  | nil (st : List Nat) : StackRun cd mem [] st st
  /-- The step of an opcode from `st` to `st'`, and a run of the next opcodes from `st'`. -/
  | cons {o : Opcode} {c : List Opcode} {st st' st'' : List Nat} : o.kind = .other →
      EvmState.pureStep cd o (st, mem) = .inr (.inr (none, (st', mem))) →
      StackRun cd mem c st' st'' → StackRun cd mem (o :: c) st st''

namespace StackRun

variable {cd : CallData} {mem st : List Nat}

/-- Two runs in sequence. -/
theorem append {c c' : List Opcode} {st' st'' : List Nat} (h : StackRun cd mem c st st')
    (h' : StackRun cd mem c' st' st'') : StackRun cd mem (c ++ c') st st'' := by
  induction h with
  | nil _ => exact h'
  | cons hk hs _ ih => exact .cons hk hs (ih h')

/-- The run of one opcode, from its step. -/
theorem one {o : Opcode} {st' : List Nat} (hk : o.kind = .other)
    (hs : EvmState.pureStep cd o (st, mem) = .inr (.inr (none, (st', mem)))) :
    StackRun cd mem [o] st st' :=
  .cons hk hs (.nil st')

/-- `DUP` of the word `n` of the stack. -/
theorem dup (n : Fin 16) {v : Nat} (hv : nth? st n.val = some v) (hb : st.length + 1 ≤ 1024) :
    StackRun cd mem [.dup n] st (v :: st) := by
  have he : (⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] (.dup n) =
      some (.next ⟨0 + 1, v :: st, mem, fun _ => 0⟩) := by
    show (nth? st n.val).map _ = _
    rw [hv]
    rfl
  exact one rfl (EvmState.pureStep_next he hb)

/-- `SWAP` of the first word with the word `n + 1` of the stack. -/
theorem swap (n : Fin 16) {st' : List Nat} (hx : exchange st n.val = some st')
    (hb : st'.length ≤ 1024) : StackRun cd mem [.swap n] st st' := by
  have he : (⟨0, st, mem, fun _ => 0⟩ : Machine).exec cd [] (.swap n) =
      some (.next ⟨0 + 1, st', mem, fun _ => 0⟩) := by
    show (exchange st n.val).map _ = _
    rw [hx]
    rfl
  exact one rfl (EvmState.pureStep_next he hb)

/-- `POP`. -/
theorem pop {a : Nat} (hb : st.length ≤ 1024) : StackRun cd mem [.pop] (a :: st) st :=
  one rfl (EvmState.pureStep_next (m' := ⟨0 + 1, st, mem, fun _ => 0⟩) rfl hb)

end StackRun

/-! ### The stack shuffle -/

section Shuffle

variable {cd : CallData} {mem st rest : List Nat}

/-- The copies of the words at the indices `ys` go on top of the stack. -/
theorem copyCode_stackRun : ∀ {ys : List Nat} {c : List Opcode}, copyCode ys = some c →
    (∀ y ∈ ys, y < st.length) → st.length + ys.length + rest.length ≤ 1024 →
    StackRun cd mem c (st ++ rest) (gather st ys ++ (st ++ rest))
  | [], c, h, _, _ => by
      cases h
      exact .nil _
  | y :: ys, c, h, hys, hb => by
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
          have ih := copyCode_stackRun hc₀
            (fun y' hy' => hys y' (List.mem_cons_of_mem _ hy')) hb'
          have hy : y < st.length := hys y (List.mem_cons_self ..)
          have hv : nth? (gather st ys ++ (st ++ rest)) (y + ys.length) =
              some (nthD st y 0) := by
            rw [Nat.add_comm, ← length_gather st ys, nth?_append_add]
            exact nth?_append_of_some rest (nth?_nthD st y 0 hy)
          have hstep := StackRun.dup (cd := cd) (mem := mem) ⟨y + ys.length, hi⟩ hv (by
            rw [List.length_append, length_gather, List.length_append]
            rw [List.length_cons] at hb
            omega)
          exact ih.append hstep

/-- Each `SWAP` and `POP` removes one word below the top words. -/
theorem removeCode_stackRun {k : Nat} (hk : k < 16) : ∀ (old top : List Nat),
    top.length = k + 1 → top.length + old.length + rest.length ≤ 1024 →
    StackRun cd mem (removeCode (.swap ⟨k, hk⟩) old.length) (top ++ (old ++ rest))
      (rotateBy old.length top ++ rest)
  | [], _, _, _ => .nil _
  | s :: old, top, htop, hb => by
      cases top with
      | nil => cases htop
      | cons x t =>
        have ht : t.length = k := Nat.succ.inj htop
        rw [List.length_cons, List.length_cons] at hb
        have hswap := StackRun.swap (cd := cd) (mem := mem)
          (st := x :: (t ++ (s :: (old ++ rest)))) ⟨k, hk⟩ (exchange_append_of_length ht)
          (by simp only [List.length_cons, List.length_append]; omega)
        have hpop := StackRun.pop (cd := cd) (mem := mem) (st := t ++ x :: (old ++ rest))
          (a := s) (by simp only [List.length_cons, List.length_append]; omega)
        have ih := removeCode_stackRun hk old
          (t ++ [x]) (by rw [List.length_append, List.length_singleton, ht])
          (by rw [List.length_append, List.length_singleton]; omega)
        rw [List.append_assoc] at ih
        exact hswap.append (hpop.append ih)

/-- A `POP` for each word removes the words. -/
theorem pops_stackRun : ∀ (old : List Nat), old.length + rest.length ≤ 1024 →
    StackRun cd mem (List.replicate old.length Opcode.pop) (old ++ rest) rest
  | [], _ => .nil _
  | s :: old, hb => by
      rw [List.length_cons] at hb
      have hpop := StackRun.pop (cd := cd) (mem := mem) (st := old ++ rest) (a := s)
        (by rw [List.length_append]; omega)
      exact hpop.append (pops_stackRun old (by omega))

end Shuffle

/-- The run of the shuffle: the top `n` words `st` become the words `gather st srcs`, and the
words below them and the memory stay as they are. -/
theorem shuffle_stackRun {cd : CallData} {mem st rest : List Nat} {n : Nat} {srcs : List Nat}
    {frag : List Opcode} (h : shuffle n srcs = some frag) (hst : st.length = n)
    (hb : n + srcs.length + rest.length ≤ 1024) :
    StackRun cd mem frag (st ++ rest) (gather st srcs ++ rest) := by
  subst hst
  unfold shuffle at h
  split at h
  · rename_i hid
    cases h
    rw [hid, gather_range]
    exact .nil _
  · split at h
    · rename_i hall
      have hlt : ∀ y ∈ srcs, y < st.length := by
        intro y hy
        have := List.all_eq_true.mp hall y hy
        exact of_decide_eq_true this
      cases srcs with
      | nil =>
        cases h
        exact pops_stackRun st (by rw [List.length_nil] at hb; omega)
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
            have hcopy := copyCode_stackRun (cd := cd) (mem := mem) (rest := rest) hcp
              (fun y' hy' => hlt y' (mem_unrotateBy.mp hy'))
              (by rw [length_unrotateBy]; exact hb)
            have hrem := removeCode_stackRun (cd := cd) (mem := mem) (rest := rest) hk st
              (gather st (unrotateBy st.length (y :: ys)))
              (by rw [length_gather, length_unrotateBy]; rfl)
              (by rw [length_gather, length_unrotateBy]; omega)
            have hrot : rotateBy st.length (gather st (unrotateBy st.length (y :: ys))) =
                gather st (y :: ys) := by
              unfold gather
              rw [rotateBy_map, rotateBy_unrotateBy]
            rw [hrot] at hrem
            exact hcopy.append hrem
    · cases h

end Sonatina
