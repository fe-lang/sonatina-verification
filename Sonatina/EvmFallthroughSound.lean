import Sonatina.EvmFallthrough
import Sonatina.EvmProgram

/-!
# Fallthrough in a listing of EVM code preserves the runs of the machine

For two listings with `Elides l l'`, a run of the machine on `assemble l` that ends is a run on
`assemble l'` with the same end and a bound of the gas that is not larger (`Elides.ends`).
`fallthrough_ends` is the theorem for the listing `fallthrough l` between two listings.

The conditions of `Elides.ends`: `l` binds no label two times and has fewer than `2 ^ 16`
bytes, `l'` binds each label of its references, and `l'` has a type from the shape of the words
of the first stack. The listing `l` has no condition on its types and on its references.

The proof is a forward simulation (Leroy, "Formal verification of a realistic compiler",
Communications of the ACM 52(7), 2009). The address of a label in `assemble l` is not its
address in `assemble l'`, so the two stacks are related at a stack shape (`Elides.StackRel`):
the words at an entry `word` are equal, and the words at an entry `ret k` are the two addresses
of one label of `k` words that `l'` binds. `Elides.Sim` relates a configuration of the first run
to a configuration of the second, with the same memory and storage:

- before a point of each listing, with the rest of `l` in the relation `Elides` to the rest of
  `l'`, a shape from which the rest of `l'` has a type, and stacks related at this shape;
- after the push of the address of a jump, or of a jump on a flag, that the two listings have;
- after the push of the address of a jump that `l'` does not have, where the second run is
  before the point after the jump.

One step of the first run is one step of the second with the same bound of the gas, or no step
of the second (`Elides.Elision.step`): the second run has no step for the `PUSH2` and the
`JUMP` of a jump that `l'` does not have, and for the `JUMPDEST` of a binder that `l'` does not
have. A jump of `l'` goes to the binder of its label in each program
(`Elides.Elision.lands`), and the listing from this binder has a type from the shape of the
label. An opcode with a type takes equal words, or moves the entries of the stack, so its
steps in the two runs have related results (`Elides.exec_rel`).

The simulation is for two programs `assembleAt addr l` and `assembleAt addr' l'` with each
label at its address (`Elides.Addressed`); `Elides.Elision` has its conditions, and
`Elides.ends` is the case of the addresses of `labelOffset`.

Reference for the machine: Wood, "Ethereum: A Secure Decentralised Generalised Transaction
Ledger" (the Ethereum Yellow Paper), Section 9.
-/

set_option autoImplicit false

namespace Sonatina

/-! ### Lists -/

/-- A list has no element at the index of its length. -/
private theorem nth?_length_eq_none {α : Type} : ∀ xs : List α, nth? xs xs.length = none
  | [] => rfl
  | _ :: xs => nth?_length_eq_none xs

/-- A list with an element after its first part is the first part with the element, and the
rest. -/
private theorem append_cons_eq {α : Type} (a : List α) (q : α) (b : List α) :
    a ++ q :: b = (a ++ [q]) ++ b :=
  (List.append_assoc a [q] b).symm

/-- The parts of an exchange of the first element with the element `n + 1`. -/
private theorem swapTop_eq_some {α : Type} {xs ys : List α} {n : Nat}
    (h : swapTop xs n = some ys) :
    ∃ a t v, xs = a :: t ∧ nth? t n = some v ∧ ys = v :: t.set n a := by
  cases xs with
  | nil => cases h
  | cons a t =>
      cases hv : nth? t n with
      | none =>
          rw [swapTop, hv] at h
          cases h
      | some v =>
          rw [swapTop, hv] at h
          cases h
          exact ⟨a, t, v, rfl, hv, rfl⟩

/-! ### The types of the opcodes -/

namespace Entry

/-- A shape with a shape below a word has a word as its first entry. -/
private theorem popWord_eq_some {ψ ψ₁ : List Entry} (h : popWord ψ = some ψ₁) :
    ψ = .word :: ψ₁ := by
  cases ψ with
  | nil => cases h
  | cons e ψ' =>
      cases e with
      | word => cases h; rfl
      | ret n => cases h

/-- The shape before the next instruction is the shape. -/
private theorem next_eq_some {ψ : List Entry} {x : Option (List Entry)} (h : next ψ = some x) :
    x = some ψ := by
  unfold next at h
  split at h
  · cases h; rfl
  · cases h

/-- The shapes of an opcode from one word to one word. -/
private theorem unary_eq_some {ψ : List Entry} {x : Option (List Entry)}
    (h : unary ψ = some x) : ∃ ψ₁, ψ = .word :: ψ₁ ∧ x = some (.word :: ψ₁) := by
  unfold unary at h
  split at h
  · cases h
  · rename_i ψ₁ hp
    cases h
    exact ⟨ψ₁, popWord_eq_some hp, rfl⟩

/-- The shapes of an opcode from two words to one word. -/
private theorem binary_eq_some {ψ : List Entry} {x : Option (List Entry)}
    (h : binary ψ = some x) : ∃ ψ₂, ψ = .word :: .word :: ψ₂ ∧ x = some (.word :: ψ₂) := by
  unfold binary at h
  split at h
  · cases h
  · rename_i ψ₁ hp₁
    split at h
    · cases h
    · rename_i ψ₂ hp₂
      cases h
      exact ⟨ψ₂, (popWord_eq_some hp₁).trans (congrArg (Entry.word :: ·) (popWord_eq_some hp₂)),
        rfl⟩

/-- The shapes of an opcode that takes two words. -/
private theorem takeTwo_eq_some {ψ : List Entry} {x : Option (List Entry)}
    (h : takeTwo ψ = some x) : ∃ ψ₂, ψ = .word :: .word :: ψ₂ ∧ x = some ψ₂ := by
  unfold takeTwo at h
  split at h
  · cases h
  · rename_i ψ₁ hp₁
    split at h
    · cases h
    · rename_i ψ₂ hp₂
      cases h
      exact ⟨ψ₂, (popWord_eq_some hp₁).trans (congrArg (Entry.word :: ·) (popWord_eq_some hp₂)),
        rfl⟩

/-- The shapes of an opcode that takes two words and ends the run. -/
private theorem endTwo_eq_some {ψ : List Entry} {x : Option (List Entry)}
    (h : endTwo ψ = some x) : ∃ ψ₂, ψ = .word :: .word :: ψ₂ ∧ x = none := by
  unfold endTwo at h
  split at h
  · cases h
  · rename_i ψ₁ hp₁
    split at h
    · cases h
    · rename_i ψ₂ hp₂
      cases h
      exact ⟨ψ₂, (popWord_eq_some hp₁).trans (congrArg (Entry.word :: ·) (popWord_eq_some hp₂)),
        rfl⟩

/-- The shapes of `POP`. -/
private theorem takeAny_eq_some {ψ : List Entry} {x : Option (List Entry)}
    (h : takeAny ψ = some x) : ∃ e ψ₁, ψ = e :: ψ₁ ∧ x = some ψ₁ := by
  cases ψ with
  | nil => cases h
  | cons e ψ₁ => cases h; exact ⟨e, ψ₁, rfl, rfl⟩

/-- The shapes of `JUMP`. -/
private theorem jumpOn_eq_some {ψ : List Entry} {x : Option (List Entry)}
    (h : jumpOn ψ = some x) : ∃ k, ψ = .ret k :: words k ∧ x = none := by
  cases ψ with
  | nil => cases h
  | cons e ψ₁ =>
      cases e with
      | word => cases h
      | ret k =>
          have h' : (if ψ₁ = words k then some none else none) = some x := h
          by_cases hk : ψ₁ = words k
          · rw [if_pos hk] at h'
            cases h'
            exact ⟨k, congrArg (Entry.ret k :: ·) hk, rfl⟩
          · rw [if_neg hk] at h'
            cases h'

/-- The shapes of `DUP(n + 1)`. -/
private theorem dupAt_eq_some {n : Nat} {ψ : List Entry} {x : Option (List Entry)}
    (h : dupAt n ψ = some x) : ∃ e, nth? ψ n = some e ∧ x = some (e :: ψ) := by
  unfold dupAt at h
  split at h
  · cases h
  · rename_i e he
    exact ⟨e, he, next_eq_some h⟩

/-- The shapes of `SWAP(n + 1)`. -/
private theorem swapAt_eq_some {n : Nat} {ψ : List Entry} {x : Option (List Entry)}
    (h : swapAt n ψ = some x) : ∃ ψ₁, swapTop ψ n = some ψ₁ ∧ x = some ψ₁ := by
  unfold swapAt at h
  split at h
  · cases h
  · rename_i ψ₁ hs
    cases h
    exact ⟨ψ₁, hs, rfl⟩

end Entry

/-- The shapes of a jump to a label. -/
private theorem evmJumpPost_goto {target ψ : List Entry} {x : Option (List Entry)}
    (h : evmJumpPost .goto target ψ = some x) : ψ = target ∧ x = none := by
  have h' : (if ψ = target then some none else none) = some x := h
  by_cases hψ : ψ = target
  · rw [if_pos hψ] at h'
    cases h'
    exact ⟨hψ, rfl⟩
  · rw [if_neg hψ] at h'
    cases h'

/-- The shapes of a jump to a label on a flag. -/
private theorem evmJumpPost_iftrue {target ψ : List Entry} {x : Option (List Entry)}
    (h : evmJumpPost .iftrue target ψ = some x) : ψ = .word :: target ∧ x = some target := by
  rw [evmJumpPost] at h
  cases hp : Entry.popWord ψ with
  | none =>
      rw [hp] at h
      cases h
  | some ψ₁ =>
      rw [hp] at h
      have h' : (if ψ₁ = target then some (some ψ₁) else none) = some x := h
      by_cases hψ : ψ₁ = target
      · rw [if_pos hψ] at h'
        cases h'
        exact ⟨(Entry.popWord_eq_some hp).trans (congrArg (Entry.word :: ·) hψ),
          congrArg some hψ⟩
      · rw [if_neg hψ] at h'
        cases h'

/-- The shapes of the push of the address of a label. -/
private theorem evmJumpPost_pushLabel {target ψ : List Entry} {x : Option (List Entry)}
    (h : evmJumpPost .pushLabel target ψ = some x) :
    target = Entry.words target.length ∧ x = some (.ret target.length :: ψ) := by
  have h' : (if target = Entry.words target.length then
      Entry.next (.ret target.length :: ψ) else none) = some x := h
  by_cases ht : target = Entry.words target.length
  · rw [if_pos ht] at h'
    exact ⟨ht, Entry.next_eq_some h'⟩
  · rw [if_neg ht] at h'
    cases h'

/-! ### The types of a listing -/

section Shapes

variable {T : Target} {L : Type} [DecidableEq T.Entry] {stackOf : L → List T.Entry}

/-- A listing with a type from a shape: its first point has a type, and the rest has a type
from the shape after the point. -/
private theorem listingPost_cons {p : Point T L} {b : List (Point T L)}
    {y : Option (List T.Entry)} (h : listingPost stackOf (p :: b) y ≠ none) :
    ∃ x, p.post stackOf y = some x ∧ listingPost stackOf b x ≠ none := by
  unfold listingPost at h
  cases hp : p.post stackOf y with
  | none =>
      rw [hp] at h
      exact absurd rfl h
  | some x =>
      rw [hp] at h
      exact ⟨x, rfl, h⟩

/-- A part of a listing with a type has a type from some shape. -/
private theorem listingPost_suffix : ∀ (a : List (Point T L)) {b : List (Point T L)}
    {x : Option (List T.Entry)}, listingPost stackOf (a ++ b) x ≠ none →
      ∃ y, listingPost stackOf b y ≠ none
  | [], _, x, h => ⟨x, h⟩
  | p :: a, b, _, h => by
      obtain ⟨_, _, h'⟩ := listingPost_cons (p := p) (b := a ++ b) h
      exact listingPost_suffix a h'

/-- The binder of a label has no type from a shape that is not the shape of the label. -/
private theorem Point.post_label_ne {ℓ : L} {ψ : List T.Entry} (hne : ψ ≠ stackOf ℓ) :
    (Point.label ℓ : Point T L).post stackOf (some ψ) = none := by
  dsimp only [Point.post]
  split
  · rename_i h _
    exact absurd h hne
  · rfl

/-- A listing from the binder of a label with a type from a shape: the shape is the shape of
the label, and the points after the binder have a type from it. -/
private theorem listingPost_label_cons {ℓ : L} {b : List (Point T L)} {ψ : List T.Entry}
    (h : listingPost stackOf (.label ℓ :: b) (some ψ) ≠ none) :
    ψ = stackOf ℓ ∧ listingPost stackOf b (some ψ) ≠ none := by
  obtain ⟨x, hx, hb⟩ := listingPost_cons h
  by_cases hψ : ψ = stackOf ℓ
  · subst hψ
    rw [Point.post_label] at hx
    cases hx
    exact ⟨rfl, hb⟩
  · rw [Point.post_label_ne hψ] at hx
    cases hx

/-- The points after the binder of a label have a type from the shape of the label when the
listing from the binder has a type. -/
private theorem listingPost_after_label {ℓ : L} {b : List (Point T L)}
    {y : Option (List T.Entry)} (h : listingPost stackOf (.label ℓ :: b) y ≠ none) :
    listingPost stackOf b (some (stackOf ℓ)) ≠ none := by
  cases y with
  | none =>
      obtain ⟨x, hx, hb⟩ := listingPost_cons h
      cases hx
      exact hb
  | some ψ =>
      obtain ⟨hψ, hb⟩ := listingPost_label_cons h
      rw [← hψ]
      exact hb

/-- In a listing with a type, the listing from the binder of a label has a type from the shape
of the label. -/
private theorem listingPost_at_binder {l a : List (Point T L)} {ℓ : L} {b : List (Point T L)}
    {x : Option (List T.Entry)} (h : listingPost stackOf l x ≠ none)
    (hl : l = a ++ .label ℓ :: b) :
    listingPost stackOf (.label ℓ :: b) (some (stackOf ℓ)) ≠ none := by
  subst hl
  obtain ⟨y, hy⟩ := listingPost_suffix a h
  have hb := listingPost_after_label hy
  unfold listingPost
  rw [Point.post_label]
  exact hb

/-- A listing with a type between two shapes has a type from the first shape. -/
private theorem listingPost_of_wellShaped {ψ₁ ψ₂ : List T.Entry} {l : List (Point T L)}
    (h : wellShaped stackOf ψ₁ ψ₂ l = true) : listingPost stackOf l (some ψ₁) ≠ none := by
  intro hn
  unfold wellShaped at h
  rw [hn] at h
  cases h

end Shapes

/-! ### Listings and their machine code -/

section Listings

variable {T : Target} {L : Type}

/-- A listing has a reference to the label of each of its jumps. -/
private theorem mem_references_jump : ∀ (a : List (Point T L)) (j : T.Jump) (ℓ : L)
    (b : List (Point T L)), ℓ ∈ references (a ++ .jump j ℓ :: b)
  | [], _, _, _ => List.mem_cons_self ..
  | .plain _ :: a, j, ℓ, b => mem_references_jump a j ℓ b
  | .label _ :: a, j, ℓ, b => mem_references_jump a j ℓ b
  | .jump _ _ :: a, j, ℓ, b => List.mem_cons_of_mem _ (mem_references_jump a j ℓ b)
  | .ret _ _ :: a, j, ℓ, b => List.mem_append_right _ (mem_references_jump a j ℓ b)

/-- The machine code of a point of a listing is in the machine code of the listing, after the
machine code of the points before it. -/
private theorem codeAt_point (addr : L → Nat) {l a : List (Point evmTarget L)}
    {q : Point evmTarget L} {b : List (Point evmTarget L)} (hl : l = a ++ q :: b) :
    CodeAt (assembleAt addr l) (assembleAt addr a).length (q.out addr) := by
  subst hl
  exact ⟨assembleAt addr a, assembleAt addr b,
    (assembleAt_append addr a (q :: b)).trans (List.append_assoc _ _ _).symm, rfl⟩

/-- The number of the opcodes of a listing with one more point at its end. -/
private theorem length_assembleAt_snoc (addr : L → Nat) (a : List (Point evmTarget L))
    (q : Point evmTarget L) :
    (assembleAt addr (a ++ [q])).length = (assembleAt addr a).length + (q.out addr).length := by
  rw [assembleAt_append, List.length_append]
  show _ + (q.out addr ++ []).length = _
  rw [List.append_nil]

end Listings

/-! ### The steps of the machine -/

namespace Machine

variable {cd : CallData} {code : List Opcode} {p : Nat} {st mem : List Nat} {aw : Nat}
  {σ : Nat → Nat}

/-- The step at an opcode of the program is the step of the opcode in the bound of the
stack. -/
private theorem step_eq_of_nth {o : Opcode} (ho : nth? code p = some o) :
    Machine.step cd code ⟨p, st, mem, aw, σ⟩ =
      (Machine.exec cd code ⟨p, st, mem, aw, σ⟩ o).bind bounded := by
  unfold step
  rw [show nth? code (Machine.pc ⟨p, st, mem, aw, σ⟩) = some o from ho]
  rfl

/-- The bound of the gas at an opcode of the program is the bound of the opcode. -/
private theorem gasBound_of_nth {o : Opcode} (ho : nth? code p = some o) :
    Machine.gasBound code ⟨p, st, mem, aw, σ⟩ = o.gasBound aw st := by
  unfold gasBound
  rw [show nth? code (Machine.pc ⟨p, st, mem, aw, σ⟩) = some o from ho]

/-- A step at an opcode with a next configuration is this configuration, in the bound of the
stack. -/
private theorem step_next {o : Opcode} {m₁ : Machine} {s : Step} (ho : nth? code p = some o)
    (he : Machine.exec cd code ⟨p, st, mem, aw, σ⟩ o = some (.next m₁))
    (hs : Machine.step cd code ⟨p, st, mem, aw, σ⟩ = some s) :
    s = .next m₁ ∧ m₁.stack.length ≤ 1024 := by
  rw [step_eq_of_nth ho, he] at hs
  have hs' : bounded (.next m₁) = some s := hs
  by_cases hl : m₁.stack.length ≤ 1024
  · rw [bounded, if_pos hl] at hs'
    cases hs'
    exact ⟨rfl, hl⟩
  · rw [bounded, if_neg hl] at hs'
    cases hs'

/-- An opcode with a next configuration in the bound of the stack has this step. -/
private theorem step_of_next {o : Opcode} {m₁ : Machine} (ho : nth? code p = some o)
    (he : Machine.exec cd code ⟨p, st, mem, aw, σ⟩ o = some (.next m₁))
    (hl : m₁.stack.length ≤ 1024) :
    Machine.step cd code ⟨p, st, mem, aw, σ⟩ = some (.next m₁) := by
  rw [step_eq_of_nth ho, he]
  show bounded (.next m₁) = _
  rw [bounded, if_pos hl]

/-- `JUMPDEST` goes to the next opcode. -/
private theorem exec_jumpdest :
    Machine.exec cd code ⟨p, st, mem, aw, σ⟩ .jumpdest = some (.next ⟨p + 1, st, mem, aw, σ⟩) :=
  rfl

/-- The push of an address below `2 ^ 16` puts the address on the stack. -/
private theorem exec_pushAddress {a : Nat} (ha : a < 2 ^ 16) :
    Machine.exec cd code ⟨p, st, mem, aw, σ⟩ (pushAddress a) =
      some (.next ⟨p + 1, a :: st, mem, aw, σ⟩) := by
  have hmod : a % 256 ^ (1 + 1) = a := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_eq ha (by decide))
  show some (Step.next ⟨p + 1, a % 256 ^ (1 + 1) :: st, mem, aw, σ⟩) = _
  rw [hmod]

/-- `JUMP` to a valid target goes to the `JUMPDEST` of the target. -/
private theorem exec_jump {a k : Nat} (hk : jumpTarget code a = some k) :
    Machine.exec cd code ⟨p, a :: st, mem, aw, σ⟩ .jump = some (.next ⟨k, st, mem, aw, σ⟩) := by
  show (jumpTarget code a).map _ = _
  rw [hk]
  rfl

/-- `JUMPI` to a valid target on a flag that is not zero goes to the `JUMPDEST` of the
target. -/
private theorem exec_jumpi_taken {a k flag : Nat} (hk : jumpTarget code a = some k)
    (hflag : flag ≠ 0) :
    Machine.exec cd code ⟨p, a :: flag :: st, mem, aw, σ⟩ .jumpi =
      some (.next ⟨k, st, mem, aw, σ⟩) := by
  show (if flag = 0 then _ else (jumpTarget code a).map _) = _
  rw [if_neg hflag, hk]
  rfl

/-- `JUMPI` on the flag zero goes to the next opcode. -/
private theorem exec_jumpi_skipped {a : Nat} :
    Machine.exec cd code ⟨p, a :: 0 :: st, mem, aw, σ⟩ .jumpi =
      some (.next ⟨p + 1, st, mem, aw, σ⟩) :=
  rfl

end Machine

namespace Elides

/-! ### Related stacks -/

/-- The relation of two words at an entry of a stack shape: equal words at the entry `word`,
and two words in the relation `R k` at the entry `ret k`. -/
def EntryRel (R : Nat → Nat → Nat → Prop) : Entry → Nat → Nat → Prop
  | .word, v, v' => v = v'
  | .ret k, v, v' => R k v v'

/-- The relation of two stacks at a stack shape: the stacks have the entries of the shape, and
the two words at each entry are in the relation of the entry. -/
inductive StackRel (R : Nat → Nat → Nat → Prop) : List Entry → List Nat → List Nat → Prop where
  | nil : StackRel R [] [] []
  | cons {e : Entry} {ψ : List Entry} {v v' : Nat} {st st' : List Nat} :
      EntryRel R e v v' → StackRel R ψ st st' → StackRel R (e :: ψ) (v :: st) (v' :: st')

namespace StackRel

variable {R : Nat → Nat → Nat → Prop}

/-- Two related stacks have the same number of words. -/
theorem length_eq {ψ : List Entry} {st st' : List Nat} (h : StackRel R ψ st st') :
    st'.length = st.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg (· + 1) ih

/-- A stack is related to itself at the shape of its words. -/
theorem words : ∀ st : List Nat, StackRel R (Entry.words st.length) st st
  | [] => .nil
  | _ :: st => .cons rfl (words st)

/-- Two stacks related at a shape with a first entry `word` have the same first word. -/
theorem word_cons {ψ : List Entry} {st st' : List Nat} (h : StackRel R (.word :: ψ) st st') :
    ∃ v t t', st = v :: t ∧ st' = v :: t' ∧ StackRel R ψ t t' := by
  cases h with
  | cons he ht =>
      have he' : _ = _ := he
      subst he'
      exact ⟨_, _, _, rfl, rfl, ht⟩

/-- Two stacks related at a shape with two first entries `word` have the same two first
words. -/
theorem word_word_cons {ψ : List Entry} {st st' : List Nat}
    (h : StackRel R (.word :: .word :: ψ) st st') :
    ∃ a b t t', st = a :: b :: t ∧ st' = a :: b :: t' ∧ StackRel R ψ t t' := by
  obtain ⟨a, u, u', rfl, rfl, hu⟩ := h.word_cons
  obtain ⟨b, t, t', rfl, rfl, ht⟩ := hu.word_cons
  exact ⟨a, b, t, t', rfl, rfl, ht⟩

/-- The words of two related stacks at an index are in the relation of the entry at the
index. -/
theorem nth {ψ : List Entry} {st st' : List Nat} {n : Nat} {e : Entry}
    (h : StackRel R ψ st st') (hn : nth? ψ n = some e) :
    ∃ v v', nth? st n = some v ∧ nth? st' n = some v' ∧ EntryRel R e v v' := by
  induction h generalizing n with
  | nil => cases hn
  | cons he _ ih =>
      cases n with
      | zero =>
          cases hn
          exact ⟨_, _, rfl, rfl, he⟩
      | succ n => exact ih hn

/-- The write of two related words at an index of two related stacks. -/
theorem set {ψ : List Entry} {st st' : List Nat} (n : Nat) {e : Entry} {v v' : Nat}
    (h : StackRel R ψ st st') (he : EntryRel R e v v') :
    StackRel R (ψ.set n e) (st.set n v) (st'.set n v') := by
  induction h generalizing n with
  | nil => exact .nil
  | cons he₀ ht ih =>
      cases n with
      | zero => exact .cons he ht
      | succ n => exact .cons he₀ (ih n)

/-- The exchange of the first word with the word `n + 1` in two related stacks. -/
theorem swap {ψ ψ₁ : List Entry} {st st' : List Nat} {n : Nat} (h : StackRel R ψ st st')
    (hs : swapTop ψ n = some ψ₁) :
    ∃ t t', exchange st n = some t ∧ exchange st' n = some t' ∧ StackRel R ψ₁ t t' := by
  obtain ⟨e, ψt, e₁, rfl, he₁, rfl⟩ := swapTop_eq_some hs
  cases h with
  | cons he ht =>
      obtain ⟨v, v', hv, hv', hr⟩ := ht.nth he₁
      refine ⟨_, _, ?_, ?_, .cons hr (ht.set n he)⟩
      · show (nth? _ n).map _ = _
        rw [hv]
        rfl
      · show (nth? _ n).map _ = _
        rw [hv']
        rfl

end StackRel

/-! ### Related steps of an opcode -/

/-- The relation of the results of a step in two runs: two next configurations at the opcodes
`q` and `q'` with stacks related at the shape `x`, the same memory, active-words count, and
storage; or the same end of the run. -/
inductive StepRel (R : Nat → Nat → Nat → Prop) (q q' : Nat) (x : Option (List Entry)) :
    Step → Step → Prop where
  | next {ψ : List Entry} {st st' mem : List Nat} {aw : Nat} {σ : Nat → Nat} :
      x = some ψ → StackRel R ψ st st' →
      StepRel R q q' x (.next ⟨q, st, mem, aw, σ⟩) (.next ⟨q', st', mem, aw, σ⟩)
  | returned (data : List Nat) (σ : Nat → Nat) :
      StepRel R q q' x (.returned data σ) (.returned data σ)
  | reverted : StepRel R q q' x .reverted .reverted

section Opcodes

variable {R : Nat → Nat → Nat → Prop} {cd : CallData} {code code' : List Opcode} {p p' : Nat}
  {ψ : List Entry} {x : Option (List Entry)} {st st' mem : List Nat} {aw : Nat} {σ : Nat → Nat}
  {s : Step}

/-- Two related results are in the bound of the stack together. -/
theorem StepRel.bounded {q q' : Nat} {s₀ s₀' : Step} (h : StepRel R q q' x s₀ s₀')
    (hb : Machine.bounded s₀ = some s) :
    ∃ s', Machine.bounded s₀' = some s' ∧ StepRel R q q' x s s' := by
  cases h with
  | @next ψ₁ st₁ st₁' mem₁ aw₁ σ₁ hx hrel =>
      by_cases hl : st₁.length ≤ 1024
      · have hb' : Machine.bounded (.next ⟨q, st₁, mem₁, aw₁, σ₁⟩) =
            some (.next ⟨q, st₁, mem₁, aw₁, σ₁⟩) := if_pos hl
        rw [hb'] at hb
        cases hb
        exact ⟨_, if_pos (hrel.length_eq ▸ hl), .next hx hrel⟩
      · have hb' : Machine.bounded (.next ⟨q, st₁, mem₁, aw₁, σ₁⟩) = none := if_neg hl
        rw [hb'] at hb
        cases hb
  | returned data σ₁ =>
      cases hb
      exact ⟨_, rfl, .returned data σ₁⟩
  | reverted =>
      cases hb
      exact ⟨_, rfl, .reverted⟩

/-- The push of one word in two runs. -/
theorem push_rel (v : Nat) (hpost : Entry.next (.word :: ψ) = some x)
    (hrel : StackRel R ψ st st') :
    StepRel R (p + 1) (p' + 1) x (.next ⟨p + 1, v :: st, mem, aw, σ⟩)
      (.next ⟨p' + 1, v :: st', mem, aw, σ⟩) :=
  .next (Entry.next_eq_some hpost) (.cons rfl hrel)

/-- An opcode from two words to one word in two runs. -/
theorem binary_rel {f : Nat → Nat → Nat} (hpost : Entry.binary ψ = some x)
    (hrel : StackRel R ψ st st') (he : Machine.binary ⟨p, st, mem, aw, σ⟩ f = some s) :
    ∃ s', Machine.binary ⟨p', st', mem, aw, σ⟩ f = some s' ∧
      StepRel R (p + 1) (p' + 1) x s s' := by
  obtain ⟨ψ₂, rfl, rfl⟩ := Entry.binary_eq_some hpost
  obtain ⟨a, b, t, t', rfl, rfl, ht⟩ := hrel.word_word_cons
  cases he
  exact ⟨.next ⟨p' + 1, f a b :: t', mem, aw, σ⟩, rfl, .next rfl (.cons rfl ht)⟩

/-- An opcode from one word to one word in two runs. -/
theorem unary_rel {f : Nat → Nat} (hpost : Entry.unary ψ = some x)
    (hrel : StackRel R ψ st st') (he : Machine.unary ⟨p, st, mem, aw, σ⟩ f = some s) :
    ∃ s', Machine.unary ⟨p', st', mem, aw, σ⟩ f = some s' ∧
      StepRel R (p + 1) (p' + 1) x s s' := by
  obtain ⟨ψ₁, rfl, rfl⟩ := Entry.unary_eq_some hpost
  obtain ⟨a, t, t', rfl, rfl, ht⟩ := hrel.word_cons
  cases he
  exact ⟨.next ⟨p' + 1, f a :: t', mem, aw, σ⟩, rfl, .next rfl (.cons rfl ht)⟩

/-- Typed opcodes have the same gas bound on related stacks. -/
theorem gasBound_rel {o : Opcode} (hpost : evmPlainPost o ψ = some x)
    (hrel : StackRel R ψ st st') : o.gasBound aw st' = o.gasBound aw st := by
  cases o with
  | mload =>
      obtain ⟨ψ₁, rfl, rfl⟩ := Entry.unary_eq_some hpost
      obtain ⟨a, t, t', rfl, rfl, _⟩ := hrel.word_cons
      rfl
  | mstore =>
      obtain ⟨ψ₂, rfl, rfl⟩ := Entry.takeTwo_eq_some hpost
      obtain ⟨a, b, t, t', rfl, rfl, _⟩ := hrel.word_word_cons
      rfl
  | ret =>
      obtain ⟨ψ₂, rfl, rfl⟩ := Entry.endTwo_eq_some hpost
      obtain ⟨a, b, t, t', rfl, rfl, _⟩ := hrel.word_word_cons
      rfl
  | stop | add | mul | sub | div | mod | lt | gt | eq | iszero | callvalue | calldataload
  | calldatasize | pop | sload | sstore | jump | jumpi | jumpdest | push0 | push _ _ | dup _
  | swap _ | revert => rfl

/-- An opcode with a type, other than `JUMP`, has related results in two runs with related
stacks, the same memory, active-words count, and storage. -/
theorem exec_rel {o : Opcode} (hj : o ≠ .jump) (hpost : evmPlainPost o ψ = some x)
    (hrel : StackRel R ψ st st') (he : Machine.exec cd code ⟨p, st, mem, aw, σ⟩ o = some s) :
    ∃ s', Machine.exec cd code' ⟨p', st', mem, aw, σ⟩ o = some s' ∧
      StepRel R (p + 1) (p' + 1) x s s' := by
  cases o with
  | stop =>
      cases he
      exact ⟨.returned [] σ, rfl, .returned [] σ⟩
  | add | mul | sub | div | mod | lt | gt | eq => exact binary_rel hpost hrel he
  | iszero | calldataload | sload => exact unary_rel hpost hrel he
  | callvalue | calldatasize | push0 =>
      cases he
      exact ⟨_, rfl, push_rel _ hpost hrel⟩
  | push w v =>
      cases he
      exact ⟨_, rfl, push_rel _ hpost hrel⟩
  | pop =>
      obtain ⟨e, ψ₁, rfl, rfl⟩ := Entry.takeAny_eq_some hpost
      cases hrel with
      | @cons _ _ _ _ t t' _ ht =>
          cases he
          exact ⟨.next ⟨p' + 1, t', mem, aw, σ⟩, rfl, .next rfl ht⟩
  | mload =>
      obtain ⟨ψ₁, rfl, rfl⟩ := Entry.unary_eq_some hpost
      obtain ⟨a, t, t', rfl, rfl, ht⟩ := hrel.word_cons
      have he' : (if a % 32 = 0 then
          some (Step.next ⟨p + 1, memRead mem (a / 32) :: t, mem, maxNat aw (a / 32 + 1), σ⟩)
        else none) = some s := he
      by_cases ha : a % 32 = 0
      · rw [if_pos ha] at he'
        cases he'
        refine ⟨.next ⟨p' + 1, memRead mem (a / 32) :: t', mem, maxNat aw (a / 32 + 1), σ⟩,
          ?_, .next rfl (.cons rfl ht)⟩
        show (if a % 32 = 0 then _ else none) = _
        rw [if_pos ha]
      · rw [if_neg ha] at he'
        cases he'
  | mstore =>
      obtain ⟨ψ₂, rfl, rfl⟩ := Entry.takeTwo_eq_some hpost
      obtain ⟨a, b, t, t', rfl, rfl, ht⟩ := hrel.word_word_cons
      have he' : (if a % 32 = 0 then
          some (Step.next ⟨p + 1, t, memWrite mem (a / 32) b, maxNat aw (a / 32 + 1), σ⟩)
        else none) = some s := he
      by_cases ha : a % 32 = 0
      · rw [if_pos ha] at he'
        cases he'
        refine ⟨.next ⟨p' + 1, t', memWrite mem (a / 32) b, maxNat aw (a / 32 + 1), σ⟩,
          ?_, .next rfl ht⟩
        show (if a % 32 = 0 then _ else none) = _
        rw [if_pos ha]
      · rw [if_neg ha] at he'
        cases he'
  | sstore =>
      obtain ⟨ψ₂, rfl, rfl⟩ := Entry.takeTwo_eq_some hpost
      obtain ⟨k, v, t, t', rfl, rfl, ht⟩ := hrel.word_word_cons
      cases he
      exact ⟨.next ⟨p' + 1, t', mem, aw, fun j => if j = k then v else σ j⟩, rfl, .next rfl ht⟩
  | jump => exact absurd rfl hj
  | jumpi | jumpdest => cases hpost
  | dup n =>
      obtain ⟨e, hn, rfl⟩ := Entry.dupAt_eq_some hpost
      obtain ⟨v, v', hv, hv', hr⟩ := hrel.nth hn
      have he' : (nth? st n.val).map
          (fun v => Machine.advance ⟨p, st, mem, aw, σ⟩ (v :: st)) = some s := he
      rw [hv] at he'
      cases he'
      refine ⟨.next ⟨p' + 1, v' :: st', mem, aw, σ⟩, ?_, .next rfl (.cons hr hrel)⟩
      show (nth? st' n.val).map (fun v => Machine.advance ⟨p', st', mem, aw, σ⟩ (v :: st')) = _
      rw [hv']
      rfl
  | swap n =>
      obtain ⟨ψ₁, hsw, rfl⟩ := Entry.swapAt_eq_some hpost
      obtain ⟨t, t', ht, ht', hrel₁⟩ := hrel.swap hsw
      have he' : (exchange st n.val).map (Machine.advance ⟨p, st, mem, aw, σ⟩) = some s := he
      rw [ht] at he'
      cases he'
      refine ⟨.next ⟨p' + 1, t', mem, aw, σ⟩, ?_, .next rfl hrel₁⟩
      show (exchange st' n.val).map (Machine.advance ⟨p', st', mem, aw, σ⟩) = _
      rw [ht']
      rfl
  | ret =>
      obtain ⟨ψ₂, rfl, rfl⟩ := Entry.endTwo_eq_some hpost
      obtain ⟨a, b, t, t', rfl, rfl, _⟩ := hrel.word_word_cons
      have he' : (if a % 32 = 0 then
          if b % 32 = 0 then
            some (Step.returned (memSlice mem (a / 32) (b / 32)) σ)
          else none
        else none) = some s := he
      by_cases ha : a % 32 = 0
      · rw [if_pos ha] at he'
        by_cases hb : b % 32 = 0
        · rw [if_pos hb] at he'
          cases he'
          refine ⟨.returned (memSlice mem (a / 32) (b / 32)) σ, ?_,
            .returned (memSlice mem (a / 32) (b / 32)) σ⟩
          show (if a % 32 = 0 then if b % 32 = 0 then _ else none else none) = _
          rw [if_pos ha, if_pos hb]
        · rw [if_neg hb] at he'
          cases he'
      · rw [if_neg ha] at he'
        cases he'
  | revert =>
      obtain ⟨ψ₂, rfl, rfl⟩ := Entry.endTwo_eq_some hpost
      obtain ⟨a, b, t, t', rfl, rfl, _⟩ := hrel.word_word_cons
      have he' : (if b = 0 then some Step.reverted else none) = some s := he
      by_cases hb : b = 0
      · rw [if_pos hb] at he'
        cases he'
        refine ⟨.reverted, ?_, .reverted⟩
        show (if b = 0 then some Step.reverted else none) = _
        rw [if_pos hb]
      · rw [if_neg hb] at he'
        cases he'

end Opcodes

/-! ### The addresses of the labels -/

section Addresses

variable {L : Type}

/-- Each label that the listing binds has an address below `2 ^ 16`, and the address is the
position of the `JUMPDEST` of its binder in the machine code of the listing at the addresses
`addr`. -/
def Addressed (addr : L → Nat) (l : List (Point evmTarget L)) : Prop :=
  ∀ a ℓ b, l = a ++ .label ℓ :: b →
    addr ℓ < 2 ^ 16 ∧ jumpTarget (assembleAt addr l) (addr ℓ) = some (assembleAt addr a).length

/-- A listing that binds no label two times, of fewer than `2 ^ 16` bytes, has each label at
the address of `labelOffset`. -/
theorem addressed_labelOffset [DecidableEq L] {l : List (Point evmTarget L)}
    (hnodup : (binders l).Nodup) (hsize : listingSize l < 2 ^ 16) :
    Addressed (fun ℓ => labelOffset ℓ 0 l) l := by
  intro a ℓ b hl
  have hnot : ℓ ∉ binders a := by
    intro hin
    rw [hl, binders_append] at hnodup
    exact (List.nodup_append.mp hnodup).2.2 ℓ hin ℓ (List.mem_cons_self ..) rfl
  have haddr : labelOffset ℓ 0 l = listingSize a := by
    rw [hl, labelOffset_binder ℓ 0 a b hnot, Nat.zero_add]
  have hlt : listingSize a < 2 ^ 16 := by
    have hsz : listingSize l = listingSize a + (1 + listingSize b) := by
      rw [hl, listingSize_append]
      rfl
    omega
  refine ⟨?_, ?_⟩
  · show labelOffset ℓ 0 l < 2 ^ 16
    rw [haddr]
    exact hlt
  · show jumpTarget (assembleAt (fun ℓ => labelOffset ℓ 0 l) l) (labelOffset ℓ 0 l) = _
    rw [haddr]
    have hj := jumpTarget_label (fun ℓ => labelOffset ℓ 0 l) a ℓ b
    rw [← hl] at hj
    exact hj

/-- A binder of the second listing is a binder of the first, and the two listings from this
binder are in the relation. -/
theorem split_binder {l l' : List (Point evmTarget L)} (h : Elides l l') :
    ∀ {a' : List (Point evmTarget L)} {ℓ : L} {b' : List (Point evmTarget L)},
      l' = a' ++ .label ℓ :: b' →
      ∃ a b, l = a ++ .label ℓ :: b ∧ Elides (.label ℓ :: b) (.label ℓ :: b') := by
  induction h with
  | nil =>
      intro a' ℓ b' hl
      cases a' <;> cases hl
  | keep q h₀ ih =>
      intro a' ℓ b' hl
      cases a' with
      | nil =>
          cases hl
          exact ⟨[], _, rfl, .keep _ h₀⟩
      | cons c a'' =>
          cases hl
          obtain ⟨a, b, rfl, he⟩ := ih rfl
          exact ⟨q :: a, b, rfl, he⟩
  | dropGoto ℓ₁ _ ih =>
      intro a' ℓ b' hl
      obtain ⟨a, b, hab, he⟩ := ih hl
      exact ⟨.jump .goto ℓ₁ :: a, b, congrArg (Point.jump EvmJump.goto ℓ₁ :: ·) hab, he⟩
  | dropLabel ℓ₁ _ ih =>
      intro a' ℓ b' hl
      obtain ⟨a, b, hab, he⟩ := ih hl
      exact ⟨.label ℓ₁ :: a, b, congrArg (Point.label ℓ₁ :: ·) hab, he⟩

end Addresses

/-! ### The simulation -/

section Simulation

variable {L : Type}

/-- The relation of two words at the address of a label of `k` words: the words are the
addresses in the two programs of one label that the listing `l'` binds, and the shape of this
label is the shape of `k` words. -/
def RetRel (stackOf : L → List Entry) (addr addr' : L → Nat) (l' : List (Point evmTarget L))
    (k v v' : Nat) : Prop :=
  ∃ ℓ, ℓ ∈ binders l' ∧ stackOf ℓ = Entry.words k ∧ v = addr ℓ ∧ v' = addr' ℓ

/-- The relation of a configuration of the run of `assembleAt addr l` to a configuration of
the run of `assembleAt addr' l'`, with the same memory, active-words count, and storage. -/
inductive Sim (stackOf : L → List Entry) (addr addr' : L → Nat)
    (l l' : List (Point evmTarget L)) : Machine → Machine → Prop where
  /-- The two runs are before a point of their listings: the rest of `l'` is the rest of `l`
  without some jumps and binders, it has a type from the shape `ψ`, and the stacks are related
  at `ψ`. -/
  | boundary {a b a' b' : List (Point evmTarget L)} {ψ : List Entry} {p p' : Nat}
      {st st' mem : List Nat} {aw : Nat} {σ : Nat → Nat} :
      l = a ++ b → l' = a' ++ b' → Elides b b' → listingPost stackOf b' (some ψ) ≠ none →
      StackRel (RetRel stackOf addr addr' l') ψ st st' →
      p = (assembleAt addr a).length → p' = (assembleAt addr' a').length →
      Sim stackOf addr addr' l l' ⟨p, st, mem, aw, σ⟩ ⟨p', st', mem, aw, σ⟩
  /-- The two runs are after the push of the address of a jump of the two listings, with
  stacks below the address related at the shape of the label. -/
  | goto {a b a' b' : List (Point evmTarget L)} {ℓ : L} {p p' : Nat} {st st' mem : List Nat}
      {aw : Nat} {σ : Nat → Nat} :
      l = a ++ .jump .goto ℓ :: b → l' = a' ++ .jump .goto ℓ :: b' →
      StackRel (RetRel stackOf addr addr' l') (stackOf ℓ) st st' →
      p = (assembleAt addr a).length + 1 → p' = (assembleAt addr' a').length + 1 →
      Sim stackOf addr addr' l l' ⟨p, addr ℓ :: st, mem, aw, σ⟩ ⟨p', addr' ℓ :: st', mem, aw, σ⟩
  /-- The two runs are after the push of the address of a jump on a flag of the two listings,
  with the same flag below the address and stacks below the flag related at the shape of the
  label. -/
  | iftrue {a b a' b' : List (Point evmTarget L)} {ℓ : L} {p p' flag : Nat}
      {st st' mem : List Nat} {aw : Nat} {σ : Nat → Nat} :
      l = a ++ .jump .iftrue ℓ :: b → l' = a' ++ .jump .iftrue ℓ :: b' → Elides b b' →
      listingPost stackOf b' (some (stackOf ℓ)) ≠ none →
      StackRel (RetRel stackOf addr addr' l') (stackOf ℓ) st st' →
      p = (assembleAt addr a).length + 1 → p' = (assembleAt addr' a').length + 1 →
      Sim stackOf addr addr' l l' ⟨p, addr ℓ :: flag :: st, mem, aw, σ⟩
        ⟨p', addr' ℓ :: flag :: st', mem, aw, σ⟩
  /-- The first run is after the push of the address of a jump to the label of the next binder,
  and the listing `l'` does not have this jump: the second run is before the point of `l'`
  after it. -/
  | dropped {a b a' b' : List (Point evmTarget L)} {ℓ : L} {ψ : List Entry} {p p' : Nat}
      {st st' mem : List Nat} {aw : Nat} {σ : Nat → Nat} :
      l = a ++ .jump .goto ℓ :: .label ℓ :: b → l' = a' ++ b' → Elides (.label ℓ :: b) b' →
      listingPost stackOf b' (some ψ) ≠ none →
      StackRel (RetRel stackOf addr addr' l') ψ st st' →
      p = (assembleAt addr a).length + 1 → p' = (assembleAt addr' a').length →
      Sim stackOf addr addr' l l' ⟨p, addr ℓ :: st, mem, aw, σ⟩ ⟨p', st', mem, aw, σ⟩

/-- The result `s` of a step of the first run from `m` has its part in the second run from
`m'`: no step, with the next configuration of the first run related to `m'`; one step with the
same bound of the gas to a related configuration; or one step with the same bound of the gas
to the same end. -/
inductive Follows (stackOf : L → List Entry) (addr addr' : L → Nat)
    (l l' : List (Point evmTarget L)) (cd : CallData) (m m' : Machine) : Step → Prop where
  | stay {m₁ : Machine} : Sim stackOf addr addr' l l' m₁ m' →
      Follows stackOf addr addr' l l' cd m m' (.next m₁)
  | next {m₁ m₁' : Machine} :
      m'.step cd (assembleAt addr' l') = some (.next m₁') →
      m'.gasBound (assembleAt addr' l') = m.gasBound (assembleAt addr l) →
      Sim stackOf addr addr' l l' m₁ m₁' →
      Follows stackOf addr addr' l l' cd m m' (.next m₁)
  | returned {data : List Nat} {σ : Nat → Nat} :
      m'.step cd (assembleAt addr' l') = some (.returned data σ) →
      m'.gasBound (assembleAt addr' l') = m.gasBound (assembleAt addr l) →
      Follows stackOf addr addr' l l' cd m m' (.returned data σ)
  | reverted :
      m'.step cd (assembleAt addr' l') = some .reverted →
      m'.gasBound (assembleAt addr' l') = m.gasBound (assembleAt addr l) →
      Follows stackOf addr addr' l l' cd m m' .reverted

/-- The conditions of the simulation: `l'` is `l` without some jumps and binders, each label
of each listing is at its address in the machine code of the listing, `l'` binds each label of
its references, and `l'` has a type from some shape. -/
structure Elision (stackOf : L → List Entry) (addr addr' : L → Nat)
    (l l' : List (Point evmTarget L)) : Prop where
  elides : Elides l l'
  placed : Addressed addr l
  placed' : Addressed addr' l'
  closed : ∀ ℓ ∈ references l', ℓ ∈ binders l'
  typed : ∃ x, listingPost stackOf l' x ≠ none

variable {stackOf : L → List Entry} {addr addr' : L → Nat} {l l' : List (Point evmTarget L)}
  {cd : CallData} {a b a' b' : List (Point evmTarget L)} {ℓ : L} {ψ : List Entry}
  {p p' : Nat} {st st' mem : List Nat} {aw : Nat} {σ : Nat → Nat} {s : Step}

/-- A step of the first run to a configuration that is related to the configuration of the
second run. -/
theorem Follows.of_stay {m₁ : Machine} {o : Opcode} {m' : Machine}
    (ho : nth? (assembleAt addr l) p = some o)
    (he : Machine.exec cd (assembleAt addr l) ⟨p, st, mem, aw, σ⟩ o = some (.next m₁))
    (hsim : Sim stackOf addr addr' l l' m₁ m')
    (hs : Machine.step cd (assembleAt addr l) ⟨p, st, mem, aw, σ⟩ = some s) :
    Follows stackOf addr addr' l l' cd ⟨p, st, mem, aw, σ⟩ m' s := by
  obtain ⟨rfl, _⟩ := Machine.step_next ho he hs
  exact .stay hsim

/-- A step of each run, at two opcodes with the same bound of the gas, to two related
configurations with the same number of words. -/
theorem Follows.of_next {m₁ m₁' : Machine} {o o' : Opcode}
    (ho : nth? (assembleAt addr l) p = some o) (ho' : nth? (assembleAt addr' l') p' = some o')
    (hgas : o'.gasBound aw st' = o.gasBound aw st)
    (he : Machine.exec cd (assembleAt addr l) ⟨p, st, mem, aw, σ⟩ o = some (.next m₁))
    (he' : Machine.exec cd (assembleAt addr' l') ⟨p', st', mem, aw, σ⟩ o' = some (.next m₁'))
    (hlen : m₁'.stack.length = m₁.stack.length)
    (hsim : Sim stackOf addr addr' l l' m₁ m₁')
    (hs : Machine.step cd (assembleAt addr l) ⟨p, st, mem, aw, σ⟩ = some s) :
    Follows stackOf addr addr' l l' cd ⟨p, st, mem, aw, σ⟩ ⟨p', st', mem, aw, σ⟩ s := by
  obtain ⟨rfl, hl⟩ := Machine.step_next ho he hs
  refine .next (Machine.step_of_next ho' he' (hlen ▸ hl)) ?_ hsim
  rw [Machine.gasBound_of_nth ho', Machine.gasBound_of_nth ho, hgas]

/-- A step of the first run at the binder of a label of the two listings. -/
theorem Follows.label (hl : l = a ++ .label ℓ :: b) (hl' : l' = a' ++ .label ℓ :: b')
    (he : Elides b b') (htyped : listingPost stackOf (.label ℓ :: b') (some ψ) ≠ none)
    (hrel : StackRel (RetRel stackOf addr addr' l') ψ st st')
    (hs : Machine.step cd (assembleAt addr l) ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ =
      some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length, st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ s :=
  Follows.of_next (CodeAt.head (o := .jumpdest) (frag := []) (codeAt_point addr hl))
    (CodeAt.head (o := .jumpdest) (frag := []) (codeAt_point addr' hl')) rfl
    Machine.exec_jumpdest Machine.exec_jumpdest hrel.length_eq
    (.boundary (a := a ++ [Point.label ℓ]) (a' := a' ++ [Point.label ℓ])
      (hl.trans (append_cons_eq ..)) (hl'.trans (append_cons_eq ..)) he
      (listingPost_label_cons htyped).2 hrel
      (length_assembleAt_snoc addr a (.label ℓ)).symm
      (length_assembleAt_snoc addr' a' (.label ℓ)).symm) hs

/-- A step of the first run at a binder that the listing `l'` does not have. -/
theorem Follows.dropLabel (hl : l = a ++ .label ℓ :: b) (hl' : l' = a' ++ b')
    (he : Elides b b') (htyped : listingPost stackOf b' (some ψ) ≠ none)
    (hrel : StackRel (RetRel stackOf addr addr' l') ψ st st')
    (hs : Machine.step cd (assembleAt addr l) ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ =
      some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length, st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ s :=
  Follows.of_stay (CodeAt.head (o := .jumpdest) (frag := []) (codeAt_point addr hl))
    Machine.exec_jumpdest
    (.boundary (a := a ++ [Point.label ℓ]) (hl.trans (append_cons_eq ..)) hl' he htyped hrel
      (length_assembleAt_snoc addr a (.label ℓ)).symm rfl) hs

namespace Elision

variable (E : Elision stackOf addr addr' l l')
include E

/-- A label that `l'` binds has an address below `2 ^ 16` in each program. -/
theorem address_lt (hℓ : ℓ ∈ binders l') : addr ℓ < 2 ^ 16 ∧ addr' ℓ < 2 ^ 16 := by
  obtain ⟨a', b', hl'⟩ := exists_binder hℓ
  obtain ⟨a, b, hl, _⟩ := E.elides.split_binder hl'
  exact ⟨(E.placed a ℓ b hl).1, (E.placed' a' ℓ b' hl').1⟩

/-- The addresses of a label that `l'` binds are valid targets of a jump in the two programs,
and the two runs at these targets with stacks related at the shape of the label are related. -/
theorem lands (hℓ : ℓ ∈ binders l') (mem : List Nat) (aw : Nat) (σ : Nat → Nat) {t t' : List Nat}
    (hrel : StackRel (RetRel stackOf addr addr' l') (stackOf ℓ) t t') :
    ∃ k k', jumpTarget (assembleAt addr l) (addr ℓ) = some k ∧
      jumpTarget (assembleAt addr' l') (addr' ℓ) = some k' ∧
      Sim stackOf addr addr' l l' ⟨k, t, mem, aw, σ⟩ ⟨k', t', mem, aw, σ⟩ := by
  obtain ⟨a', b', hl'⟩ := exists_binder hℓ
  obtain ⟨a, b, hl, he⟩ := E.elides.split_binder hl'
  obtain ⟨x, hx⟩ := E.typed
  exact ⟨_, _, (E.placed a ℓ b hl).2, (E.placed' a' ℓ b' hl').2,
    .boundary hl hl' he (listingPost_at_binder hx hl') hrel rfl rfl⟩

/-- A step of the first run at a `JUMP` to the address of a label that `l'` binds, where the
second run is at a `JUMP` to the address of this label. -/
theorem step_jump (hℓ : ℓ ∈ binders l') {t t' : List Nat}
    (ho : nth? (assembleAt addr l) p = some .jump)
    (ho' : nth? (assembleAt addr' l') p' = some .jump)
    (hrel : StackRel (RetRel stackOf addr addr' l') (stackOf ℓ) t t')
    (hs : Machine.step cd (assembleAt addr l) ⟨p, addr ℓ :: t, mem, aw, σ⟩ = some s) :
    Follows stackOf addr addr' l l' cd ⟨p, addr ℓ :: t, mem, aw, σ⟩
      ⟨p', addr' ℓ :: t', mem, aw, σ⟩ s := by
  obtain ⟨k, k', hk, hk', hsim⟩ := E.lands hℓ mem aw σ hrel
  exact Follows.of_next ho ho' rfl (Machine.exec_jump hk) (Machine.exec_jump hk')
    hrel.length_eq hsim hs

/-- A step of the first run at a point of the two listings whose machine code is one opcode:
an instruction with no label, or a return point. -/
theorem step_plain {o : Opcode} {q : Point evmTarget L} {x : Option (List Entry)}
    (hout : ∀ ad : L → Nat, q.out ad = [o])
    (hl : l = a ++ q :: b) (hl' : l' = a' ++ q :: b') (he : Elides b b')
    (hpost : evmPlainPost o ψ = some x) (htyped : listingPost stackOf b' x ≠ none)
    (hrel : StackRel (RetRel stackOf addr addr' l') ψ st st')
    (hs : Machine.step cd (assembleAt addr l) ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ =
      some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length, st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ s := by
  have ho : nth? (assembleAt addr l) (assembleAt addr a).length = some o :=
    CodeAt.head (frag := []) (hout addr ▸ codeAt_point addr hl)
  have ho' : nth? (assembleAt addr' l') (assembleAt addr' a').length = some o :=
    CodeAt.head (frag := []) (hout addr' ▸ codeAt_point addr' hl')
  by_cases hj : o = .jump
  · subst hj
    obtain ⟨k, rfl, rfl⟩ := Entry.jumpOn_eq_some hpost
    cases hrel with
    | cons hret ht =>
        have hret' : RetRel stackOf addr addr' l' k _ _ := hret
        obtain ⟨ℓ, hℓ, hstack, rfl, rfl⟩ := hret'
        rw [← hstack] at ht
        exact E.step_jump hℓ ho ho' ht hs
  · rw [Machine.step_eq_of_nth ho] at hs
    cases hexec : Machine.exec cd (assembleAt addr l)
        ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ o with
    | none =>
        rw [hexec] at hs
        cases hs
    | some s₀ =>
        rw [hexec] at hs
        obtain ⟨s₀', hexec', hrel₀⟩ := exec_rel (code' := assembleAt addr' l')
          (p' := (assembleAt addr' a').length) hj hpost hrel hexec
        obtain ⟨s', hb', hrel₁⟩ := hrel₀.bounded hs
        have hstep : Machine.step cd (assembleAt addr' l')
            ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ = some s' := by
          rw [Machine.step_eq_of_nth ho', hexec']
          exact hb'
        have hgas : Machine.gasBound (assembleAt addr' l')
              ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ =
            Machine.gasBound (assembleAt addr l) ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ := by
          rw [Machine.gasBound_of_nth ho', Machine.gasBound_of_nth ho]
          exact gasBound_rel hpost hrel
        cases hrel₁ with
        | next hx hrel₂ =>
            exact .next hstep hgas
              (.boundary (a := a ++ [q]) (a' := a' ++ [q])
                (hl.trans (append_cons_eq ..)) (hl'.trans (append_cons_eq ..)) he
                (hx ▸ htyped) hrel₂
                ((length_assembleAt_snoc addr a q).trans
                  (congrArg (fun c => (assembleAt addr a).length + c.length) (hout addr))).symm
                ((length_assembleAt_snoc addr' a' q).trans
                  (congrArg (fun c => (assembleAt addr' a').length + c.length)
                    (hout addr'))).symm)
        | returned data σ₁ => exact .returned hstep hgas
        | reverted => exact .reverted hstep hgas

/-- A step of the first run at the push of the address of a jump of the two listings. -/
theorem step_goto (hl : l = a ++ .jump .goto ℓ :: b) (hl' : l' = a' ++ .jump .goto ℓ :: b')
    (hrel : StackRel (RetRel stackOf addr addr' l') (stackOf ℓ) st st')
    (hs : Machine.step cd (assembleAt addr l) ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ =
      some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length, st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ s := by
  have hℓ : ℓ ∈ binders l' := E.closed ℓ (by rw [hl']; exact mem_references_jump a' _ ℓ b')
  obtain ⟨ha, ha'⟩ := E.address_lt hℓ
  exact Follows.of_next
    (CodeAt.head (o := pushAddress (addr ℓ)) (frag := [.jump]) (codeAt_point addr hl))
    (CodeAt.head (o := pushAddress (addr' ℓ)) (frag := [.jump]) (codeAt_point addr' hl')) rfl
    (Machine.exec_pushAddress ha) (Machine.exec_pushAddress ha')
    (congrArg (· + 1) hrel.length_eq) (.goto hl hl' hrel rfl rfl) hs

/-- A step of the first run at the push of the address of a jump on a flag of the two
listings. -/
theorem step_iftrue (hl : l = a ++ .jump .iftrue ℓ :: b)
    (hl' : l' = a' ++ .jump .iftrue ℓ :: b') (he : Elides b b')
    (htyped : listingPost stackOf b' (some (stackOf ℓ)) ≠ none)
    (hrel : StackRel (RetRel stackOf addr addr' l') (.word :: stackOf ℓ) st st')
    (hs : Machine.step cd (assembleAt addr l) ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ =
      some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length, st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ s := by
  have hℓ : ℓ ∈ binders l' := E.closed ℓ (by rw [hl']; exact mem_references_jump a' _ ℓ b')
  obtain ⟨ha, ha'⟩ := E.address_lt hℓ
  obtain ⟨flag, t, t', rfl, rfl, ht⟩ := hrel.word_cons
  exact Follows.of_next
    (CodeAt.head (o := pushAddress (addr ℓ)) (frag := [.jumpi]) (codeAt_point addr hl))
    (CodeAt.head (o := pushAddress (addr' ℓ)) (frag := [.jumpi]) (codeAt_point addr' hl')) rfl
    (Machine.exec_pushAddress ha) (Machine.exec_pushAddress ha')
    (congrArg (· + 2) ht.length_eq) (.iftrue hl hl' he htyped ht rfl rfl) hs

/-- A step of the first run at the push of the address of a label of the two listings. -/
theorem step_pushLabel (hl : l = a ++ .jump .pushLabel ℓ :: b)
    (hl' : l' = a' ++ .jump .pushLabel ℓ :: b') (he : Elides b b')
    (hwords : stackOf ℓ = Entry.words (stackOf ℓ).length)
    (htyped : listingPost stackOf b' (some (.ret (stackOf ℓ).length :: ψ)) ≠ none)
    (hrel : StackRel (RetRel stackOf addr addr' l') ψ st st')
    (hs : Machine.step cd (assembleAt addr l) ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ =
      some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length, st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ s := by
  have hℓ : ℓ ∈ binders l' := E.closed ℓ (by rw [hl']; exact mem_references_jump a' _ ℓ b')
  obtain ⟨ha, ha'⟩ := E.address_lt hℓ
  have hret : RetRel stackOf addr addr' l' (stackOf ℓ).length (addr ℓ) (addr' ℓ) :=
    Exists.intro ℓ ⟨hℓ, hwords, rfl, rfl⟩
  exact Follows.of_next
    (CodeAt.head (o := pushAddress (addr ℓ)) (frag := []) (codeAt_point addr hl))
    (CodeAt.head (o := pushAddress (addr' ℓ)) (frag := []) (codeAt_point addr' hl')) rfl
    (Machine.exec_pushAddress ha) (Machine.exec_pushAddress ha')
    (congrArg (· + 1) hrel.length_eq)
    (.boundary (a := a ++ [(Point.jump EvmJump.pushLabel ℓ : Point evmTarget L)])
      (a' := a' ++ [(Point.jump EvmJump.pushLabel ℓ : Point evmTarget L)])
      (hl.trans (append_cons_eq ..)) (hl'.trans (append_cons_eq ..)) he htyped
      (.cons hret hrel)
      (length_assembleAt_snoc addr a (.jump .pushLabel ℓ)).symm
      (length_assembleAt_snoc addr' a' (.jump .pushLabel ℓ)).symm) hs

/-- A step of the first run at the push of the address of a jump that `l'` does not have. -/
theorem step_dropGoto (hl : l = a ++ .jump .goto ℓ :: .label ℓ :: b) (hl' : l' = a' ++ b')
    (he : Elides (.label ℓ :: b) b') (htyped : listingPost stackOf b' (some ψ) ≠ none)
    (hrel : StackRel (RetRel stackOf addr addr' l') ψ st st')
    (hs : Machine.step cd (assembleAt addr l) ⟨(assembleAt addr a).length, st, mem, aw, σ⟩ =
      some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length, st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ s :=
  Follows.of_stay
    (CodeAt.head (o := pushAddress (addr ℓ)) (frag := [.jump]) (codeAt_point addr hl))
    (Machine.exec_pushAddress
      (E.placed (a ++ [.jump .goto ℓ]) ℓ b (hl.trans (append_cons_eq ..))).1)
    (.dropped hl hl' he htyped hrel rfl rfl) hs

/-- A step of the first run at the `JUMP` of a jump of the two listings. -/
theorem step_goto_jump (hl : l = a ++ .jump .goto ℓ :: b)
    (hl' : l' = a' ++ .jump .goto ℓ :: b')
    (hrel : StackRel (RetRel stackOf addr addr' l') (stackOf ℓ) st st')
    (hs : Machine.step cd (assembleAt addr l)
      ⟨(assembleAt addr a).length + 1, addr ℓ :: st, mem, aw, σ⟩ = some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length + 1, addr ℓ :: st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length + 1, addr' ℓ :: st', mem, aw, σ⟩ s :=
  E.step_jump (E.closed ℓ (by rw [hl']; exact mem_references_jump a' _ ℓ b'))
    (CodeAt.head (frag := [])
      (CodeAt.tail (o := pushAddress (addr ℓ)) (codeAt_point addr hl)))
    (CodeAt.head (frag := [])
      (CodeAt.tail (o := pushAddress (addr' ℓ)) (codeAt_point addr' hl')))
    hrel hs

/-- A step of the first run at the `JUMPI` of a jump on a flag of the two listings. -/
theorem step_iftrue_jump {flag : Nat} (hl : l = a ++ .jump .iftrue ℓ :: b)
    (hl' : l' = a' ++ .jump .iftrue ℓ :: b') (he : Elides b b')
    (htyped : listingPost stackOf b' (some (stackOf ℓ)) ≠ none)
    (hrel : StackRel (RetRel stackOf addr addr' l') (stackOf ℓ) st st')
    (hs : Machine.step cd (assembleAt addr l)
      ⟨(assembleAt addr a).length + 1, addr ℓ :: flag :: st, mem, aw, σ⟩ = some s) :
    Follows stackOf addr addr' l l' cd
      ⟨(assembleAt addr a).length + 1, addr ℓ :: flag :: st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length + 1, addr' ℓ :: flag :: st', mem, aw, σ⟩ s := by
  have ho : nth? (assembleAt addr l) ((assembleAt addr a).length + 1) = some .jumpi :=
    CodeAt.head (frag := []) (CodeAt.tail (o := pushAddress (addr ℓ)) (codeAt_point addr hl))
  have ho' : nth? (assembleAt addr' l') ((assembleAt addr' a').length + 1) = some .jumpi :=
    CodeAt.head (frag := [])
      (CodeAt.tail (o := pushAddress (addr' ℓ)) (codeAt_point addr' hl'))
  by_cases hflag : flag = 0
  · subst hflag
    exact Follows.of_next ho ho' rfl Machine.exec_jumpi_skipped Machine.exec_jumpi_skipped
      hrel.length_eq
      (.boundary (a := a ++ [(Point.jump EvmJump.iftrue ℓ : Point evmTarget L)])
        (a' := a' ++ [(Point.jump EvmJump.iftrue ℓ : Point evmTarget L)])
        (hl.trans (append_cons_eq ..)) (hl'.trans (append_cons_eq ..)) he htyped hrel
        (length_assembleAt_snoc addr a (.jump .iftrue ℓ)).symm
        (length_assembleAt_snoc addr' a' (.jump .iftrue ℓ)).symm) hs
  · have hℓ : ℓ ∈ binders l' :=
      E.closed ℓ (by rw [hl']; exact mem_references_jump a' _ ℓ b')
    obtain ⟨k, k', hk, hk', hsim⟩ := E.lands hℓ mem aw σ hrel
    exact Follows.of_next ho ho' rfl (Machine.exec_jumpi_taken hk hflag)
      (Machine.exec_jumpi_taken hk' hflag) hrel.length_eq hsim hs

/-- A step of the first run at the `JUMP` of a jump that `l'` does not have. -/
theorem step_dropGoto_jump (hl : l = a ++ .jump .goto ℓ :: .label ℓ :: b)
    (hl' : l' = a' ++ b') (he : Elides (.label ℓ :: b) b')
    (htyped : listingPost stackOf b' (some ψ) ≠ none)
    (hrel : StackRel (RetRel stackOf addr addr' l') ψ st st')
    (hs : Machine.step cd (assembleAt addr l)
      ⟨(assembleAt addr a).length + 1, addr ℓ :: st, mem, aw, σ⟩ = some s) :
    Follows stackOf addr addr' l l' cd ⟨(assembleAt addr a).length + 1, addr ℓ :: st, mem, aw, σ⟩
      ⟨(assembleAt addr' a').length, st', mem, aw, σ⟩ s :=
  have hl₁ : l = (a ++ [.jump .goto ℓ]) ++ .label ℓ :: b := hl.trans (append_cons_eq ..)
  Follows.of_stay
    (CodeAt.head (frag := []) (CodeAt.tail (o := pushAddress (addr ℓ)) (codeAt_point addr hl)))
    (Machine.exec_jump (E.placed _ ℓ b hl₁).2)
    (.boundary hl₁ hl' he htyped hrel rfl rfl) hs

/-- One step of the first run from a configuration that is related to a configuration of the
second run is one step of the second run with the same bound of the gas, or no step of the
second run. -/
theorem step {m m' : Machine} (hsim : Sim stackOf addr addr' l l' m m')
    (hs : m.step cd (assembleAt addr l) = some s) :
    Follows stackOf addr addr' l l' cd m m' s := by
  cases hsim with
  | boundary hl hl' he htyped hrel hp hp' =>
      subst hp hp'
      cases he with
      | nil =>
          obtain ⟨o, _, ho, _, _⟩ := Machine.step_eq_some hs
          have ho' : nth? (assembleAt addr l) (assembleAt addr _).length = some o := ho
          rw [hl, List.append_nil, nth?_length_eq_none] at ho'
          cases ho'
      | keep q he =>
          obtain ⟨x, hpost, htyped'⟩ := listingPost_cons htyped
          cases q with
          | plain o => exact E.step_plain (fun _ => rfl) hl hl' he hpost htyped' hrel hs
          | ret o ℓs =>
              exact E.step_plain (fun _ => rfl) hl hl' he (evmRetPost_plain hpost) htyped' hrel hs
          | label ℓ => exact Follows.label hl hl' he htyped hrel hs
          | jump j ℓ =>
              cases j with
              | goto =>
                  obtain ⟨rfl, _⟩ := evmJumpPost_goto hpost
                  exact E.step_goto hl hl' hrel hs
              | iftrue =>
                  obtain ⟨rfl, rfl⟩ := evmJumpPost_iftrue hpost
                  exact E.step_iftrue hl hl' he htyped' hrel hs
              | pushLabel =>
                  obtain ⟨hwords, rfl⟩ := evmJumpPost_pushLabel hpost
                  exact E.step_pushLabel hl hl' he hwords htyped' hrel hs
      | dropGoto ℓ he => exact E.step_dropGoto hl hl' he htyped hrel hs
      | dropLabel ℓ he => exact Follows.dropLabel hl hl' he htyped hrel hs
  | goto hl hl' hrel hp hp' =>
      subst hp hp'
      exact E.step_goto_jump hl hl' hrel hs
  | iftrue hl hl' he htyped hrel hp hp' =>
      subst hp hp'
      exact E.step_iftrue_jump hl hl' he htyped hrel hs
  | dropped hl hl' he htyped hrel hp hp' =>
      subst hp hp'
      exact E.step_dropGoto_jump hl hl' he htyped hrel hs

/-- A run of the first program that ends, from a configuration that is related to a
configuration of the second program, is a run of the second program with the same end and a
bound of the gas that is not larger. -/
theorem ends {m : Machine} {g : Nat} {r : Option (List Nat × (Nat → Nat))}
    (h : Machine.Ends cd (assembleAt addr l) m g r) :
    ∀ {m' : Machine}, Sim stackOf addr addr' l l' m m' →
      ∃ g', g' ≤ g ∧ Machine.Ends cd (assembleAt addr' l') m' g' r := by
  induction h with
  | returned hs =>
      intro m' hsim
      cases E.step hsim hs with
      | returned hs' hg => exact ⟨_, Nat.le_of_eq hg, .returned hs'⟩
  | reverted hs =>
      intro m' hsim
      cases E.step hsim hs with
      | reverted hs' hg => exact ⟨_, Nat.le_of_eq hg, .reverted hs'⟩
  | step hs _ ih =>
      intro m' hsim
      cases E.step hsim hs with
      | stay hsim₁ =>
          obtain ⟨g', hle, hends⟩ := ih hsim₁
          exact ⟨g', Nat.le_trans hle (Nat.le_add_left _ _), hends⟩
      | next hs' hg hsim₁ =>
          obtain ⟨g', hle, hends⟩ := ih hsim₁
          refine ⟨_, ?_, .step hs' hends⟩
          rw [hg]
          exact Nat.add_le_add_left hle _

end Elision

end Simulation

/-- For a listing `l'` that is the listing `l` without some jumps to the label of the next
binder and without some binders, a run of the machine on `assemble l` that ends is a run on
`assemble l'` with the same end and a bound of the gas that is not larger. The listing `l`
binds no label two times and has fewer than `2 ^ 16` bytes, and the listing `l'` binds each
label of its references and has a type from the shape of the words of the first stack. -/
theorem ends {L : Type} [DecidableEq L] {stackOf : L → List Entry}
    {l l' : List (Point evmTarget L)} (he : Elides l l')
    (hnodup : (binders l).Nodup) (hsize : listingSize l < 2 ^ 16)
    (hclosed : ∀ ℓ ∈ references l', ℓ ∈ binders l')
    {ψ₂ : List Entry} {st : List Nat}
    (hshape : wellShaped stackOf (Entry.words st.length) ψ₂ l' = true)
    {cd : CallData} {mem : List Nat} {aw : Nat} {σ : Nat → Nat} {g : Nat}
    {r : Option (List Nat × (Nat → Nat))}
    (h : Machine.Ends cd (assemble l) ⟨0, st, mem, aw, σ⟩ g r) :
    ∃ g', g' ≤ g ∧ Machine.Ends cd (assemble l') ⟨0, st, mem, aw, σ⟩ g' r := by
  have htyped : listingPost stackOf l' (some (Entry.words st.length)) ≠ none :=
    listingPost_of_wellShaped hshape
  have E : Elision stackOf (fun ℓ => labelOffset ℓ 0 l) (fun ℓ => labelOffset ℓ 0 l') l l' :=
    ⟨he, addressed_labelOffset hnodup hsize,
      addressed_labelOffset (he.binders_nodup hnodup) (Nat.lt_of_le_of_lt he.size_le hsize),
      hclosed, ⟨_, htyped⟩⟩
  exact E.ends h (.boundary (a := []) (a' := []) rfl rfl he htyped (StackRel.words st) rfl rfl)

end Elides

/-- For a listing `l` between the listings `pre` and `post`, a run of the machine on the
listing with `l` that ends is a run on the listing with `fallthrough l` with the same end and a
bound of the gas that is not larger. The listing with `l` binds no label two times and has
fewer than `2 ^ 16` bytes, and the listing with `fallthrough l` binds each label of its
references and has a type from the shape of the words of the first stack. -/
theorem fallthrough_ends {L : Type} [DecidableEq L] {stackOf : L → List Entry}
    {pre l post : List (Point evmTarget L)}
    (hnodup : (binders (pre ++ l ++ post)).Nodup)
    (hsize : listingSize (pre ++ l ++ post) < 2 ^ 16)
    (hclosed : ∀ ℓ ∈ references (pre ++ fallthrough l ++ post),
      ℓ ∈ binders (pre ++ fallthrough l ++ post))
    {ψ₂ : List Entry} {st : List Nat}
    (hshape : wellShaped stackOf (Entry.words st.length) ψ₂ (pre ++ fallthrough l ++ post) =
      true)
    {cd : CallData} {mem : List Nat} {aw : Nat} {σ : Nat → Nat} {g : Nat}
    {r : Option (List Nat × (Nat → Nat))}
    (h : Machine.Ends cd (assemble (pre ++ l ++ post)) ⟨0, st, mem, aw, σ⟩ g r) :
    ∃ g', g' ≤ g ∧
      Machine.Ends cd (assemble (pre ++ fallthrough l ++ post)) ⟨0, st, mem, aw, σ⟩ g' r :=
  (Elides.append pre (elides_fallthrough l) post).ends hnodup hsize hclosed hshape h

end Sonatina
