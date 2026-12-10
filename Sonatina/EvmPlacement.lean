import Sonatina.EvmLower

/-!
# Listings in a program

`pcAfter addr l` is the index of the first opcode after the machine code of the listing `l`.
`Placed addr code before frag` says that the listing `frag` is in the program `code` after the
machine code of the listing `before`, with each label of `frag` at the position of its
`JUMPDEST`. A part of a listing with each label at its address (`LabelsAt`) is placed in the
machine code of the listing (`placed_of_labelsAt`), and a listing that binds no label two times
is placed in its machine code at the addresses of `labelOffset` (`placed_listing`).
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower

/-! ### Listings in a program -/

/-- The index of the first opcode after the machine code of a listing. -/
abbrev pcAfter (addr : EvmLabel → Nat) (l : List (Point evmTarget EvmLabel)) : Nat :=
  (assembleAt addr l).length

/-- The number of the opcodes of two listings in sequence. -/
theorem pcAfter_append (addr : EvmLabel → Nat) (a b : List (Point evmTarget EvmLabel)) :
    pcAfter addr (a ++ b) = pcAfter addr a + pcAfter addr b := by
  show (assembleAt addr (a ++ b)).length = _
  rw [assembleAt_append, List.length_append]

/-- The machine code of a listing of opcodes is the opcodes. -/
theorem assembleAt_plainPoints (addr : EvmLabel → Nat) : ∀ c : List Opcode,
    assembleAt addr (plainPoints c) = c
  | [] => rfl
  | o :: c => congrArg (o :: ·) (assembleAt_plainPoints addr c)

/-- A listing of opcodes has the number of its opcodes. -/
theorem pcAfter_plainPoints (addr : EvmLabel → Nat) (c : List Opcode) :
    pcAfter addr (plainPoints c) = c.length := by
  show (assembleAt addr (plainPoints c)).length = _
  rw [assembleAt_plainPoints]

/-- The binder of a label is one opcode. -/
theorem pcAfter_label (addr : EvmLabel → Nat) (l : List (Point evmTarget EvmLabel))
    (ℓ : EvmLabel) : pcAfter addr (l ++ [.label ℓ]) = pcAfter addr l + 1 := by
  rw [pcAfter_append]
  rfl

/-- An instruction with no label is one opcode. -/
theorem pcAfter_plain (addr : EvmLabel → Nat) (l : List (Point evmTarget EvmLabel))
    (o : Opcode) : pcAfter addr (l ++ [.plain o]) = pcAfter addr l + 1 := by
  rw [pcAfter_append]
  rfl

/-- A return point is one opcode. -/
theorem pcAfter_ret (addr : EvmLabel → Nat) (l : List (Point evmTarget EvmLabel))
    (o : Opcode) (ℓs : List EvmLabel) :
    pcAfter addr (l ++ [.ret o ℓs]) = pcAfter addr l + 1 := by
  rw [pcAfter_append]
  rfl

/-- The listing `frag` is placed in the program `code` after the listing `before`: the machine
code of `frag` is in `code` after the machine code of `before`, and the address of each label
of `frag` is below `2 ^ 16` and is the position of the `JUMPDEST` of its binder. -/
structure Placed (addr : EvmLabel → Nat) (code : List Opcode)
    (before frag : List (Point evmTarget EvmLabel)) : Prop where
  codeAt : CodeAt code (pcAfter addr before) (assembleAt addr frag)
  label : ∀ a ℓ b, frag = a ++ .label ℓ :: b →
    addr ℓ < 2 ^ 16 ∧ jumpTarget code (addr ℓ) = some (pcAfter addr (before ++ a))

/-- A part of a listing with each label at its address, in a program of at most `2 ^ 16` bytes
before the end of the part, is placed in the machine code of the listing. -/
theorem placed_of_labelsAt {addr : EvmLabel → Nat} {pre l : List (Point evmTarget EvmLabel)}
    (post : List (Point evmTarget EvmLabel)) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16) :
    Placed addr (assembleAt addr (pre ++ l ++ post)) pre l where
  codeAt := ⟨assembleAt addr pre, assembleAt addr post, by
    rw [assembleAt_append, assembleAt_append], rfl⟩
  label a ℓ b hl := by
    subst hl
    rw [hlabels a ℓ b rfl]
    constructor
    · have hsz : listingSize (pre ++ (a ++ Point.label ℓ :: b)) =
          listingSize (pre ++ a) + (1 + listingSize b) := by
        rw [← List.append_assoc, listingSize_append]
        rfl
      omega
    · have hw : pre ++ (a ++ Point.label ℓ :: b) ++ post =
          (pre ++ a) ++ Point.label ℓ :: (b ++ post) := by
        simp only [List.append_assoc, List.cons_append]
      rw [hw]
      exact jumpTarget_label addr (pre ++ a) ℓ (b ++ post)

/-- A listing that binds no label two times, of at most `2 ^ 16` bytes, is placed in its machine
code. -/
theorem placed_listing (l : List (Point evmTarget EvmLabel)) (hnodup : (binders l).Nodup)
    (hsize : listingSize l ≤ 2 ^ 16) :
    Placed (fun ℓ => labelOffset ℓ 0 l) (assemble l) [] l := by
  have hlabels : LabelsAt (fun ℓ => labelOffset ℓ 0 ([] ++ l ++ [])) [] l :=
    labelsAt_labelOffset (pre := []) (post := []) (by
      rw [List.append_nil]
      exact hnodup)
  have hP := placed_of_labelsAt (addr := fun ℓ => labelOffset ℓ 0 ([] ++ l ++ [])) []
    hlabels hsize
  have hnil : [] ++ l ++ [] = l := List.append_nil l
  rw [hnil] at hP
  exact hP

namespace Placed

variable {addr : EvmLabel → Nat} {code : List Opcode}
  {before f f₁ f₂ : List (Point evmTarget EvmLabel)}

/-- The first of two placed listings in sequence is placed. -/
theorem left (h : Placed addr code before (f₁ ++ f₂)) : Placed addr code before f₁ where
  codeAt := by
    have hc := h.codeAt
    rw [assembleAt_append] at hc
    exact hc.left
  label a ℓ b hf := h.label a ℓ (b ++ f₂) (by rw [hf]; simp only [List.append_assoc,
    List.cons_append])

/-- The second of two placed listings in sequence is placed after the first. -/
theorem right (h : Placed addr code before (f₁ ++ f₂)) :
    Placed addr code (before ++ f₁) f₂ where
  codeAt := by
    have hc := h.codeAt
    rw [assembleAt_append] at hc
    rw [pcAfter_append]
    exact hc.right
  label a ℓ b hf := by
    have hl := h.label (f₁ ++ a) ℓ b (by rw [hf, List.append_assoc])
    rwa [← List.append_assoc] at hl

/-- The points after the first point of a placed listing are placed after the point. -/
theorem tail {p : Point evmTarget EvmLabel} (h : Placed addr code before (p :: f)) :
    Placed addr code (before ++ [p]) f :=
  right (f₁ := [p]) h

/-- A part in the middle of a placed listing is placed. -/
theorem middle {x y : List (Point evmTarget EvmLabel)}
    (h : Placed addr code before (x ++ f ++ y)) : Placed addr code (before ++ x) f :=
  h.left.right

/-- The opcode at the start of a placed listing is the opcode of the program at its index. -/
theorem plain_at {o : Opcode} (h : Placed addr code before (.plain o :: f)) :
    nth? code (pcAfter addr before) = some o :=
  CodeAt.head (frag := assembleAt addr f) h.codeAt

/-- The opcode of a return point at the start of a placed listing is the opcode of the program
at its index. -/
theorem ret_at {o : Opcode} {ℓs : List EvmLabel} (h : Placed addr code before (.ret o ℓs :: f)) :
    nth? code (pcAfter addr before) = some o :=
  CodeAt.head (frag := assembleAt addr f) h.codeAt

/-- The label of each binder of a placed listing has an address below `2 ^ 16` that is a valid
target of a jump. -/
theorem binder_target {ℓ : EvmLabel} (h : Placed addr code before f) (hℓ : ℓ ∈ binders f) :
    addr ℓ < 2 ^ 16 ∧ ∃ k, jumpTarget code (addr ℓ) = some k := by
  obtain ⟨a, b, rfl⟩ := exists_binder hℓ
  exact ⟨(h.label a ℓ b rfl).1, _, (h.label a ℓ b rfl).2⟩

/-- The opcodes at the start of a placed listing are opcodes of the program. -/
theorem plainPoints_at {c : List Opcode} (h : Placed addr code before (plainPoints c ++ f)) :
    CodeAt code (pcAfter addr before) c := by
  have hc := h.left.codeAt
  rwa [assembleAt_plainPoints] at hc

/-- The opcodes of a placed listing of opcodes are opcodes of the program. -/
theorem plainPoints_only {c : List Opcode} (h : Placed addr code before (plainPoints c)) :
    CodeAt code (pcAfter addr before) c := by
  have hc := h.codeAt
  rwa [assembleAt_plainPoints] at hc

/-- The address of a label at the start of a placed listing. -/
theorem label_at {ℓ : EvmLabel} (h : Placed addr code before (.label ℓ :: f)) :
    addr ℓ < 2 ^ 16 ∧ jumpTarget code (addr ℓ) = some (pcAfter addr before) := by
  have hl := h.label [] ℓ f rfl
  rwa [List.append_nil] at hl

section Runs

variable {cd : CallData} {st : List Nat} {mem : List Nat} {σ : Nat → Nat}

/-- A placed jump to a label goes to the index after the `JUMPDEST` of the label. -/
theorem goes_goto {ℓ : EvmLabel} {k : Nat} (h : Placed addr code before (.jump .goto ℓ :: f))
    (ha : addr ℓ < 2 ^ 16) (hk : jumpTarget code (addr ℓ) = some k)
    (hb : st.length + 1 ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, st, mem, σ⟩ ⟨k + 1, st, mem, σ⟩ :=
  Machine.goes_goto
    (CodeAt.left (a := [pushAddress (addr ℓ), .jump]) (b := assembleAt addr f) h.codeAt) ha hk hb

/-- A placed jump on a flag that is not zero goes to the index after the `JUMPDEST` of the
label. -/
theorem goes_iftrue_taken {ℓ : EvmLabel} {k flag : Nat}
    (h : Placed addr code before (.jump .iftrue ℓ :: f)) (ha : addr ℓ < 2 ^ 16)
    (hk : jumpTarget code (addr ℓ) = some k) (hflag : flag ≠ 0) (hb : st.length + 2 ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, flag :: st, mem, σ⟩ ⟨k + 1, st, mem, σ⟩ :=
  Machine.goes_iftrue_taken
    (CodeAt.left (a := [pushAddress (addr ℓ), .jumpi]) (b := assembleAt addr f) h.codeAt)
    ha hk hflag hb

/-- A placed jump on the flag zero goes to the next point. -/
theorem goes_iftrue_skipped {ℓ : EvmLabel}
    (h : Placed addr code before (.jump .iftrue ℓ :: f)) (ha : addr ℓ < 2 ^ 16)
    (hb : st.length + 2 ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, 0 :: st, mem, σ⟩
      ⟨pcAfter addr (before ++ [.jump .iftrue ℓ]), st, mem, σ⟩ := by
  rw [pcAfter_append]
  exact Machine.goes_iftrue_skipped
    (CodeAt.left (a := [pushAddress (addr ℓ), .jumpi]) (b := assembleAt addr f) h.codeAt) ha hb

/-- A placed push of a label puts the address of the label on the stack. -/
theorem goes_pushLabel {ℓ : EvmLabel} (h : Placed addr code before (.jump .pushLabel ℓ :: f))
    (ha : addr ℓ < 2 ^ 16) (hb : st.length + 1 ≤ 1024) :
    Machine.Goes cd code ⟨pcAfter addr before, st, mem, σ⟩
      ⟨pcAfter addr (before ++ [.jump .pushLabel ℓ]), addr ℓ :: st, mem, σ⟩ := by
  rw [pcAfter_append]
  exact Machine.goes_pushAddress
    (CodeAt.head (o := pushAddress (addr ℓ)) (frag := assembleAt addr f) h.codeAt) ha hb

end Runs

end Placed

end Sonatina
