import Sonatina.Listing
import Sonatina.EvmCode

/-!
# The EVM as a target of listings

`evmTarget` is the `Target` of the EVM opcodes. An entry of a stack shape is a word, or the
address of a label with the number of the words of the stack of the label (`Entry`). The
instructions with no label are the opcodes, and the instructions with a reference to a label
are a jump, a jump on a flag that is not zero, and the push of the address of the label
(`EvmJump`). The machine code of a reference is a `PUSH2` of the address, and the binder of a
label is a `JUMPDEST`.

`evmPlainPost` and `evmJumpPost` are the types of the instructions on stack shapes. A stack has
at most 1024 entries. A `JUMP` to an address on the stack has a type on the address of a label
of `k` words above `k` words exactly. `evmRetPost` is the type of a return point: a `JUMP` on
such a stack, where the return point has a reference and each of its references is to a label
of `k` words (`Entry.returnOn`). A return point with a type has the type of its `JUMP`
(`evmRetPost_plain`).

The machine code of a listing has the size of the listing (`codeSize_assembleAt`), the address
of a label is the size of the points before its binder (`labelOffset_binder`), and this address
is a valid target of a jump, the `JUMPDEST` of the binder (`jumpTarget_label`). `LabelsAt` is
the condition that each label of a part of a listing is at this address, and it holds for the
addresses of `labelOffset` in a listing that binds no label two times (`labelsAt_of_nodup`).

Reference: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Section 9.4.3 (the valid jump destinations) and Appendix H.2.
-/

set_option autoImplicit false

namespace Sonatina

/-- An entry of a stack shape: a word, or the address of a label whose stack has `n` words. -/
inductive Entry where
  | word
  | ret (n : Nat)
  deriving DecidableEq

/-- The instructions with a reference to a label: a jump to the label, a jump to the label on a
flag that is not zero, and the push of the address of the label. -/
inductive EvmJump where
  | goto
  | iftrue
  | pushLabel

/-- The exchange of the first element of a list with its element `n + 1`. -/
def swapTop {α : Type} : List α → Nat → Option (List α)
  | [], _ => none
  | a :: t, n =>
      match nth? t n with
      | none => none
      | some v => some (v :: t.set n a)

namespace Entry

/-- The shape of `n` words. -/
def words (n : Nat) : List Entry := List.replicate n .word

/-- The shape below a word. -/
def popWord : List Entry → Option (List Entry)
  | [] => none
  | .word :: ψ => some ψ
  | .ret _ :: _ => none

/-- A shape before the next instruction: a shape of at most 1024 entries. -/
def next (ψ : List Entry) : Option (Option (List Entry)) :=
  if ψ.length ≤ 1024 then some (some ψ) else none

/-- The type of an opcode from one word to one word. -/
def unary (ψ : List Entry) : Option (Option (List Entry)) :=
  match popWord ψ with
  | none => none
  | some ψ₁ => some (some (.word :: ψ₁))

/-- The type of an opcode from two words to one word. -/
def binary (ψ : List Entry) : Option (Option (List Entry)) :=
  match popWord ψ with
  | none => none
  | some ψ₁ =>
      match popWord ψ₁ with
      | none => none
      | some ψ₂ => some (some (.word :: ψ₂))

/-- The type of an opcode that takes two words. -/
def takeTwo (ψ : List Entry) : Option (Option (List Entry)) :=
  match popWord ψ with
  | none => none
  | some ψ₁ =>
      match popWord ψ₁ with
      | none => none
      | some ψ₂ => some (some ψ₂)

/-- The type of an opcode that takes two words and ends the run. -/
def endTwo (ψ : List Entry) : Option (Option (List Entry)) :=
  match popWord ψ with
  | none => none
  | some ψ₁ =>
      match popWord ψ₁ with
      | none => none
      | some _ => some none

/-- The type of `POP`: it takes one entry. -/
def takeAny : List Entry → Option (Option (List Entry))
  | [] => none
  | _ :: ψ => some (some ψ)

/-- The type of `JUMP`: the address of a label of `k` words above `k` words exactly. Control
does not go to the next instruction. -/
def jumpOn : List Entry → Option (Option (List Entry))
  | [] => none
  | .word :: _ => none
  | .ret k :: ψ => if ψ = words k then some none else none

/-- The type of a return with references to labels of the shapes `targets`: the address of a
label of `k` words above `k` words exactly, where the shape of each reference is `k` words.
A return with no reference has no type: it has no label to leave to. Control does not go to
the next instruction. -/
def returnOn : (targets : List (List Entry)) → List Entry → Option (Option (List Entry))
  | [], _ => none
  | _ :: _, [] => none
  | _ :: _, .word :: _ => none
  | t :: ts, .ret k :: ψ =>
    if ψ = words k then
      match (t :: ts).all fun t => decide (t = words k) with
      | true => some none
      | false => none
    else none

/-- The type of `DUP(n + 1)`: a copy of the entry `n`. -/
def dupAt (n : Nat) (ψ : List Entry) : Option (Option (List Entry)) :=
  match nth? ψ n with
  | none => none
  | some e => next (e :: ψ)

/-- The type of `SWAP(n + 1)`: the exchange of the first entry with the entry `n + 1`. -/
def swapAt (n : Nat) (ψ : List Entry) : Option (Option (List Entry)) :=
  match swapTop ψ n with
  | none => none
  | some ψ' => some (some ψ')

end Entry

/-- The type of an opcode on a stack shape. `JUMPI` and `JUMPDEST` have no type: a listing has
them in an instruction with a reference to a label and in the binder of a label. -/
def evmPlainPost : Opcode → List Entry → Option (Option (List Entry))
  | .stop, _ => some none
  | .add, ψ => Entry.binary ψ
  | .mul, ψ => Entry.binary ψ
  | .sub, ψ => Entry.binary ψ
  | .div, ψ => Entry.binary ψ
  | .mod, ψ => Entry.binary ψ
  | .lt, ψ => Entry.binary ψ
  | .gt, ψ => Entry.binary ψ
  | .eq, ψ => Entry.binary ψ
  | .iszero, ψ => Entry.unary ψ
  | .callvalue, ψ => Entry.next (.word :: ψ)
  | .calldataload, ψ => Entry.unary ψ
  | .calldatasize, ψ => Entry.next (.word :: ψ)
  | .pop, ψ => Entry.takeAny ψ
  | .mload, ψ => Entry.unary ψ
  | .mstore, ψ => Entry.takeTwo ψ
  | .sload, ψ => Entry.unary ψ
  | .sstore, ψ => Entry.takeTwo ψ
  | .jump, ψ => Entry.jumpOn ψ
  | .jumpi, _ => none
  | .jumpdest, _ => none
  | .push0, ψ => Entry.next (.word :: ψ)
  | .push _ _, ψ => Entry.next (.word :: ψ)
  | .dup n, ψ => Entry.dupAt n.val ψ
  | .swap n, ψ => Entry.swapAt n.val ψ
  | .ret, ψ => Entry.endTwo ψ
  | .revert, ψ => Entry.endTwo ψ

/-- The type of an instruction with a reference to a label of the shape `target`. A jump needs
the shape of the label and does not go to the next instruction. A jump on a flag takes the flag,
needs the shape of the label, and goes on with it. The push of an address needs a label of
words only, and puts the address of a label of this number of words on the stack. -/
def evmJumpPost : EvmJump → List Entry → List Entry → Option (Option (List Entry))
  | .goto, target, ψ => if ψ = target then some none else none
  | .iftrue, target, ψ =>
      match Entry.popWord ψ with
      | none => none
      | some ψ₁ => if ψ₁ = target then some (some ψ₁) else none
  | .pushLabel, target, ψ =>
      if target = Entry.words target.length then Entry.next (.ret target.length :: ψ) else none

/-- The type of a return point with references to labels of the shapes `targets`. The return
point is a `JUMP` to the address on the stack: the shape below the address is the shape of each
label that the `JUMP` can leave to. No other opcode is a return point. -/
def evmRetPost (o : Opcode) (targets : List (List Entry)) (ψ : List Entry) :
    Option (Option (List Entry)) :=
  if o = .jump then Entry.returnOn targets ψ else none

/-- A return with a type has the type of a `JUMP`. -/
theorem Entry.jumpOn_of_returnOn {targets : List (List Entry)} {ψ : List Entry}
    {x : Option (List Entry)} (h : Entry.returnOn targets ψ = some x) :
    Entry.jumpOn ψ = some x := by
  cases targets with
  | nil => cases h
  | cons t ts =>
    cases ψ with
    | nil => cases h
    | cons e ψ =>
      cases e with
      | word => cases h
      | ret k =>
        show (if ψ = Entry.words k then some none else none) = some x
        change (if ψ = Entry.words k then
          (match (t :: ts).all fun t => decide (t = Entry.words k) with
            | true => some none
            | false => none) else none) = some x at h
        by_cases hψ : ψ = Entry.words k
        · rw [if_pos hψ] at h
          rw [if_pos hψ]
          cases hall : (t :: ts).all fun t => decide (t = Entry.words k) with
          | true => rw [hall] at h; exact h
          | false => rw [hall] at h; cases h
        · rw [if_neg hψ] at h
          cases h

/-- A return with a type has a reference. -/
theorem Entry.returnOn_ne_nil {targets : List (List Entry)} {ψ : List Entry}
    {x : Option (List Entry)} (h : Entry.returnOn targets ψ = some x) : targets ≠ [] := by
  cases targets with
  | nil => cases h
  | cons t ts => exact List.cons_ne_nil t ts

/-- A return point with a type is a `JUMP`, with its type as an instruction with no label. -/
theorem evmRetPost_plain {o : Opcode} {targets : List (List Entry)} {ψ : List Entry}
    {x : Option (List Entry)} (h : evmRetPost o targets ψ = some x) :
    evmPlainPost o ψ = some x := by
  unfold evmRetPost at h
  by_cases ho : o = .jump
  · subst ho
    rw [if_pos rfl] at h
    exact Entry.jumpOn_of_returnOn h
  · rw [if_neg ho] at h
    cases h

/-- The size of the machine code of an instruction with a reference to a label: a `PUSH2` and
the opcode of the jump. -/
def EvmJump.size : EvmJump → Nat
  | .goto => 4
  | .iftrue => 4
  | .pushLabel => 3

/-- The `PUSH2` of an address. -/
def pushAddress (a : Nat) : Opcode := .push ⟨1, by decide⟩ a

/-- The machine code of an instruction with a reference to the label at the address `a`. -/
def EvmJump.out : EvmJump → Nat → List Opcode
  | .goto, a => [pushAddress a, .jump]
  | .iftrue, a => [pushAddress a, .jumpi]
  | .pushLabel, a => [pushAddress a]

/-- The EVM opcodes as the instructions of a listing. -/
@[reducible] def evmTarget : Target where
  Entry := Entry
  Plain := Opcode
  Jump := EvmJump
  Out := Opcode
  plainPost := evmPlainPost
  jumpPost := evmJumpPost
  retPost := evmRetPost
  plainSize o := o.size
  jumpSize := EvmJump.size
  labelSize := 1
  plainOut o := [o]
  jumpOut := EvmJump.out
  labelOut := [.jumpdest]

/-- The equality of two entries of a stack shape of `evmTarget` is decidable. -/
instance : DecidableEq evmTarget.Entry := inferInstanceAs (DecidableEq Entry)

/-! ### Listings -/

section Listings

variable {T : Target} {L : Type}

/-- The address of a label is the size of the points before its first binder. -/
theorem labelOffset_binder [DecidableEq L] (ℓ : L) :
    ∀ (base : Nat) (pre post : List (Point T L)), ℓ ∉ binders pre →
      labelOffset ℓ base (pre ++ .label ℓ :: post) = base + listingSize pre
  | base, [], post, _ => by
      simp only [List.nil_append, labelOffset]
      split
      · rfl
      · rename_i h _
        exact absurd rfl h
  | base, .plain p :: pre, post, h => by
      simp only [List.cons_append, labelOffset]
      rw [labelOffset_binder ℓ _ pre post h, Nat.add_assoc]
      rfl
  | base, .jump j ℓ' :: pre, post, h => by
      simp only [List.cons_append, labelOffset]
      rw [labelOffset_binder ℓ _ pre post h, Nat.add_assoc]
      rfl
  | base, .ret p ℓs :: pre, post, h => by
      simp only [List.cons_append, labelOffset]
      rw [labelOffset_binder ℓ _ pre post h, Nat.add_assoc]
      rfl
  | base, .label ℓ' :: pre, post, h => by
      have hne : ℓ' ≠ ℓ := fun he => h (he ▸ List.mem_cons_self ..)
      have hpre : ℓ ∉ binders pre := fun hm => h (List.mem_cons_of_mem _ hm)
      simp only [List.cons_append, labelOffset]
      split
      · rename_i he _
        exact absurd he hne
      · rw [labelOffset_binder ℓ _ pre post hpre, Nat.add_assoc]
        rfl

/-- Each label that the listing `l` binds is at its address in a program with the points `pre`
before `l`: the address of a label is the size of the points before its binder. -/
def LabelsAt (addr : L → Nat) (pre l : List (Point T L)) : Prop :=
  ∀ a ℓ b, l = a ++ .label ℓ :: b → addr ℓ = listingSize (pre ++ a)

/-- A listing binds the label of each of its binders. -/
theorem mem_binders_label (a : List (Point T L)) (ℓ : L) (b : List (Point T L)) :
    ℓ ∈ binders (a ++ .label ℓ :: b) := by
  rw [binders_append]
  exact List.mem_append_right _ (List.mem_cons_self ..)

/-- In a listing that binds no label two times, each label that a part `l` binds is at its
address when its address is the address that `labelOffset` gives in the listing. -/
theorem labelsAt_of_nodup [DecidableEq L] {addr : L → Nat} {pre l post : List (Point T L)}
    (hnodup : (binders (pre ++ l ++ post)).Nodup)
    (haddr : ∀ ℓ ∈ binders l, addr ℓ = labelOffset ℓ 0 (pre ++ l ++ post)) :
    LabelsAt addr pre l := by
  intro a ℓ b hl
  subst hl
  rw [haddr ℓ (mem_binders_label a ℓ b)]
  have hw : pre ++ (a ++ .label ℓ :: b) ++ post = (pre ++ a) ++ .label ℓ :: (b ++ post) := by
    simp only [List.append_assoc, List.cons_append]
  rw [hw] at hnodup ⊢
  rw [binders_append] at hnodup
  have hnot : ℓ ∉ binders (pre ++ a) := fun hin =>
    (List.nodup_append.mp hnodup).2.2 ℓ hin ℓ (List.mem_cons_self ..) rfl
  rw [labelOffset_binder ℓ 0 _ _ hnot, Nat.zero_add]

/-- In a listing that binds no label two times, each label that a part binds is at the address
that `labelOffset` gives in the listing. -/
theorem labelsAt_labelOffset [DecidableEq L] {pre l post : List (Point T L)}
    (hnodup : (binders (pre ++ l ++ post)).Nodup) :
    LabelsAt (fun ℓ => labelOffset ℓ 0 (pre ++ l ++ post)) pre l :=
  labelsAt_of_nodup hnodup fun _ _ => rfl

end Listings

/-! ### The machine code of a listing -/

/-- The size of two programs in sequence is the sum of their sizes. -/
theorem codeSize_append : ∀ (a b : List Opcode), codeSize (a ++ b) = codeSize a + codeSize b
  | [], b => (Nat.zero_add _).symm
  | o :: a, b => by
      show o.size + codeSize (a ++ b) = o.size + codeSize a + codeSize b
      rw [codeSize_append a b, Nat.add_assoc]

/-- An opcode has one byte at least. -/
theorem Opcode.size_pos (o : Opcode) : 0 < o.size := Nat.succ_pos _

/-- The machine code of a code point has the size of the point. -/
theorem codeSize_out {L : Type} (addr : L → Nat) (p : Point evmTarget L) :
    codeSize (p.out addr) = p.size := by
  cases p with
  | plain o => exact Nat.add_zero _
  | label ℓ => rfl
  | jump j ℓ => cases j <;> rfl
  | ret o ℓs => exact Nat.add_zero _

/-- The machine code of a listing has the size of the listing. -/
theorem codeSize_assembleAt {L : Type} (addr : L → Nat) : ∀ (l : List (Point evmTarget L)),
    codeSize (assembleAt addr l) = listingSize l
  | [] => rfl
  | p :: l => by
      show codeSize (p.out addr ++ assembleAt addr l) = p.size + listingSize l
      rw [codeSize_append, codeSize_out, codeSize_assembleAt addr l]

/-- The opcode at a position that is not zero is an opcode of the tail of the program, at the
position less the size of the first opcode. -/
theorem indexAt_cons_pos (o : Opcode) (code : List Opcode) {a : Nat} (h : 0 < a) :
    indexAt (o :: code) a =
      if o.size ≤ a then (indexAt code (a - o.size)).map (· + 1) else none := by
  cases a with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ a => rfl

/-- The position after a part of a program is the position of the first opcode after the
part. -/
theorem indexAt_codeSize : ∀ (c₁ : List Opcode) (o : Opcode) (c₂ : List Opcode),
    indexAt (c₁ ++ o :: c₂) (codeSize c₁) = some c₁.length
  | [], _, _ => rfl
  | o' :: c₁, o, c₂ => by
      have hpos : 0 < o'.size + codeSize c₁ := Nat.lt_of_lt_of_le o'.size_pos (Nat.le_add_right ..)
      show indexAt (o' :: (c₁ ++ o :: c₂)) (o'.size + codeSize c₁) = some (c₁.length + 1)
      rw [indexAt_cons_pos _ _ hpos, if_pos (Nat.le_add_right ..), Nat.add_sub_cancel_left,
        indexAt_codeSize c₁ o c₂]
      rfl

/-- The position of the first byte of an opcode is the position of this opcode: the converse
of `indexAt_spec`. -/
theorem indexAt_offset : ∀ (code : List Opcode) (k : Nat) (o : Opcode),
    nth? code k = some o → indexAt code (offset code k) = some k
  | [], _, _, h => by cases h
  | _ :: _, 0, _, _ => rfl
  | o' :: code, k + 1, o, h => by
      have ih := indexAt_offset code k o h
      have hpos : 0 < o'.size + offset code k :=
        Nat.lt_of_lt_of_le o'.size_pos (Nat.le_add_right ..)
      show indexAt (o' :: code) (o'.size + offset code k) = some (k + 1)
      rw [indexAt_cons_pos _ _ hpos, if_pos (Nat.le_add_right ..), Nat.add_sub_cancel_left, ih]
      rfl

/-- The element after the first part of a list, at the index of the length of the part. -/
theorem nth?_append_length {α : Type} : ∀ (xs : List α) (x : α) (ys : List α),
    nth? (xs ++ x :: ys) xs.length = some x
  | [], _, _ => rfl
  | _ :: xs, x, ys => nth?_append_length xs x ys

/-- The address of the binder of a label is a valid target of a jump: the `JUMPDEST` of the
binder. -/
theorem jumpTarget_label {L : Type} (addr : L → Nat) (pre : List (Point evmTarget L)) (ℓ : L)
    (post : List (Point evmTarget L)) :
    jumpTarget (assembleAt addr (pre ++ .label ℓ :: post)) (listingSize pre) =
      some (assembleAt addr pre).length := by
  have hcode : assembleAt addr (pre ++ .label ℓ :: post) =
      assembleAt addr pre ++ Opcode.jumpdest :: assembleAt addr post := by
    rw [assembleAt_append]
    rfl
  rw [hcode, ← codeSize_assembleAt addr pre]
  unfold jumpTarget
  rw [indexAt_codeSize]
  show (if nth? _ _ = some Opcode.jumpdest then _ else _) = _
  rw [if_pos (nth?_append_length ..)]

end Sonatina
