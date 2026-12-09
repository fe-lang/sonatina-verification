import Sonatina.Signature

/-!
# Listings: code points with labels

A `Target` is the signature of the instructions of a machine code with jumps: the instructions
with no label, the instructions with one reference to a label, their types on the shapes of the
stack, their sizes, and their machine code at the address of the label.

A `Point` is a code point: an instruction with no label, the binder of a label, an instruction
with a reference to a label, or a return point. A return point is an instruction with no label
in its machine code that leaves to an address of the state, with the labels that it can leave
to as its references: its machine code is the machine code of the instruction. A listing is a
list of code points. The address of a label is the size of the code points before its binder
(`labelOffset`), and `assemble` is the machine code of a listing at the addresses of its
labels. The size, the machine code, the binders, and the references of two listings in
sequence are those of the two listings (`listingSize_append`, `assembleAt_append`,
`binders_append`, `references_append`).

`Sonatina.Bytecode` gives the typed form of a listing, with the interfaces of labels of
A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021.
-/

set_option autoImplicit false

namespace Sonatina

/-- The instructions of a machine code with jumps. A stack shape is a list of entries. -/
structure Target where
  /-- The type of an entry of the stack. -/
  Entry : Type
  /-- The instructions with no label. -/
  Plain : Type
  /-- The instructions with one reference to a label. -/
  Jump : Type
  /-- The instructions of the machine code. -/
  Out : Type
  /-- The type of an instruction with no label on a stack shape: `none` when the instruction
  has no type on the shape, `some none` when control does not go to the next instruction, and
  `some (some ψ)` when control goes to the next instruction with the shape `ψ`. -/
  plainPost : Plain → List Entry → Option (Option (List Entry))
  /-- The type of an instruction with a reference to a label of the shape `target`, in the
  form of `plainPost`. -/
  jumpPost : Jump → (target : List Entry) → List Entry → Option (Option (List Entry))
  /-- The type of a return point with references to labels of the shapes `targets`, in the
  form of `plainPost`. -/
  retPost : Plain → (targets : List (List Entry)) → List Entry → Option (Option (List Entry))
  /-- The size of the machine code of an instruction with no label. -/
  plainSize : Plain → Nat
  /-- The size of the machine code of an instruction with a reference to a label. The size
  does not depend on the address of the label. -/
  jumpSize : Jump → Nat
  /-- The size of the machine code of the binder of a label. -/
  labelSize : Nat
  /-- The machine code of an instruction with no label. -/
  plainOut : Plain → List Out
  /-- The machine code of an instruction with a reference to the label at an address. -/
  jumpOut : Jump → Nat → List Out
  /-- The machine code of the binder of a label. -/
  labelOut : List Out

/-- A code point with labels of the type `L`. -/
inductive Point (T : Target) (L : Type) where
  /-- An instruction with no label. -/
  | plain (p : T.Plain)
  /-- The binder of the label `ℓ`. -/
  | label (ℓ : L)
  /-- An instruction with a reference to the label `ℓ`. -/
  | jump (j : T.Jump) (ℓ : L)
  /-- A return point: an instruction with no label in its machine code that leaves to the
  label of one of its references `ℓs`. -/
  | ret (p : T.Plain) (ℓs : List L)

namespace Point

variable {T : Target} {L : Type}

/-- The size of the machine code of a code point. -/
def size : Point T L → Nat
  | .plain p => T.plainSize p
  | .label _ => T.labelSize
  | .jump j _ => T.jumpSize j
  | .ret p _ => T.plainSize p

/-- The machine code of a code point, with the label `ℓ` at the address `addr ℓ`. -/
def out (addr : L → Nat) : Point T L → List T.Out
  | .plain p => T.plainOut p
  | .label _ => T.labelOut
  | .jump j ℓ => T.jumpOut j (addr ℓ)
  | .ret p _ => T.plainOut p

end Point

/-- The size of the machine code of a listing. -/
def listingSize {T : Target} {L : Type} : List (Point T L) → Nat
  | [] => 0
  | p :: ps => p.size + listingSize ps

/-- The machine code of a listing, with the label `ℓ` at the address `addr ℓ`. -/
def assembleAt {T : Target} {L : Type} (addr : L → Nat) : List (Point T L) → List T.Out
  | [] => []
  | p :: ps => p.out addr ++ assembleAt addr ps

/-- The address of the label `ℓ` in a listing at the address `base`: the address of the first
binder of `ℓ`, and the address after the listing when it has no binder of `ℓ`. -/
def labelOffset {T : Target} {L : Type} [DecidableEq L] (ℓ : L) :
    Nat → List (Point T L) → Nat
  | base, [] => base
  | base, .plain p :: ps => labelOffset ℓ (base + T.plainSize p) ps
  | base, .jump j _ :: ps => labelOffset ℓ (base + T.jumpSize j) ps
  | base, .ret p _ :: ps => labelOffset ℓ (base + T.plainSize p) ps
  | base, .label ℓ' :: ps =>
      match decEq ℓ' ℓ with
      | isTrue _ => base
      | isFalse _ => labelOffset ℓ (base + T.labelSize) ps

/-- The labels that a listing binds, in the order of the listing. -/
def binders {T : Target} {L : Type} : List (Point T L) → List L
  | [] => []
  | .plain _ :: ps => binders ps
  | .jump _ _ :: ps => binders ps
  | .ret _ _ :: ps => binders ps
  | .label ℓ :: ps => ℓ :: binders ps

/-- The labels that a listing has a reference to, in the order of the listing. -/
def references {T : Target} {L : Type} : List (Point T L) → List L
  | [] => []
  | .plain _ :: ps => references ps
  | .label _ :: ps => references ps
  | .jump _ ℓ :: ps => ℓ :: references ps
  | .ret _ ℓs :: ps => ℓs ++ references ps

/-- The stack shape after a code point. The shape before the point is `none` when control does
not come from the point before it. The binder of a label takes control from each reference to
the label, with the shape of the label; each other point takes control from the point before
it. A return point has the type of its instruction. -/
def Point.post {T : Target} {L : Type} [DecidableEq T.Entry] (stackOf : L → List T.Entry) :
    Point T L → Option (List T.Entry) → Option (Option (List T.Entry))
  | .plain _, none => none
  | .plain p, some ψ => T.plainPost p ψ
  | .label ℓ, none => some (some (stackOf ℓ))
  | .label ℓ, some ψ =>
      match decEq ψ (stackOf ℓ) with
      | isTrue _ => some (some ψ)
      | isFalse _ => none
  | .jump _ _, none => none
  | .jump j ℓ, some ψ => T.jumpPost j (stackOf ℓ) ψ
  | .ret _ _, none => none
  | .ret p ℓs, some ψ => T.retPost p (ℓs.map stackOf) ψ

/-- The stack shape after a listing from a shape before it, in the form of `Point.post`:
`none` when a code point has no type. -/
def listingPost {T : Target} {L : Type} [DecidableEq T.Entry] (stackOf : L → List T.Entry) :
    List (Point T L) → Option (List T.Entry) → Option (Option (List T.Entry))
  | [], ψ => some ψ
  | p :: ps, ψ =>
      match p.post stackOf ψ with
      | none => none
      | some ψ' => listingPost stackOf ps ψ'

/-- A listing has a type from the shape `ψ₁` to the shape `ψ₂`: each code point has a type,
and control comes to the end of the listing with the shape `ψ₂` or does not come to it. -/
def wellShaped {T : Target} {L : Type} [DecidableEq T.Entry] (stackOf : L → List T.Entry)
    (ψ₁ ψ₂ : List T.Entry) (ps : List (Point T L)) : Bool :=
  match listingPost stackOf ps (some ψ₁) with
  | none => false
  | some none => true
  | some (some ψ) =>
      match decEq ψ ψ₂ with
      | isTrue _ => true
      | isFalse _ => false

/-- The machine code of a listing at the addresses of its labels. -/
def assemble {T : Target} {L : Type} [DecidableEq L] (ps : List (Point T L)) : List T.Out :=
  assembleAt (fun ℓ => labelOffset ℓ 0 ps) ps

/-! ### Two listings in sequence -/

section Sequence

variable {T : Target} {L : Type}

/-- The size of two listings in sequence is the sum of their sizes. -/
theorem listingSize_append : ∀ (a b : List (Point T L)),
    listingSize (a ++ b) = listingSize a + listingSize b
  | [], b => (Nat.zero_add _).symm
  | p :: a, b => by
      show p.size + listingSize (a ++ b) = p.size + listingSize a + listingSize b
      rw [listingSize_append a b, Nat.add_assoc]

/-- The machine code of two listings in sequence is the machine code of the first and the
machine code of the second. -/
theorem assembleAt_append (addr : L → Nat) : ∀ (a b : List (Point T L)),
    assembleAt addr (a ++ b) = assembleAt addr a ++ assembleAt addr b
  | [], _ => rfl
  | p :: a, b => by
      show p.out addr ++ assembleAt addr (a ++ b) = p.out addr ++ assembleAt addr a ++ _
      rw [assembleAt_append addr a b, List.append_assoc]

/-- The binders of two listings in sequence are the binders of the first and the binders of the
second. -/
theorem binders_append : ∀ (a b : List (Point T L)), binders (a ++ b) = binders a ++ binders b
  | [], _ => rfl
  | .plain _ :: a, b => binders_append a b
  | .jump _ _ :: a, b => binders_append a b
  | .ret _ _ :: a, b => binders_append a b
  | .label ℓ :: a, b => congrArg (ℓ :: ·) (binders_append a b)

/-- The references of two listings in sequence are the references of the first and the
references of the second. -/
theorem references_append : ∀ (a b : List (Point T L)),
    references (a ++ b) = references a ++ references b
  | [], _ => rfl
  | .plain _ :: a, b => references_append a b
  | .label _ :: a, b => references_append a b
  | .jump _ ℓ :: a, b => congrArg (ℓ :: ·) (references_append a b)
  | .ret _ ℓs :: a, b => by
      show ℓs ++ references (a ++ b) = ℓs ++ references a ++ references b
      rw [references_append a b, List.append_assoc]

/-- A label of the binders of a listing has a binder in the listing. -/
theorem exists_binder : ∀ {l : List (Point T L)} {ℓ : L}, ℓ ∈ binders l →
    ∃ a b, l = a ++ .label ℓ :: b
  | [], _, h => by cases h
  | .plain o :: l, ℓ, h => by
      obtain ⟨a, b, rfl⟩ := exists_binder (l := l) h
      exact ⟨.plain o :: a, b, rfl⟩
  | .jump j ℓ' :: l, ℓ, h => by
      obtain ⟨a, b, rfl⟩ := exists_binder (l := l) h
      exact ⟨.jump j ℓ' :: a, b, rfl⟩
  | .ret o ℓs :: l, ℓ, h => by
      obtain ⟨a, b, rfl⟩ := exists_binder (l := l) h
      exact ⟨.ret o ℓs :: a, b, rfl⟩
  | .label ℓ' :: l, ℓ, h => by
      rcases List.mem_cons.mp h with h | h
      · subst h
        exact ⟨[], l, rfl⟩
      · obtain ⟨a, b, rfl⟩ := exists_binder h
        exact ⟨.label ℓ' :: a, b, rfl⟩

end Sequence

end Sonatina
