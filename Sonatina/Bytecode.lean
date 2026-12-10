import Sonatina.LabelLink
import Sonatina.LabelRoute
import Sonatina.Listing

/-!
# Typed bytecode with co-contextual labels

The typed form of a listing of a `Target`. A bytecode has a type from a stack shape to a stack
shape, and it is a predicate on label interfaces: its exports are the labels that it binds, and
its imports are the labels that it has a reference to. A composition of two bytecodes has a
witness of the composition of their interfaces, and the witness says which reference has which
binder.

The labels have a type `L`, with the stack shape `stackOf ℓ` of each label `ℓ`. With
`L := List T.Entry` and `stackOf := id` a label is its stack shape and has no name: a label
context is a list of stack shapes. `Bytecode.erase` gives this form of a bytecode with labels of
another type.

## Main definitions

* `Target.PlainTyped`, `Target.JumpTyped`, `Target.RetTyped`: the types of the instructions of
  a target.
* `Own`, `Export`, `Import`: ownership of a label context, and the two modalities from the
  predicates on label contexts to the predicates on interfaces.
* `Instr`, `Code`: the typed instructions, as predicates on label contexts, and the typed code
  points, as predicates on interfaces. A return (`Instr.ret`) is an instruction with no label
  in its machine code, with the labels that it can leave to as its context, and its type has
  the stack shapes of these labels.
* `IStar`: the indexed Kleene star of a relation of predicates over a proof-relevant separation
  algebra, with `IStar.single`, `IStar.append`, and `IStar.map`.
* `Bytecode`: the indexed Kleene star of the code points. `freshLabel` is the binder of a label
  with a reference to it, at the empty interface; `Bytecode.bind` and `Bytecode.jump` are the
  bytecodes of its two parts. `Bytecode.plain`, `Bytecode.ret`, `Bytecode.straight?`,
  `Bytecode.append`, `Bytecode.closedThen`, and `Bytecode.thenClosed` are the other operations.
* `Bytecode.listing`: the listing of a bytecode.
* `Bytecode.ofListing`, `Bytecode.closedOf`: the typed form of a listing, with `Comp.link` at
  each code point, and its closed form.
* `Bytecode.erase`: the bytecode with the stack shapes of the labels as the labels.
* `Bytecode.exportOffsets`, `Bytecode.emit`, `Bytecode.resolve`: the machine code of a
  bytecode. The address of each label goes from its binder to its references along the
  witnesses of the compositions.
* `Bytecode.serialize`: the machine code of a closed bytecode whose labels have one binder
  each, from its form with no names.
* `typedOf`, `assembleTyped`: the closed bytecode with no names of a listing, and its machine
  code.

## Main statements

* `Bytecode.listing_ofListing`, `Bytecode.wellShaped_ofListing`: the bytecode of a listing has
  that listing, and the listing has the type of the bytecode.
* `Bytecode.wellShaped_listing`: the listing of a bytecode has the type of the bytecode when
  each of its code points has a type in the listing.
* `Bytecode.referenceRoute`, `Bytecode.references_closed`: each reference of the listing of a
  bytecode is an import of its interface or the label of a binder of the listing, so a closed
  bytecode binds each of its references.
* `Bytecode.exportOffsets_erase`, `Bytecode.emit_erase`: a bytecode and its form with no names
  have the same machine code.
* `Bytecode.exportOffsets_eq_map`, `Bytecode.emit_eq_assembleAt`: with each binder at its
  address (`BindersAt`, `bindersAt_iff`), the machine code of a bytecode is the machine code of its
  listing. The statement is for each witness of each composition.
* `Bytecode.resolve_eq_assemble`, `Bytecode.serialize_eq_some`, `assembleTyped_eq_some`: the
  machine code of a closed bytecode whose labels have one binder each is `assemble` of its
  listing.

## Implementation notes

`Instr` and `Code` have the label context and the interface as a parameter, with the identities
of `Own`, `Export`, and `Import` as stored evidence, so a definition by cases on them has no
condition on an index. The stack shapes of a binder are stored equations in `Prop`: no
definition transports data along them. `IStar` is a family on its two indices and on the
element of the algebra, and its constructor `cons` has the parts of the separating conjunction
as arguments; `IStar.cons'` and `IStar.uncons` take and give the conjunction.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021: §2 and Fig. 2 for the typing of bytecode with labels,
§4.2 to §4.4 for the predicates and the modalities, §5 and Fig. 5 for the syntax, §6.2 for the
operations on the indexed Kleene star, and §3.3 and §7 for the translation of labels to
addresses.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude

/-! ### Results of `Option.bind` and `Option.map` -/

/-- A `bind` with a result has a first result, and the function gives the result at it. -/
private theorem eq_some_of_bind {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- A `map` with a result has a first result, and the function gives the result at it. -/
private theorem eq_some_of_map {α β : Type} {o : Option α} {f : α → β} {b : β}
    (h : o.map f = some b) : ∃ a, o = some a ∧ f a = b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

/-! ### The types of the instructions -/

/-- The type of an instruction with the result `r` of `Target.plainPost` or `Target.jumpPost`:
no type at `none`, each shape after an instruction that does not continue, and the shape `ψ`
at `some (some ψ)`. -/
def Target.PostIs {Entry : Type} (r : Option (Option (List Entry))) (ψ₂ : List Entry) : Prop :=
  match r with
  | none => False
  | some none => True
  | some (some ψ) => ψ = ψ₂

/-- `T.PlainTyped p ψ₁ ψ₂`: the instruction `p` with no label has a type from the shape `ψ₁`
to the shape `ψ₂`. -/
def Target.PlainTyped (T : Target) (p : T.Plain) (ψ₁ ψ₂ : List T.Entry) : Prop :=
  Target.PostIs (T.plainPost p ψ₁) ψ₂

/-- `T.JumpTyped j target ψ₁ ψ₂`: the instruction `j` with a reference to a label of the shape
`target` has a type from the shape `ψ₁` to the shape `ψ₂`. -/
def Target.JumpTyped (T : Target) (j : T.Jump) (target ψ₁ ψ₂ : List T.Entry) : Prop :=
  Target.PostIs (T.jumpPost j target ψ₁) ψ₂

/-- `T.RetTyped p targets ψ₁ ψ₂`: the return point `p` with references to labels of the shapes
`targets` has a type from the shape `ψ₁` to the shape `ψ₂`. -/
def Target.RetTyped (T : Target) (p : T.Plain) (targets : List (List T.Entry))
    (ψ₁ ψ₂ : List T.Entry) : Prop :=
  Target.PostIs (T.retPost p targets ψ₁) ψ₂

/-- A result with a type is the shape of the type, or the instruction does not continue. -/
theorem Target.PostIs.eq_some {Entry : Type} {r : Option (Option (List Entry))}
    {ψ₂ : List Entry} (h : Target.PostIs r ψ₂) : r = some (some ψ₂) ∨ r = some none := by
  cases r with
  | none => exact False.elim h
  | some r =>
    cases r with
    | none => exact .inr rfl
    | some ψ => exact .inl (congrArg (fun t => some (some t)) (h : ψ = ψ₂))

/-- The shape after an instruction with the result `r`, with the type of the instruction. The
shape after an instruction that does not continue is `next`. -/
def Target.typed? {Entry : Type} (next : Option (List Entry)) :
    (r : Option (Option (List Entry))) → Option { ψ : List Entry // Target.PostIs r ψ }
  | none => none
  | some none =>
    match next with
    | none => none
    | some ψ => some ⟨ψ, trivial⟩
  | some (some ψ) => some ⟨ψ, rfl⟩

/-- The shape of `Target.typed?` is the shape of the result, or the instruction does not
continue and the shape is `next`. -/
theorem Target.typed?_eq_some {Entry : Type} {next : Option (List Entry)}
    {r : Option (Option (List Entry))} {x : { ψ : List Entry // Target.PostIs r ψ }}
    (h : Target.typed? next r = some x) :
    r = some (some x.1) ∨ (r = some none ∧ next = some x.1) := by
  cases r with
  | none => cases h
  | some r =>
    cases r with
    | none =>
      cases next with
      | none => cases h
      | some ψ =>
        cases h
        exact .inr ⟨rfl, rfl⟩
    | some ψ =>
      cases h
      exact .inl rfl

/-! ### Predicates on label contexts and on interfaces -/

section Predicates

variable {L : Type}

/-- Ownership of the label context `xs`: the label contexts identical to `xs`. -/
abbrev Own (xs : List L) : List L → Type :=
  fun ys => ys ≡ xs

/-- `Export P K`: the predicate `P` on label contexts at the exports of the interface `K`,
which has no import. -/
structure Export (P : List L → Type) (K : Intf L) : Type where
  /-- The predicate at the exports. -/
  px : P K.exp
  /-- The interface has no import. -/
  noImp : K.imp ≡ []

/-- `Import P K`: the predicate `P` on label contexts at the imports of the interface `K`,
which has no export. -/
structure Import (P : List L → Type) (K : Intf L) : Type where
  /-- The predicate at the imports. -/
  px : P K.imp
  /-- The interface has no export. -/
  noExp : K.exp ≡ []

/-- `P` at the label context `E`, as the exports of the interface `⟨E, []⟩`. -/
def Export.exports {P : List L → Type} {E : List L} (p : P E) : Export P ⟨E, []⟩ :=
  ⟨p, .refl⟩

/-- `P` at the label context `I`, as the imports of the interface `⟨[], I⟩`. -/
def Import.imports {P : List L → Type} {I : List L} (p : P I) : Import P ⟨[], I⟩ :=
  ⟨p, .refl⟩

/-- `Export` is monotone. -/
def Export.map {P Q : List L → Type} (f : {E : List L} → P E → Q E) {K : Intf L}
    (e : Export P K) : Export Q K :=
  ⟨f e.px, e.noImp⟩

/-- `Import` is monotone. -/
def Import.map {P Q : List L → Type} (f : {I : List L} → P I → Q I) {K : Intf L}
    (i : Import P K) : Import Q K :=
  ⟨f i.px, i.noExp⟩

end Predicates

/-! ### Typed instructions and code points -/

/-- A typed instruction from the shape `ψ₁` to the shape `ψ₂`, as a predicate on label
contexts: the context of an instruction is the list of its references. -/
inductive Instr {L : Type} (T : Target) (stackOf : L → List T.Entry) (ψ₁ ψ₂ : List T.Entry)
    (I : List L) : Type where
  /-- An instruction with no label, at the empty context. -/
  | plain (p : T.Plain) : T.PlainTyped p ψ₁ ψ₂ → Own [] I → Instr T stackOf ψ₁ ψ₂ I
  /-- An instruction with a reference to the label `ℓ`, at the context `[ℓ]`. -/
  | jump (j : T.Jump) (ℓ : L) : T.JumpTyped j (stackOf ℓ) ψ₁ ψ₂ → Own [ℓ] I →
      Instr T stackOf ψ₁ ψ₂ I
  /-- A return: an instruction with no label in its machine code that leaves to the label of
  one of its references `ℓs`, at the context `ℓs`. Its type has the stack shapes of the labels
  of its references. -/
  | ret (p : T.Plain) (ℓs : List L) : T.RetTyped p (ℓs.map stackOf) ψ₁ ψ₂ → Own ℓs I →
      Instr T stackOf ψ₁ ψ₂ I

/-- A typed code point from the shape `ψ₁` to the shape `ψ₂`, as a predicate on interfaces. -/
inductive Code {L : Type} (T : Target) (stackOf : L → List T.Entry) (ψ₁ ψ₂ : List T.Entry)
    (K : Intf L) : Type where
  /-- An instruction: its references are the imports. -/
  | instr : Import (Instr T stackOf ψ₁ ψ₂) K → Code T stackOf ψ₁ ψ₂ K
  /-- The binder of the label `ℓ`, a code point of its own: the label is the export, and the
  shape before the binder and the shape after it are the shape of the label. -/
  | label (ℓ : L) : ψ₁ = stackOf ℓ → ψ₂ = stackOf ℓ → Export (Own [ℓ]) K →
      Code T stackOf ψ₁ ψ₂ K

/-! ### The indexed Kleene star -/

/-- The indexed Kleene star of the relation `R` of predicates over a proof-relevant separation
algebra: a chain of elements of `R` from the index `i` to the index `k`, at a composite of
their parts. -/
inductive IStar {A : Type} [PRSA A] {I : Type} (R : I → I → A → Type) : I → I → A → Type where
  /-- The empty chain, at an element equivalent to the unit. -/
  | nil {i : I} {a : A} : PRSA.Emp a → IStar R i i a
  /-- An element of `R` and a chain, at a composition of their two parts. -/
  | cons {i j k : I} {l r a : A} : R i j l → PRSA.Sep l r a → IStar R j k r → IStar R i k a

namespace IStar

variable {A : Type} [PRSA A] {I : Type} {R : I → I → A → Type}

/-- The chain of the separating conjunction of an element of `R` and a chain. -/
def cons' {i j k : I} {a : A} (s : PRSA.Star (R i j) (IStar R j k) a) : IStar R i k a :=
  .cons s.px s.sep s.qx

/-- A chain is empty, with equal indices at an element equivalent to the unit, or it is the
separating conjunction of an element of `R` and a chain. -/
def uncons : {i k : I} → {a : A} → IStar R i k a →
    ((i ≡ k) × PRSA.Emp a) ⊕ ((j : I) × PRSA.Star (R i j) (IStar R j k) a)
  | _, _, _, .nil e => .inl (.refl, e)
  | _, _, _, .cons x σ b => .inr ⟨_, { px := x, sep := σ, qx := b }⟩

/-- The empty chain at the unit. -/
def empty {i : I} : IStar R i i PRSA.unit :=
  .nil (PRSA.eqvRefl PRSA.unit)

/-- The empty chain at the unit, when the two indices are equal. -/
def empty? [DecidableEq I] (i k : I) : Option (IStar R i k PRSA.unit) :=
  match decEq i k with
  | isTrue h => some (h ▸ empty)
  | isFalse _ => none

/-- The chain of one element of `R`. -/
def single {i j : I} {a : A} (x : R i j a) : IStar R i j a :=
  .cons x (PRSA.idRight a) empty

/-- A chain at an equivalent element of the algebra. -/
def resp : {i k : I} → {a a' : A} → PRSA.Eqv a a' → IStar R i k a → IStar R i k a'
  | _, _, _, _, e, .nil u => .nil (PRSA.eqvTrans (PRSA.eqvSymm e) u)
  | _, _, _, _, e, .cons x σ b => .cons x (PRSA.resp (PRSA.eqvRefl _) (PRSA.eqvRefl _) e σ) b

/-- The chain of two chains at a composition of their parts. The composition is reassociated
at each element of the first chain, and the unit of its end is absorbed. -/
def concat : {i j k : I} → {l r a : A} → IStar R i j l → PRSA.Sep l r a → IStar R j k r →
    IStar R i k a
  | _, _, _, _, _, _, .nil e, σ, b =>
    b.resp (PRSA.idLeftInv (PRSA.resp e (PRSA.eqvRefl _) (PRSA.eqvRefl _) σ))
  | _, _, _, _, _, _, .cons x σ₁ b₁, σ, b =>
    match PRSA.assoc σ₁ σ with
    | ⟨_, τ₁, τ₂⟩ => .cons x τ₁ (concat b₁ τ₂ b)

/-- The chain of the separating conjunction of two chains. -/
def append {i j k : I} {a : A} (s : PRSA.Star (IStar R i j) (IStar R j k) a) : IStar R i k a :=
  concat s.px s.sep s.qx

/-- The image of a chain under a function of the indices and a map of the elements: the same
compositions, with the image of each element. -/
def map {J : Type} {S : J → J → A → Type} (f : I → J)
    (g : {i j : I} → {a : A} → R i j a → S (f i) (f j) a) :
    {i k : I} → {a : A} → IStar R i k a → IStar S (f i) (f k) a
  | _, _, _, .nil e => .nil e
  | _, _, _, .cons x σ b => .cons (g x) σ (map f g b)

end IStar

/-! ### Bytecode -/

/-- Typed bytecode from the shape `ψ₁` to the shape `ψ₂`, as a predicate on interfaces: a
chain of code points. -/
abbrev Bytecode {L : Type} (T : Target) (stackOf : L → List T.Entry) (ψ₁ ψ₂ : List T.Entry) :
    Intf L → Type :=
  IStar (Code T stackOf) ψ₁ ψ₂

/-- The composition of the binder of a label and a reference to it: the export binds the
import, and it does not stay. -/
def Comp.fresh {L : Type} (ℓ : L) : Comp ⟨[ℓ], []⟩ ⟨[], [ℓ]⟩ ⟨[], []⟩ :=
  { b₁ := { imp := Split.idLeft [ℓ], exp := Cover.idLeft [ℓ] }
    b₂ := { imp := .nil, exp := .nil }
    exp := .nil
    imp := .nil }

/-- The binder of a label and a reference to it, at the empty interface. -/
def freshLabel {L : Type} (ℓ : L) :
    PRSA.Star (Export (Own [ℓ])) (Import (Own [ℓ])) (⟨[], []⟩ : Intf L) :=
  { px := Export.exports .refl, sep := Comp.fresh ℓ, qx := Import.imports .refl }

section Syntax

variable {L : Type} {T : Target} {stackOf : L → List T.Entry} {ψ₁ ψ₂ : List T.Entry}

namespace Bytecode

/-- The bytecode of one instruction. -/
def instr {K : Intf L} (i : Import (Instr T stackOf ψ₁ ψ₂) K) : Bytecode T stackOf ψ₁ ψ₂ K :=
  IStar.single (.instr i)

/-- The bytecode of the binder of the label `ℓ`. -/
def bind {ℓ : L} {K : Intf L} (e : Export (Own [ℓ]) K) :
    Bytecode T stackOf (stackOf ℓ) (stackOf ℓ) K :=
  IStar.single (.label ℓ rfl rfl e)

/-- The bytecode of one instruction with no label, at the empty interface. -/
def plain (p : T.Plain) (h : T.PlainTyped p ψ₁ ψ₂) : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩ :=
  instr (Import.imports (.plain p h .refl))

/-- The bytecode of one instruction with a reference to the label `ℓ`. -/
def jump (j : T.Jump) {ℓ : L} (h : T.JumpTyped j (stackOf ℓ) ψ₁ ψ₂) {K : Intf L}
    (r : Import (Own [ℓ]) K) : Bytecode T stackOf ψ₁ ψ₂ K :=
  instr (r.map (Instr.jump j ℓ h))

/-- The bytecode of one return with the references `ℓs`. -/
def ret (p : T.Plain) {ℓs : List L} (h : T.RetTyped p (ℓs.map stackOf) ψ₁ ψ₂) {K : Intf L}
    (r : Import (Own ℓs) K) : Bytecode T stackOf ψ₁ ψ₂ K :=
  instr (r.map (Instr.ret p ℓs h))

/-- The bytecode of the separating conjunction of two bytecodes. -/
abbrev append {ψ : List T.Entry} {K : Intf L}
    (s : PRSA.Star (Bytecode T stackOf ψ₁ ψ) (Bytecode T stackOf ψ ψ₂) K) :
    Bytecode T stackOf ψ₁ ψ₂ K :=
  IStar.append s

/-- A closed bytecode and then a bytecode, at the interface of the second one: the
composition is the left unit law. -/
def closedThen {ψ : List T.Entry} {K : Intf L} (c : Bytecode T stackOf ψ₁ ψ ⟨[], []⟩)
    (b : Bytecode T stackOf ψ ψ₂ K) : Bytecode T stackOf ψ₁ ψ₂ K :=
  IStar.concat c (PRSA.idLeft K) b

/-- A bytecode and then a closed bytecode, at the interface of the first one: the composition
is the right unit law. -/
def thenClosed {ψ : List T.Entry} {K : Intf L} (b : Bytecode T stackOf ψ₁ ψ K)
    (c : Bytecode T stackOf ψ ψ₂ ⟨[], []⟩) : Bytecode T stackOf ψ₁ ψ₂ K :=
  IStar.concat b (PRSA.idRight K) c

end Bytecode

/-! ### The listing of a bytecode -/

/-- The code point of a typed instruction. -/
def Instr.point {I : List L} : Instr T stackOf ψ₁ ψ₂ I → Point T L
  | .plain p _ _ => .plain p
  | .jump j ℓ _ _ => .jump j ℓ
  | .ret p ℓs _ _ => .ret p ℓs

/-- The code point of a typed code point. -/
def Code.point {K : Intf L} : Code T stackOf ψ₁ ψ₂ K → Point T L
  | .instr i => i.px.point
  | .label ℓ _ _ _ => .label ℓ

/-- The listing of a bytecode: its code points with no type and no witness. -/
def Bytecode.listing : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} → Bytecode T stackOf ψ₁ ψ₂ K →
    List (Point T L)
  | _, _, _, .nil _ => []
  | _, _, _, .cons c _ b => c.point :: Bytecode.listing b

namespace Bytecode

/-- The listing of the empty bytecode. -/
theorem listing_nil {ψ : List T.Entry} {K : Intf L} (e : PRSA.Emp K) :
    Bytecode.listing (IStar.nil e : Bytecode T stackOf ψ ψ K) = [] :=
  rfl

/-- The listing of the bytecode of one code point. -/
theorem listing_single {K : Intf L} (c : Code T stackOf ψ₁ ψ₂ K) :
    Bytecode.listing (IStar.single c) = [c.point] :=
  rfl

/-- The listing of the bytecode of a binder. -/
theorem listing_bind {ℓ : L} {K : Intf L} (e : Export (Own [ℓ]) K) :
    (Bytecode.bind e : Bytecode T stackOf (stackOf ℓ) (stackOf ℓ) K).listing = [.label ℓ] :=
  rfl

/-- The listing of the bytecode of an instruction with no label. -/
theorem listing_plain (p : T.Plain) (h : T.PlainTyped p ψ₁ ψ₂) :
    (Bytecode.plain p h : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩).listing = [.plain p] :=
  rfl

/-- The listing of the bytecode of an instruction with a reference. -/
theorem listing_jump (j : T.Jump) {ℓ : L} (h : T.JumpTyped j (stackOf ℓ) ψ₁ ψ₂) {K : Intf L}
    (r : Import (Own [ℓ]) K) : (Bytecode.jump j h r).listing = [.jump j ℓ] :=
  rfl

/-- The listing of the bytecode of a return. -/
theorem listing_ret (p : T.Plain) {ℓs : List L} (h : T.RetTyped p (ℓs.map stackOf) ψ₁ ψ₂)
    {K : Intf L}
    (r : Import (Own ℓs) K) :
    (Bytecode.ret p h r : Bytecode T stackOf ψ₁ ψ₂ K).listing = [.ret p ℓs] :=
  rfl

/-- The listing of a bytecode at an equivalent interface. -/
theorem listing_resp {K K' : Intf L} (e : Intf.Eqv K K') (b : Bytecode T stackOf ψ₁ ψ₂ K) :
    Bytecode.listing (IStar.resp e b) = b.listing := by
  cases b <;> rfl

/-- The listing of the bytecode of two bytecodes at a composition of their interfaces. -/
theorem listing_concat : {ψ₁ ψ ψ₂ : List T.Entry} → {K₁ K₂ K : Intf L} →
    (b₁ : Bytecode T stackOf ψ₁ ψ K₁) → (σ : Comp K₁ K₂ K) →
    (b₂ : Bytecode T stackOf ψ ψ₂ K₂) →
    Bytecode.listing (IStar.concat b₁ σ b₂) = b₁.listing ++ b₂.listing
  | _, _, _, _, _, _, .nil _, _, b₂ => listing_resp _ b₂
  | _, _, _, _, _, _, .cons c σ₁ b₁, σ, b₂ =>
    congrArg (c.point :: ·) (listing_concat b₁ (Comp.assoc σ₁ σ).2.2 b₂)

/-- The listing of the bytecode of the separating conjunction of two bytecodes. -/
theorem listing_append {ψ : List T.Entry} {K : Intf L}
    (s : PRSA.Star (Bytecode T stackOf ψ₁ ψ) (Bytecode T stackOf ψ ψ₂) K) :
    (Bytecode.append s).listing = s.px.listing ++ s.qx.listing :=
  listing_concat s.px s.sep s.qx

/-- The listing of a closed bytecode and then a bytecode. -/
theorem listing_closedThen {ψ : List T.Entry} {K : Intf L}
    (c : Bytecode T stackOf ψ₁ ψ ⟨[], []⟩) (b : Bytecode T stackOf ψ ψ₂ K) :
    (c.closedThen b).listing = c.listing ++ b.listing :=
  listing_concat c _ b

/-- The listing of a bytecode and then a closed bytecode. -/
theorem listing_thenClosed {ψ : List T.Entry} {K : Intf L} (b : Bytecode T stackOf ψ₁ ψ K)
    (c : Bytecode T stackOf ψ ψ₂ ⟨[], []⟩) :
    (b.thenClosed c).listing = b.listing ++ c.listing :=
  listing_concat b _ c

/-- The listing of the empty bytecode at two equal shapes. -/
theorem listing_empty? [DecidableEq T.Entry] {b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩}
    (h : IStar.empty? ψ₁ ψ₂ = some b) : b.listing = [] := by
  unfold IStar.empty? at h
  split at h
  · next e _ =>
    subst e
    cases h
    rfl
  · cases h

end Bytecode

/-! ### The binders and the references of a bytecode -/

/-- A position of a label of the binders of a listing, in the binders of the listing after one
more code point. -/
def Point.binderAfter : (p : Point T L) → (rest : List (Point T L)) → {ℓ : L} →
    Elem ℓ (binders rest) → Elem ℓ (binders (p :: rest))
  | .plain _, _, _, e => e
  | .jump _ _, _, _, e => e
  | .ret _ _, _, _, e => e
  | .label _, _, _, e => .there e

/-- A reference of the code point of an instruction is a label of its context, or a reference
of the rest of the listing. -/
def Instr.referenceAt {I : List L} : (i : Instr T stackOf ψ₁ ψ₂ I) →
    (rest : List (Point T L)) → {ℓ : L} → Elem ℓ (references (i.point :: rest)) →
      Elem ℓ I ⊕ Elem ℓ (references rest)
  | .plain _ _ _, _, _, e => .inr e
  | .jump _ ℓ' _ own, _, _, e =>
    match e.uncons with
    | .inl same =>
      .inl (Identity.transport (fun t => Elem t I) same.symm
        (Identity.transport (Elem ℓ') own.symm .here))
    | .inr e' => .inr e'
  | .ret _ ℓs _ own, _, ℓ, e =>
    match Elem.split ℓs e with
    | .inl found => .inl (Identity.transport (Elem ℓ) own.symm found.1)
    | .inr found => .inr found.1

/-- A reference of the code point of a typed code point is an import of its interface, or a
reference of the rest of the listing. -/
def Code.referenceAt {K : Intf L} : (c : Code T stackOf ψ₁ ψ₂ K) → (rest : List (Point T L)) →
    {ℓ : L} → Elem ℓ (references (c.point :: rest)) → Elem ℓ K.imp ⊕ Elem ℓ (references rest)
  | .instr i, rest, _, e => i.px.referenceAt rest e
  | .label _ _ _ _, _, _, e => .inr e

/-- An export of the interface of a typed code point is the label of its binder. -/
def Code.binderAt {K : Intf L} : (c : Code T stackOf ψ₁ ψ₂ K) → (rest : List (Point T L)) →
    {ℓ : L} → Elem ℓ K.exp → Elem ℓ (binders (c.point :: rest))
  | .instr i, _, ℓ, e => (Identity.transport (Elem ℓ) i.noExp e).ofNil
  | .label ℓ' _ _ ex, rest, ℓ, e =>
    Identity.transport (fun t => Elem t (ℓ' :: binders rest))
      (singleElem (Identity.transport (Elem ℓ) ex.px e)).symm .here

namespace Bytecode

/-- An export of the interface of a bytecode is the label of a binder of its listing. -/
def binderOf : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} → (b : Bytecode T stackOf ψ₁ ψ₂ K) →
    {ℓ : L} → Elem ℓ K.exp → Elem ℓ (binders b.listing)
  | _, _, _, .nil e, _, p => (Perm.noElem e.exp p).elim
  | _, _, _, .cons c σ b, _, p =>
    match σ.entry p with
    | .inl here => c.binderAt (Bytecode.listing b) here
    | .inr later => c.point.binderAfter (Bytecode.listing b) (binderOf b later)

/-- The route of a reference of the listing of a bytecode along the compositions of the
interfaces: an import of the interface of the bytecode, or the label of a binder of the
listing. -/
def referenceRoute : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} →
    (b : Bytecode T stackOf ψ₁ ψ₂ K) → {ℓ : L} → Elem ℓ (references b.listing) →
      Elem ℓ K.imp ⊕ Elem ℓ (binders b.listing)
  | _, _, _, .nil _, _, p => p.ofNil
  | _, _, _, .cons c σ b, _, p =>
    match c.referenceAt (Bytecode.listing b) p with
    | .inl here =>
      match σ.exitLeft here with
      | .inl out => .inl out
      | .inr bound => .inr (c.point.binderAfter (Bytecode.listing b) (binderOf b bound))
    | .inr later =>
      match referenceRoute b later with
      | .inl open' =>
        match σ.exitRight open' with
        | .inl out => .inl out
        | .inr bound => .inr (c.binderAt (Bytecode.listing b) bound)
      | .inr bound => .inr (c.point.binderAfter (Bytecode.listing b) bound)

/-- A member of a list has a position. -/
theorem _root_.Sonatina.elem_of_mem {α : Type} {x : α} :
    ∀ {xs : List α}, x ∈ xs → Nonempty (Elem x xs)
  | _ :: _, .head _ => ⟨.here⟩
  | _ :: _, .tail _ h => (Sonatina.elem_of_mem h).elim fun e => ⟨.there e⟩

/-- Each reference of the listing of a bytecode is an import of its interface or the label of
a binder of the listing. -/
theorem mem_references {K : Intf L} (b : Bytecode T stackOf ψ₁ ψ₂ K) {ℓ : L}
    (h : ℓ ∈ references b.listing) : ℓ ∈ K.imp ∨ ℓ ∈ binders b.listing := by
  obtain ⟨e⟩ := elem_of_mem h
  cases referenceRoute b e with
  | inl out => exact .inl out.toMem
  | inr bound => exact .inr bound.toMem

/-- A closed bytecode binds each of its references: each reference of its listing is the label
of a binder of the listing. -/
theorem references_closed {K : Intf L} (b : Bytecode T stackOf ψ₁ ψ₂ K) (closed : K.imp = [])
    {ℓ : L} (h : ℓ ∈ references b.listing) : ℓ ∈ binders b.listing := by
  cases mem_references b h with
  | inl out => rw [closed] at out; cases out
  | inr bound => exact bound

end Bytecode

/-! ### The type of the listing of a bytecode -/

/-- The decision of the equality of an element with itself. -/
private theorem decEq_self {α : Type} [DecidableEq α] (a : α) :
    decEq a a = isTrue rfl := by
  cases decEq a a with
  | isTrue _ => rfl
  | isFalse h => exact (h rfl).elim

section Shape

variable [DecidableEq T.Entry]

/-- The shape after the binder of a label, from the shape of the label. -/
theorem Point.post_label (ℓ : L) :
    (Point.label ℓ : Point T L).post stackOf (some (stackOf ℓ)) = some (some (stackOf ℓ)) := by
  dsimp only [Point.post]
  rw [decEq_self]

/-- The shape after the code point of a typed code point, from the shape before it: the shape
of its type, or control does not go to the next code point. -/
theorem Code.post_point {K : Intf L} (c : Code T stackOf ψ₁ ψ₂ K) :
    c.point.post stackOf (some ψ₁) = some (some ψ₂) ∨
      c.point.post stackOf (some ψ₁) = some none := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px with
    | plain p h _ => exact Target.PostIs.eq_some h
    | jump j ℓ h _ => exact Target.PostIs.eq_some h
    | ret p ℓs h _ => exact Target.PostIs.eq_some h
  | label ℓ h₁ h₂ _ =>
    refine .inl ?_
    show (Point.label ℓ : Point T L).post stackOf (some ψ₁) = some (some ψ₂)
    subst h₁ h₂
    exact Point.post_label ℓ

/-- The shape after the code point of a typed code point when control does not come from the
point before it: the code point has no type, or it is a binder with the shape of the type. -/
theorem Code.post_point_none {K : Intf L} (c : Code T stackOf ψ₁ ψ₂ K) :
    c.point.post stackOf none = none ∨ c.point.post stackOf none = some (some ψ₂) := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px <;> exact .inl rfl
  | label ℓ h₁ h₂ _ =>
    refine .inr ?_
    show (Point.label ℓ : Point T L).post stackOf none = some (some ψ₂)
    subst h₂
    rfl

/-- The shape after the listing of a bytecode is the shape of its type, or control does not
come to the end, from the shape of the type and from no shape. -/
theorem Bytecode.listingPost_listing : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} →
    (b : Bytecode T stackOf ψ₁ ψ₂ K) →
    (∀ r, listingPost stackOf b.listing (some ψ₁) = some r → r = none ∨ r = some ψ₂) ∧
      (∀ r, listingPost stackOf b.listing none = some r → r = none ∨ r = some ψ₂)
  | _, _, _, .nil _ =>
    ⟨fun _ h => .inr (Option.some.inj h).symm, fun _ h => .inl (Option.some.inj h).symm⟩
  | _, _, _, .cons c _ b => by
    have ih := Bytecode.listingPost_listing b
    constructor
    · intro r h
      have h : (match c.point.post stackOf (some _) with
        | none => none
        | some ψ' => listingPost stackOf (Bytecode.listing b) ψ') = some r := h
      rcases Code.post_point c with hc | hc
      · rw [hc] at h
        exact ih.1 r h
      · rw [hc] at h
        exact ih.2 r h
    · intro r h
      have h : (match c.point.post stackOf none with
        | none => none
        | some ψ' => listingPost stackOf (Bytecode.listing b) ψ') = some r := h
      rcases Code.post_point_none c with hc | hc
      · rw [hc] at h
        cases h
      · rw [hc] at h
        exact ih.1 r h

/-- The listing of a bytecode has the type of the bytecode when each of its code points has a
type in the listing. A code point of a bytecode has no type in the listing only when it is an
instruction after an instruction that does not continue. -/
theorem Bytecode.wellShaped_listing {K : Intf L} (b : Bytecode T stackOf ψ₁ ψ₂ K)
    (h : (listingPost stackOf b.listing (some ψ₁)).isSome = true) :
    wellShaped stackOf ψ₁ ψ₂ b.listing = true := by
  unfold wellShaped
  cases hp : listingPost stackOf b.listing (some ψ₁) with
  | none =>
    rw [hp] at h
    cases h
  | some r =>
    cases r with
    | none => rfl
    | some ψ =>
      rcases (Bytecode.listingPost_listing b).1 _ hp with hr | hr
      · cases hr
      · cases hr
        dsimp only
        rw [decEq_self]

end Shape

/-! ### The typed form of a listing -/

/-- The interface of a code point: a binder exports its label, an instruction with a reference
imports its label, and a return imports its references. -/
def Point.intf : Point T L → Intf L
  | .plain _ => ⟨[], []⟩
  | .label ℓ => ⟨[ℓ], []⟩
  | .jump _ ℓ => ⟨[], [ℓ]⟩
  | .ret _ ℓs => ⟨[], ℓs⟩

/-- The shape at the start of a listing when control does not come from the code point before
it: the shape of the label of a binder, and the shape `ψ₂` at the end. An instruction has no
such shape. -/
def listingEntry (stackOf : L → List T.Entry) (ψ₂ : List T.Entry) :
    List (Point T L) → Option (List T.Entry)
  | [] => some ψ₂
  | .plain _ :: _ => none
  | .label ℓ :: _ => some (stackOf ℓ)
  | .jump _ _ :: _ => none
  | .ret _ _ :: _ => none

namespace Bytecode

/-- The bytecode of a pair with the empty interface. -/
def closed? : (r : (K : Intf L) × Bytecode T stackOf ψ₁ ψ₂ K) →
    Option (Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩)
  | ⟨⟨[], []⟩, b⟩ => some b
  | ⟨⟨[], _ :: _⟩, _⟩ => none
  | ⟨⟨_ :: _, _⟩, _⟩ => none

/-- A pair with a closed form has the empty interface and that bytecode. -/
theorem closed?_eq_some {r : (K : Intf L) × Bytecode T stackOf ψ₁ ψ₂ K}
    {b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩} (h : closed? r = some b) : r = ⟨⟨[], []⟩, b⟩ := by
  obtain ⟨⟨E, I⟩, b'⟩ := r
  cases E with
  | nil =>
    cases I with
    | nil =>
      cases h
      rfl
    | cons _ _ => cases h
  | cons _ _ => cases h

end Bytecode

section OfListing

variable [DecidableEq T.Entry]

/-- The typed code point of a code point from the shape `ψ₁`, with the shape after it. The
shape after an instruction that does not continue is `next`. -/
def Code.ofPoint (stackOf : L → List T.Entry) (next : Option (List T.Entry))
    (ψ₁ : List T.Entry) :
    (p : Point T L) → Option ((ψ : List T.Entry) × Code T stackOf ψ₁ ψ p.intf)
  | .plain p =>
    (Target.typed? next (T.plainPost p ψ₁)).map fun x =>
      ⟨x.1, .instr (Import.imports (.plain p x.2 .refl))⟩
  | .label ℓ =>
    match decEq ψ₁ (stackOf ℓ) with
    | isTrue h => some ⟨stackOf ℓ, .label ℓ h rfl (Export.exports .refl)⟩
    | isFalse _ => none
  | .jump j ℓ =>
    (Target.typed? next (T.jumpPost j (stackOf ℓ) ψ₁)).map fun x =>
      ⟨x.1, .instr (Import.imports (.jump j ℓ x.2 .refl))⟩
  | .ret p ℓs =>
    (Target.typed? next (T.retPost p (ℓs.map stackOf) ψ₁)).map fun x =>
      ⟨x.1, .instr (Import.imports (.ret p ℓs x.2 .refl))⟩

/-- The code point of the typed code point of a code point. -/
theorem Code.point_ofPoint {next : Option (List T.Entry)} {p : Point T L}
    {r : (ψ : List T.Entry) × Code T stackOf ψ₁ ψ p.intf}
    (h : Code.ofPoint stackOf next ψ₁ p = some r) : r.2.point = p := by
  cases p with
  | plain p =>
    obtain ⟨x, _, h⟩ := eq_some_of_map h
    subst h
    rfl
  | label ℓ =>
    dsimp only [Code.ofPoint] at h
    split at h
    · cases h
      rfl
    · cases h
  | jump j ℓ =>
    obtain ⟨x, _, h⟩ := eq_some_of_map h
    subst h
    rfl
  | ret p ℓs =>
    obtain ⟨x, _, h⟩ := eq_some_of_map h
    subst h
    rfl

/-- The shape of the typed code point of a code point is the shape after the code point in
the listing, or control does not go to the next code point and the shape is `next`. -/
theorem Code.post_ofPoint {next : Option (List T.Entry)} {p : Point T L}
    {r : (ψ : List T.Entry) × Code T stackOf ψ₁ ψ p.intf}
    (h : Code.ofPoint stackOf next ψ₁ p = some r) :
    p.post stackOf (some ψ₁) = some (some r.1) ∨
      (p.post stackOf (some ψ₁) = some none ∧ next = some r.1) := by
  cases p with
  | plain p =>
    obtain ⟨x, hx, h⟩ := eq_some_of_map h
    subst h
    exact Target.typed?_eq_some hx
  | label ℓ =>
    dsimp only [Code.ofPoint] at h
    split at h
    · next e _ =>
      cases h
      subst e
      exact .inl (Point.post_label ℓ)
    · cases h
  | jump j ℓ =>
    obtain ⟨x, hx, h⟩ := eq_some_of_map h
    subst h
    exact Target.typed?_eq_some hx
  | ret p ℓs =>
    obtain ⟨x, hx, h⟩ := eq_some_of_map h
    subst h
    exact Target.typed?_eq_some hx

/-- A listing with a shape at its start from no shape has a type from no shape when it has a
type from that shape. -/
theorem listingPost_entry {ψ : List T.Entry} :
    ∀ {ps : List (Point T L)}, listingEntry stackOf ψ₂ ps = some ψ →
      (listingPost stackOf ps (some ψ)).isSome = true →
      (listingPost stackOf ps none).isSome = true
  | [], _, _ => rfl
  | .plain _ :: _, h, _ => by cases h
  | .jump _ _ :: _, h, _ => by cases h
  | .ret _ _ :: _, h, _ => by cases h
  | .label ℓ :: ps, h, hs => by
    cases h
    have hs : (match (Point.label ℓ : Point T L).post stackOf (some (stackOf ℓ)) with
      | none => none
      | some ψ' => listingPost stackOf ps ψ').isSome = true := hs
    rw [Point.post_label] at hs
    exact hs

namespace Bytecode

/-- Straight-line code: the bytecode of a list of instructions with no label, with the unit
law at each composition. -/
def straight? : (ψ₁ ψ₂ : List T.Entry) → (ops : List T.Plain) →
    Option (Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩)
  | ψ₁, ψ₂, [] => IStar.empty? ψ₁ ψ₂
  | ψ₁, ψ₂, p :: ops =>
    (Target.typed? (listingEntry stackOf ψ₂ (ops.map .plain)) (T.plainPost p ψ₁)).bind fun x =>
      (straight? x.1 ψ₂ ops).map fun b =>
        .cons (.instr (Import.imports (.plain p x.2 .refl))) (PRSA.idLeft PRSA.unit) b

/-- The listing of straight-line code is the list of its instructions. -/
theorem listing_straight? :
    ∀ (ops : List T.Plain) (ψ₁ ψ₂ : List T.Entry) (b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩),
      straight? ψ₁ ψ₂ ops = some b → b.listing = ops.map .plain
  | [], _, _, _, h => listing_empty? h
  | p :: ops, _, ψ₂, _, h => by
    obtain ⟨x, _, h⟩ := eq_some_of_bind h
    obtain ⟨b, hb, h⟩ := eq_some_of_map h
    subst h
    exact congrArg (Point.plain p :: ·) (listing_straight? ops x.1 ψ₂ b hb)

end Bytecode

variable [DecidableEq L]

namespace Bytecode

/-- The typed form of a listing from the shape `ψ₁`, after code points with the references
`seen`. The code point at the head is composed with the bytecode of the rest by `Comp.link`:
an export stays when a label of `seen` is its name, and it is hidden when the composition
binds an import to it and no earlier reference has its name. -/
def ofListingFrom (stackOf : L → List T.Entry) (ψ₂ : List T.Entry) :
    (seen : List L) → (ps : List (Point T L)) → (ψ₁ : List T.Entry) →
    Option ((K : Intf L) × Bytecode T stackOf ψ₁ ψ₂ K)
  | _, [], ψ₁ => (IStar.empty? ψ₁ ψ₂).map fun b => ⟨⟨[], []⟩, b⟩
  | seen, p :: ps, ψ₁ =>
    (Code.ofPoint stackOf (listingEntry stackOf ψ₂ ps) ψ₁ p).bind fun c =>
      (ofListingFrom stackOf ψ₂ (p.intf.imp ++ seen) ps c.1).bind fun b =>
        (Comp.link (fun ℓ => seen.contains ℓ) p.intf b.1).map fun σ =>
          ⟨σ.1, .cons c.2 σ.2 b.2⟩

/-- The typed form of a listing from the shape `ψ₁` to the shape `ψ₂`, with its interface.
There is no typed form when a code point has no type, when control comes to the end with a
shape other than `ψ₂`, or when a composition of interfaces has no witness. -/
def ofListing (stackOf : L → List T.Entry) (ψ₁ ψ₂ : List T.Entry) (ps : List (Point T L)) :
    Option ((K : Intf L) × Bytecode T stackOf ψ₁ ψ₂ K) :=
  ofListingFrom stackOf ψ₂ [] ps ψ₁

/-- The closed typed form of a listing: the typed form when its interface is empty. -/
def closedOf (stackOf : L → List T.Entry) (ψ₁ ψ₂ : List T.Entry) (ps : List (Point T L)) :
    Option (Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩) :=
  (ofListing stackOf ψ₁ ψ₂ ps).bind closed?

/-- The typed form of a listing has that listing. -/
theorem listing_ofListingFrom (ψ₂ : List T.Entry) :
    ∀ (ps : List (Point T L)) (seen : List L) (ψ₁ : List T.Entry)
      (r : (K : Intf L) × Bytecode T stackOf ψ₁ ψ₂ K),
      ofListingFrom stackOf ψ₂ seen ps ψ₁ = some r → Bytecode.listing r.2 = ps
  | [], _, _, _, h => by
    obtain ⟨b, hb, h⟩ := eq_some_of_map h
    subst h
    exact listing_empty? hb
  | p :: ps, seen, _, _, h => by
    obtain ⟨c, hc, h⟩ := eq_some_of_bind h
    obtain ⟨b, hb, h⟩ := eq_some_of_bind h
    obtain ⟨σ, _, h⟩ := eq_some_of_map h
    subst h
    show c.2.point :: Bytecode.listing b.2 = p :: ps
    rw [Code.point_ofPoint hc, listing_ofListingFrom ψ₂ ps _ _ b hb]

/-- Each code point of a listing with a typed form has a type in the listing. -/
theorem listingPost_ofListingFrom (ψ₂ : List T.Entry) :
    ∀ (ps : List (Point T L)) (seen : List L) (ψ₁ : List T.Entry)
      (r : (K : Intf L) × Bytecode T stackOf ψ₁ ψ₂ K),
      ofListingFrom stackOf ψ₂ seen ps ψ₁ = some r →
      (listingPost stackOf ps (some ψ₁)).isSome = true
  | [], _, _, _, _ => rfl
  | p :: ps, seen, ψ₁, _, h => by
    obtain ⟨c, hc, h⟩ := eq_some_of_bind h
    obtain ⟨b, hb, _⟩ := eq_some_of_bind h
    have ih := listingPost_ofListingFrom ψ₂ ps _ _ b hb
    show (match p.post stackOf (some ψ₁) with
      | none => none
      | some ψ' => listingPost stackOf ps ψ').isSome = true
    rcases Code.post_ofPoint hc with hp | ⟨hp, hn⟩
    · rw [hp]
      exact ih
    · rw [hp]
      exact listingPost_entry hn ih

/-- The typed form of a listing has that listing. -/
theorem listing_ofListing {ps : List (Point T L)} {K : Intf L}
    {b : Bytecode T stackOf ψ₁ ψ₂ K} (h : ofListing stackOf ψ₁ ψ₂ ps = some ⟨K, b⟩) :
    b.listing = ps :=
  listing_ofListingFrom ψ₂ ps [] ψ₁ ⟨K, b⟩ h

/-- A listing with a typed form from the shape `ψ₁` to the shape `ψ₂` has that type. -/
theorem wellShaped_ofListing {ps : List (Point T L)} {K : Intf L}
    {b : Bytecode T stackOf ψ₁ ψ₂ K} (h : ofListing stackOf ψ₁ ψ₂ ps = some ⟨K, b⟩) :
    wellShaped stackOf ψ₁ ψ₂ ps = true := by
  have hl := listing_ofListing h
  have hs := listingPost_ofListingFrom ψ₂ ps [] ψ₁ ⟨K, b⟩ h
  rw [← hl] at hs ⊢
  exact wellShaped_listing b hs

/-- The typed form of a listing with a closed typed form. -/
theorem ofListing_of_closedOf {ps : List (Point T L)} {b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩}
    (h : closedOf stackOf ψ₁ ψ₂ ps = some b) :
    ofListing stackOf ψ₁ ψ₂ ps = some ⟨⟨[], []⟩, b⟩ := by
  obtain ⟨r, hr, h⟩ := eq_some_of_bind h
  rw [hr, closed?_eq_some h]

/-- The closed typed form of a listing has that listing. -/
theorem listing_closedOf {ps : List (Point T L)} {b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩}
    (h : closedOf stackOf ψ₁ ψ₂ ps = some b) : b.listing = ps :=
  listing_ofListing (ofListing_of_closedOf h)

/-- A listing with a closed typed form from the shape `ψ₁` to the shape `ψ₂` has that
type. -/
theorem wellShaped_closedOf {ps : List (Point T L)} {b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩}
    (h : closedOf stackOf ψ₁ ψ₂ ps = some b) : wellShaped stackOf ψ₁ ψ₂ ps = true :=
  wellShaped_ofListing (ofListing_of_closedOf h)

end Bytecode

end OfListing

/-! ### The bytecode with no names -/

/-- The image of a permutation under a function of the elements. -/
def Perm.map {α β : Type} (f : α → β) : {xs ys : List α} → Perm xs ys →
    Perm (xs.map f) (ys.map f)
  | _, _, .nil => .nil
  | _, _, .cons i p => .cons (i.map f) (Perm.map f p)

/-- The image of an equivalence of interfaces. -/
def Intf.Eqv.map {α β : Type} (f : α → β) {K K' : Intf α} (h : Intf.Eqv K K') :
    Intf.Eqv (K.map f) (K'.map f) :=
  ⟨h.exp.map f, h.imp.map f⟩

/-- The image of a list under the identity is the list. -/
theorem map_id_eq {α : Type} : ∀ xs : List α, xs.map id = xs
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (map_id_eq xs)

/-- The typed instruction with the stack shapes of the labels as the labels. -/
def Instr.erase {I : List L} : Instr T stackOf ψ₁ ψ₂ I →
    Instr T (id : List T.Entry → List T.Entry) ψ₁ ψ₂ (I.map stackOf)
  | .plain p h o => .plain p h (Identity.cong (List.map stackOf) o)
  | .jump j ℓ h o => .jump j (stackOf ℓ) h (Identity.cong (List.map stackOf) o)
  | .ret p ℓs h o =>
    .ret p (ℓs.map stackOf) ((map_id_eq (ℓs.map stackOf)).symm ▸ h)
      (Identity.cong (List.map stackOf) o)

/-- The typed code point with the stack shapes of the labels as the labels. -/
def Code.erase {K : Intf L} : Code T stackOf ψ₁ ψ₂ K →
    Code T (id : List T.Entry → List T.Entry) ψ₁ ψ₂ (K.map stackOf)
  | .instr i => .instr ⟨i.px.erase, Identity.cong (List.map stackOf) i.noExp⟩
  | .label ℓ h₁ h₂ e =>
    .label (stackOf ℓ) h₁ h₂
      ⟨Identity.cong (List.map stackOf) e.px, Identity.cong (List.map stackOf) e.noImp⟩

/-- The bytecode with the stack shapes of the labels as the labels: the same code points, with
the image of each witness of a composition. -/
def Bytecode.erase : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} → Bytecode T stackOf ψ₁ ψ₂ K →
    Bytecode T (id : List T.Entry → List T.Entry) ψ₁ ψ₂ (K.map stackOf)
  | _, _, _, .nil e => .nil (Intf.Eqv.map stackOf e)
  | _, _, _, .cons c σ b => .cons c.erase (Comp.map stackOf σ) (Bytecode.erase b)

/-! ### The machine code of a bytecode -/

/-- The machine code of a typed instruction, with the addresses of its references as the data
over its label context. -/
def Instr.emit {I : List L} (imports : List Nat) : Instr T stackOf ψ₁ ψ₂ I → List T.Out
  | .plain p _ _ => T.plainOut p
  | .jump j _ _ _ => T.jumpOut j (imports.headD 0)
  | .ret p _ _ _ => T.plainOut p

namespace Code

variable {K : Intf L}

/-- The size of the machine code of a typed code point. -/
def size (c : Code T stackOf ψ₁ ψ₂ K) : Nat :=
  c.point.size

/-- The addresses of the exports of a typed code point at the address `base`: the address of
a binder is the address of its code point. -/
def exportOffsets (base : Nat) : Code T stackOf ψ₁ ψ₂ K → List Nat
  | .instr _ => []
  | .label _ _ _ _ => [base]

/-- The machine code of a typed code point, with the addresses of its imports. -/
def emit (imports : List Nat) : Code T stackOf ψ₁ ψ₂ K → List T.Out
  | .instr i => i.px.emit imports
  | .label _ _ _ _ => T.labelOut

end Code

namespace Bytecode

/-- The size of the machine code of a bytecode. -/
def size : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} → Bytecode T stackOf ψ₁ ψ₂ K → Nat
  | _, _, _, .nil _ => 0
  | _, _, _, .cons c _ b => c.size + size b

/-- The addresses of the exports of a bytecode at the address `base`, as data over the
exports of its interface. -/
def exportOffsets : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} → (base : Nat) →
    Bytecode T stackOf ψ₁ ψ₂ K → List Nat
  | _, _, _, _, .nil _ => []
  | _, _, _, base, .cons c σ b =>
    Comp.exports 0 σ (c.exportOffsets base) (exportOffsets (base + c.size) b)

/-- The machine code of a bytecode at the address `base`, with the addresses of its imports as
data over the imports of its interface. At a composition, the first code point has the
addresses of the exports of the rest, and the rest has the addresses of the exports of the
first code point. -/
def emit : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} → (base : Nat) → (imports : List Nat) →
    Bytecode T stackOf ψ₁ ψ₂ K → List T.Out
  | _, _, _, _, _, .nil _ => []
  | _, _, _, base, imports, .cons c σ b =>
    c.emit (Comp.importsLeft 0 σ (exportOffsets (base + c.size) b) imports) ++
      emit (base + c.size) (Comp.importsRight 0 σ (c.exportOffsets base) imports) b

/-- The machine code of a closed bytecode. -/
def resolve (b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩) : List T.Out :=
  b.emit 0 []

/-- The size of a bytecode is the size of its listing. -/
theorem size_eq_listingSize : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} →
    (b : Bytecode T stackOf ψ₁ ψ₂ K) → b.size = listingSize b.listing
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons c _ b => congrArg (c.point.size + ·) (size_eq_listingSize b)

end Bytecode

/-! ### The machine code of the bytecode with no names -/

namespace Code

variable {K : Intf L}

/-- The code point with no names has the same size. -/
theorem size_erase (c : Code T stackOf ψ₁ ψ₂ K) : c.erase.size = c.size := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px <;> rfl
  | label _ _ _ _ => rfl

/-- The code point with no names has the same addresses of its exports. -/
theorem exportOffsets_erase (base : Nat) (c : Code T stackOf ψ₁ ψ₂ K) :
    c.erase.exportOffsets base = c.exportOffsets base := by
  cases c <;> rfl

/-- The code point with no names has the same machine code. -/
theorem emit_erase (imports : List Nat) (c : Code T stackOf ψ₁ ψ₂ K) :
    c.erase.emit imports = c.emit imports := by
  cases c with
  | instr i =>
    obtain ⟨px, _⟩ := i
    cases px <;> rfl
  | label _ _ _ _ => rfl

end Code

namespace Bytecode

/-- The bytecode with no names has the same addresses of its exports. -/
theorem exportOffsets_erase : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} →
    (b : Bytecode T stackOf ψ₁ ψ₂ K) → (base : Nat) →
    b.erase.exportOffsets base = b.exportOffsets base
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .cons c σ b, base => by
    show Comp.exports 0 (Comp.map stackOf σ) (c.erase.exportOffsets base)
      (exportOffsets (base + c.erase.size) (Bytecode.erase b)) =
        Comp.exports 0 σ (c.exportOffsets base) (exportOffsets (base + c.size) b)
    rw [Comp.exports_mapWitness, Code.exportOffsets_erase, Code.size_erase,
      exportOffsets_erase b]

/-- The bytecode with no names has the same machine code. -/
theorem emit_erase : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} →
    (b : Bytecode T stackOf ψ₁ ψ₂ K) → (base : Nat) → (imports : List Nat) →
    b.erase.emit base imports = b.emit base imports
  | _, _, _, .nil _, _, _ => rfl
  | _, _, _, .cons c σ b, base, imports => by
    show c.erase.emit (Comp.importsLeft 0 (Comp.map stackOf σ)
        (exportOffsets (base + c.erase.size) (Bytecode.erase b)) imports) ++
      emit (base + c.erase.size)
        (Comp.importsRight 0 (Comp.map stackOf σ) (c.erase.exportOffsets base) imports)
        (Bytecode.erase b) =
      c.emit (Comp.importsLeft 0 σ (exportOffsets (base + c.size) b) imports) ++
        emit (base + c.size) (Comp.importsRight 0 σ (c.exportOffsets base) imports) b
    rw [Comp.importsLeft_mapWitness, Comp.importsRight_mapWitness, Code.emit_erase,
      Code.exportOffsets_erase, Code.size_erase, exportOffsets_erase b, emit_erase b]

end Bytecode

/-! ### The machine code of a bytecode and of its listing -/

/-- `BindersAt addr base ps`: each binder of the listing `ps` at the address `base` is at its
address. -/
def BindersAt (addr : L → Nat) : Nat → List (Point T L) → Prop
  | _, [] => True
  | base, p :: ps => (∀ ℓ, p = .label ℓ → addr ℓ = base) ∧ BindersAt addr (base + p.size) ps

/-- `BindersAt addr base ps` holds when the binder of `ℓ` after the code points `pre` of `ps`
has `addr ℓ = base + listingSize pre`, and only then. -/
theorem bindersAt_iff (addr : L → Nat) :
    ∀ (ps : List (Point T L)) (base : Nat),
      BindersAt addr base ps ↔
        ∀ (pre : List (Point T L)) (ℓ : L) (post : List (Point T L)),
          ps = pre ++ .label ℓ :: post → addr ℓ = base + listingSize pre
  | [], _ => by
    refine ⟨fun _ pre ℓ post e => ?_, fun _ => trivial⟩
    cases pre <;> cases e
  | p :: ps, base => by
    have ih := bindersAt_iff addr ps (base + p.size)
    constructor
    · intro h pre ℓ post e
      cases pre with
      | nil =>
        have e : p :: ps = .label ℓ :: post := e
        injection e with hp _
        exact h.1 ℓ hp
      | cons q pre =>
        have e : p :: ps = q :: (pre ++ .label ℓ :: post) := e
        injection e with hq hps
        rw [ih.1 h.2 pre ℓ post hps, Nat.add_assoc, hq]
        rfl
    · intro h
      refine ⟨fun ℓ e => h [] ℓ ps (congrArg (· :: ps) e), ih.2 fun pre ℓ post e => ?_⟩
      rw [h (p :: pre) ℓ post (congrArg (p :: ·) e), Nat.add_assoc]
      rfl

/-- A permutation to the empty list is from the empty list. -/
theorem Perm.eq_nil {α : Type} {xs : List α} (p : Perm xs []) : xs = [] := by
  cases p with
  | nil => rfl
  | cons i _ => cases i

/-- The machine code of a typed instruction with the addresses `addr` of its references is the
machine code of its code point. -/
theorem Instr.emit_eq_out (addr : L → Nat) {I : List L} (i : Instr T stackOf ψ₁ ψ₂ I) :
    i.emit (I.map addr) = i.point.out addr := by
  cases i with
  | plain _ _ _ => rfl
  | jump j ℓ _ o =>
    cases o
    rfl
  | ret _ _ _ _ => rfl

namespace Code

/-- The addresses of the exports of a typed code point are the addresses `addr` of its
exports, when its binder is at its address. -/
theorem exportOffsets_eq_map (addr : L → Nat) (base : Nat) {K : Intf L}
    (c : Code T stackOf ψ₁ ψ₂ K) (h : ∀ ℓ, c.point = .label ℓ → addr ℓ = base) :
    c.exportOffsets base = K.exp.map addr := by
  obtain ⟨E, I⟩ := K
  cases c with
  | instr i =>
    obtain ⟨_, e⟩ := i
    cases e
    rfl
  | label ℓ _ _ e =>
    obtain ⟨px, _⟩ := e
    cases px
    show [base] = [addr ℓ]
    rw [h ℓ rfl]

/-- The machine code of a typed code point with the addresses `addr` of its imports is the
machine code of its code point. -/
theorem emit_eq_out (addr : L → Nat) {K : Intf L} (c : Code T stackOf ψ₁ ψ₂ K) :
    c.emit (K.imp.map addr) = c.point.out addr := by
  cases c with
  | instr i => exact Instr.emit_eq_out addr i.px
  | label _ _ _ _ => rfl

end Code

namespace Bytecode

/-- The addresses of the exports of a bytecode are the addresses `addr` of its exports, when
each binder of its listing is at its address. -/
theorem exportOffsets_eq_map (addr : L → Nat) : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} →
    (b : Bytecode T stackOf ψ₁ ψ₂ K) → (base : Nat) → BindersAt addr base b.listing →
    b.exportOffsets base = K.exp.map addr
  | _, _, K, .nil e, _, _ => by
    have hK : K.exp = [] := Perm.eq_nil (e : Intf.Eqv K ⟨[], []⟩).exp
    rw [hK]
    rfl
  | _, _, _, .cons c σ b, base, h => by
    have h₂ : BindersAt addr (base + c.size) (Bytecode.listing b) := h.2
    show Comp.exports 0 σ (c.exportOffsets base) (exportOffsets (base + c.size) b) = _
    rw [Code.exportOffsets_eq_map addr base c h.1, exportOffsets_eq_map addr b _ h₂,
      Comp.exports_map]

/-- The machine code of a bytecode with the addresses `addr` of its imports is the machine
code of its listing at the addresses `addr`, when each binder of its listing is at its
address. -/
theorem emit_eq_assembleAt (addr : L → Nat) : {ψ₁ ψ₂ : List T.Entry} → {K : Intf L} →
    (b : Bytecode T stackOf ψ₁ ψ₂ K) → (base : Nat) → BindersAt addr base b.listing →
    b.emit base (K.imp.map addr) = assembleAt addr b.listing
  | _, _, _, .nil _, _, _ => rfl
  | _, _, K, .cons c σ b, base, h => by
    have h₂ : BindersAt addr (base + c.size) (Bytecode.listing b) := h.2
    show c.emit (Comp.importsLeft 0 σ (exportOffsets (base + c.size) b) (K.imp.map addr)) ++
      emit (base + c.size) (Comp.importsRight 0 σ (c.exportOffsets base) (K.imp.map addr)) b =
        c.point.out addr ++ assembleAt addr (Bytecode.listing b)
    rw [exportOffsets_eq_map addr b _ h₂, Code.exportOffsets_eq_map addr base c h.1,
      Comp.importsLeft_map, Comp.importsRight_map, Code.emit_eq_out,
      emit_eq_assembleAt addr b _ h₂]

end Bytecode

/-! ### The addresses of the labels of a listing -/

section Offsets

variable [DecidableEq L]

/-- The address of a label at its binder. -/
private theorem labelOffset_label (ℓ : L) (base : Nat) (ps : List (Point T L)) :
    labelOffset ℓ base (.label ℓ :: ps) = base := by
  rw [labelOffset, decEq_self]

/-- The address of a label at the binder of another label. -/
private theorem labelOffset_label_ne {ℓ ℓ' : L} (h : ℓ' ≠ ℓ) (base : Nat)
    (ps : List (Point T L)) :
    labelOffset ℓ base (.label ℓ' :: ps) = labelOffset ℓ (base + T.labelSize) ps := by
  rw [labelOffset]
  split
  · next e _ => exact (h e).elim
  · rfl

/-- The address of a label after code points that do not bind it. -/
private theorem labelOffset_append (ℓ : L) (rest : List (Point T L)) :
    ∀ (pre : List (Point T L)) (base : Nat), ℓ ∉ binders pre →
      labelOffset ℓ base (pre ++ rest) = labelOffset ℓ (base + listingSize pre) rest
  | [], _, _ => rfl
  | .plain p :: pre, base, h => by
    show labelOffset ℓ (base + T.plainSize p) (pre ++ rest) = _
    rw [labelOffset_append ℓ rest pre _ h, Nat.add_assoc]
    rfl
  | .jump j _ :: pre, base, h => by
    show labelOffset ℓ (base + T.jumpSize j) (pre ++ rest) = _
    rw [labelOffset_append ℓ rest pre _ h, Nat.add_assoc]
    rfl
  | .ret p _ :: pre, base, h => by
    show labelOffset ℓ (base + T.plainSize p) (pre ++ rest) = _
    rw [labelOffset_append ℓ rest pre _ h, Nat.add_assoc]
    rfl
  | .label ℓ' :: pre, base, h => by
    have hne : ℓ' ≠ ℓ := fun e => h (e ▸ List.mem_cons_self)
    have hpre : ℓ ∉ binders pre := fun m => h (List.mem_cons_of_mem _ m)
    show labelOffset ℓ base (.label ℓ' :: (pre ++ rest)) =
      labelOffset ℓ (base + (T.labelSize + listingSize pre)) rest
    rw [labelOffset_label_ne hne, labelOffset_append ℓ rest pre _ hpre, Nat.add_assoc]

/-- An element after a list, in a list with no repetition, is not in that list. -/
private theorem not_mem_of_nodup_append {α : Type} {x : α} :
    ∀ {xs ys : List α}, (xs ++ x :: ys).Nodup → x ∉ xs
  | [], _, _, m => nomatch m
  | y :: xs, ys, h, m => by
    have h : (y :: (xs ++ x :: ys)).Pairwise (· ≠ ·) := h
    cases m with
    | head => exact List.rel_of_pairwise_cons h (List.mem_append_right xs List.mem_cons_self) rfl
    | tail _ m => exact not_mem_of_nodup_append (List.Pairwise.of_cons h) m

/-- Each binder of a listing at the address `base` is at the address of its label, when no
label has two binders. -/
theorem bindersAt_labelOffset (ps : List (Point T L)) (base : Nat) (h : (binders ps).Nodup) :
    BindersAt (fun ℓ => labelOffset ℓ base ps) base ps :=
  (bindersAt_iff _ ps base).2 fun pre ℓ post e => by
    subst e
    rw [binders_append] at h
    have hnot : ℓ ∉ binders pre := not_mem_of_nodup_append (ys := binders post) h
    show labelOffset ℓ base (pre ++ .label ℓ :: post) = base + listingSize pre
    rw [labelOffset_append ℓ _ pre base hnot, labelOffset_label]

namespace Bytecode

/-- The machine code of a closed bytecode is the machine code of its listing at the addresses
of its labels, when no label has two binders. -/
theorem resolve_eq_assemble (b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩)
    (h : (binders b.listing).Nodup) : b.resolve = assemble b.listing :=
  emit_eq_assembleAt (fun ℓ => labelOffset ℓ 0 b.listing) b 0 (bindersAt_labelOffset _ 0 h)

/-- The machine code of the closed bytecode with no names is the machine code of the listing
of the bytecode, when no label has two binders. -/
theorem resolve_erase_eq_assemble (b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩)
    (h : (binders b.listing).Nodup) :
    Bytecode.resolve (Bytecode.erase b) = assemble b.listing :=
  (emit_erase b 0 []).trans (resolve_eq_assemble b h)

/-! ### Serialization -/

/-- The closed bytecode with no names of a closed bytecode whose labels have one binder
each. -/
def nameless? (b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩) :
    Option (Bytecode T (id : List T.Entry → List T.Entry) ψ₁ ψ₂ ⟨[], []⟩) :=
  match List.nodupDecidable (binders b.listing) with
  | isTrue _ => some (Bytecode.erase b)
  | isFalse _ => none

/-- The machine code of a closed bytecode whose labels have one binder each: the machine code
of its form with no names. -/
def serialize (b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩) : Option (List T.Out) :=
  b.nameless?.map Bytecode.resolve

/-- A closed bytecode with a form with no names has one binder for each label, and the form
is its erasure. -/
theorem nameless?_eq_some {b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩}
    {n : Bytecode T (id : List T.Entry → List T.Entry) ψ₁ ψ₂ ⟨[], []⟩}
    (h : b.nameless? = some n) : (binders b.listing).Nodup ∧ n = Bytecode.erase b := by
  unfold nameless? at h
  split at h
  · next hn _ =>
    cases h
    exact ⟨hn, rfl⟩
  · cases h

/-- The serialization of a closed bytecode is `assemble` of its listing, and no label of the
listing has two binders. -/
theorem serialize_eq_some {b : Bytecode T stackOf ψ₁ ψ₂ ⟨[], []⟩} {out : List T.Out}
    (h : b.serialize = some out) : out = assemble b.listing ∧ (binders b.listing).Nodup := by
  obtain ⟨n, hn, h⟩ := eq_some_of_map h
  obtain ⟨hd, hn⟩ := nameless?_eq_some hn
  subst hn h
  exact ⟨resolve_erase_eq_assemble b hd, hd⟩

end Bytecode

/-! ### The machine code of a listing through its typed form -/

variable [DecidableEq T.Entry]

/-- The closed bytecode with no names of a listing: its closed typed form, when each label
has one binder, with the stack shapes of the labels as the labels. -/
def typedOf (stackOf : L → List T.Entry) (ψ₁ ψ₂ : List T.Entry) (ps : List (Point T L)) :
    Option (Bytecode T (id : List T.Entry → List T.Entry) ψ₁ ψ₂ ⟨[], []⟩) :=
  (Bytecode.closedOf stackOf ψ₁ ψ₂ ps).bind Bytecode.nameless?

/-- The machine code of a listing through its typed form: the closed typed form of the
listing, and then its serialization. -/
def assembleTyped (stackOf : L → List T.Entry) (ψ₁ ψ₂ : List T.Entry)
    (ps : List (Point T L)) : Option (List T.Out) :=
  (Bytecode.closedOf stackOf ψ₁ ψ₂ ps).bind Bytecode.serialize

/-- The machine code of a listing through its typed form is the machine code of its closed
bytecode with no names. -/
theorem assembleTyped_eq_map_typedOf (ps : List (Point T L)) :
    assembleTyped stackOf ψ₁ ψ₂ ps = (typedOf stackOf ψ₁ ψ₂ ps).map Bytecode.resolve := by
  unfold assembleTyped typedOf
  cases Bytecode.closedOf stackOf ψ₁ ψ₂ ps <;> rfl

/-- The machine code of a listing through its typed form is `assemble` of the listing, and
the listing has the type from the shape `ψ₁` to the shape `ψ₂`. -/
theorem assembleTyped_eq_some {ps : List (Point T L)} {out : List T.Out}
    (h : assembleTyped stackOf ψ₁ ψ₂ ps = some out) :
    out = assemble ps ∧ wellShaped stackOf ψ₁ ψ₂ ps = true := by
  obtain ⟨b, hb, h⟩ := eq_some_of_bind h
  have hl := Bytecode.listing_closedOf hb
  have hs := (Bytecode.serialize_eq_some h).1
  rw [hl] at hs
  exact ⟨hs, Bytecode.wellShaped_closedOf hb⟩

/-- The machine code of the closed bytecode with no names of a listing is `assemble` of the
listing, and the listing has the type from the shape `ψ₁` to the shape `ψ₂`. -/
theorem resolve_typedOf {ps : List (Point T L)}
    {n : Bytecode T (id : List T.Entry → List T.Entry) ψ₁ ψ₂ ⟨[], []⟩}
    (h : typedOf stackOf ψ₁ ψ₂ ps = some n) :
    n.resolve = assemble ps ∧ wellShaped stackOf ψ₁ ψ₂ ps = true :=
  assembleTyped_eq_some (by rw [assembleTyped_eq_map_typedOf, h]; rfl)

end Offsets

end Syntax

end Sonatina
