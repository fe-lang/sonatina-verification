import Sonatina.Separation

/-!
# Label contexts and label interfaces

A label context is a bag of label types: a list up to a permutation. The module has the
separations of bags, the label interfaces, and the composition of interfaces, each with the laws
of a proof-relevant separation algebra.

* `Ins x xs ys` is an insertion of `x` into `xs` at one position, `InsIf` is an insertion under
  a flag, and `Perm xs ys` is a permutation. Each has values in `Type`.
* `Sep ok xs ys zs` is a separation of the bag `zs` into the bags `xs` and `ys`. A derivation
  puts each element of `zs` at a position of `zs` and at a position of each part that has it,
  and `ok` is the condition on the parts of one element.
* `Split xs ys zs` is the disjoint separation `xs ⊔ ys ≃ zs`, and `Cover xs ys zs` is the
  separation with overlap `xs ∪ ys ≃ zs`.
* `Intf α` is a label interface: the exports (the label binders) and the imports (the label
  references) of a code fragment. `Intf.Eqv` is a permutation of the exports and a permutation
  of the imports.
* `Binds E I Em Im` binds some of the imports `I` to exports in `E`. `Em` and `Im` are the
  exports and the imports that remain.
* `Comp K₁ K₂ K` is a composition of two interfaces. Each part binds imports of the other part.
  The exports that remain join without overlap, and the imports that remain join with overlap.

`Split` and `Cover` are proof-relevant separation algebras on `List α` relative to `Perm`, with
the unit `[]` (`Split.prsa` and `Cover.prsa`). `Comp` is one on `Intf α` relative to `Intf.Eqv`,
with the unit `⟨[], []⟩` (`Intf.prsa`).

## Associativity of the composition

Two cross laws relate two separations of bags.

* `Sep.cross`: two separations of one whole, into `p` and `q` under `ok₁` and into `r` and `s`
  under `ok₂`, have four pieces. The pieces of `p` and the pieces of `q` are separations under
  `ok₂`, and the pieces of `r` and the pieces of `s` are separations under `ok₁`.
* `Split.uncross`: four pieces with two rows that are separations under `ok`, and two columns
  that are disjoint separations, have a whole. The whole is the disjoint separation into the
  two rows, and it is the separation under `ok` into the two columns.

`Comp.assoc` is two uses of `Sep.cross`, four uses of the associativity of `Split`, four uses of
the associativity of `Cover`, and two uses of `Split.uncross`. The pieces are the labels of one
binder with one use: `Sep.cross` on the exports of `ab` gives the exports of `a` and of `b` that
stay in `abc` and those that bind an import of `c`, and `Sep.cross` on the imports of `ab` gives
the imports of `a` and of `b` that stay in `abc` and those that an export of `c` binds.

## Implementation notes

Each law of `Split` and `Cover` is one law of `Sep ok` at a condition on `ok`, and the condition
at `inOne` and at `inSome` is a decision over the values of the flags. Each recursion is
structural. A definition takes the parts of a recursive result by a `match` on the result, so a
reduction evaluates each call one time.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021: §3.2 for the separations of contexts and the composition
of interfaces, and §4.1 for the laws.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude

/-! ### Insertions and permutations -/

/-- `Ins x xs ys`: the list `ys` is `xs` with `x` at one more position. -/
inductive Ins {α : Type} (x : α) : List α → List α → Type where
  /-- The insertion at the head. -/
  | here {xs : List α} : Ins x xs (x :: xs)
  /-- An insertion into the tail. -/
  | there {y : α} {xs ys : List α} : Ins x xs ys → Ins x (y :: xs) (y :: ys)

/-- `InsIf x b xs ys`: an insertion of `x` when the flag `b` is set, and the same list when it
is not. -/
inductive InsIf {α : Type} (x : α) : Bool → List α → List α → Type where
  /-- The flag is not set, and the list is the same. -/
  | skip {xs : List α} : InsIf x false xs xs
  /-- The flag is set, with an insertion. -/
  | ins {xs ys : List α} : Ins x xs ys → InsIf x true xs ys

/-- Proof-relevant permutation of lists. -/
inductive Perm {α : Type} : List α → List α → Type where
  /-- The permutation of the empty list. -/
  | nil : Perm [] []
  /-- The head of the first list at a position of the second list. -/
  | cons {x : α} {xs ys ys' : List α} : Ins x ys ys' → Perm xs ys → Perm (x :: xs) ys'

variable {α : Type}

/-- Two successive insertions, in the other order. -/
def Ins.swap {x y : α} : {ws zs ys : List α} → Ins x ws zs → Ins y zs ys →
    (us : List α) × Ins y ws us × Ins x us ys
  | _, _, _, i, .here => ⟨_, .here, .there i⟩
  | _, _, _, .here, .there j => ⟨_, j, .here⟩
  | _, _, _, .there i, .there j =>
    match Ins.swap i j with
    | ⟨_, j', i'⟩ => ⟨_, .there j', .there i'⟩
termination_by structural _ _ _ _ j => j

/-- Two insertions with one result are at the same position, or they are two successive
insertions into a common list. -/
def Ins.diamond {x : α} : {y : α} → {as bs zs : List α} → Ins x as zs → Ins y bs zs →
    ((x ≡ y) × (as ≡ bs)) ⊕ ((cs : List α) × Ins y cs as × Ins x cs bs)
  | _, _, _, _, .here, .here => .inl (.refl, .refl)
  | _, _, _, _, .here, .there j => .inr ⟨_, j, .here⟩
  | _, _, _, _, .there i, .here => .inr ⟨_, .here, i⟩
  | _, _, _, _, .there (y := z) i, .there j =>
    match Ins.diamond i j with
    | .inl (p, q) => .inl (p, Identity.cong (fun l => z :: l) q)
    | .inr ⟨cs, j', i'⟩ => .inr ⟨z :: cs, .there j', .there i'⟩
termination_by structural _ _ _ _ i _ => i

/-- An insertion under a flag and a second one, in the other order. -/
def InsIf.swap {x y : α} : {b c : Bool} → {ws zs ys : List α} → InsIf x b ws zs →
    InsIf y c zs ys → (us : List α) × InsIf y c ws us × InsIf x b us ys
  | _, _, _, _, _, .skip, j => ⟨_, j, .skip⟩
  | _, _, _, _, _, .ins i, .skip => ⟨_, .skip, .ins i⟩
  | _, _, _, _, _, .ins i, .ins j =>
    match Ins.swap i j with
    | ⟨us, j', i'⟩ => ⟨us, .ins j', .ins i'⟩

/-- An insertion under a flag that is not set leaves the list. -/
def InsIf.skipId {x : α} : {b : Bool} → {xs ys : List α} → InsIf x b xs ys → b = false →
    xs ≡ ys
  | _, _, _, .skip, _ => .refl
  | _, _, _, .ins _, h => nomatch h

/-- An insertion under a flag with an empty result: the flag is not set, and the list is
empty. -/
def InsIf.ofNil {x : α} : {b : Bool} → {xs : List α} → InsIf x b xs [] →
    PProd (b = false) (xs ≡ [])
  | _, _, .skip => ⟨rfl, .refl⟩
  | _, _, .ins i => nomatch i

/-- The list `xs`, with `x` at the head when the flag is set. -/
def pushIf (b : Bool) (x : α) (xs : List α) : List α :=
  match b with
  | true => x :: xs
  | false => xs

/-- The insertion under a flag at the head. -/
def InsIf.head {x : α} {xs : List α} : (b : Bool) → InsIf x b xs (pushIf b x xs)
  | true => .ins .here
  | false => .skip

/-- A position of the result of an insertion under a flag: the position of that insertion,
or a position of the list before it. -/
def InsIf.find {x' x : α} : {b : Bool} → {xs xs' ys' : List α} → InsIf x' b xs xs' →
    Ins x ys' xs' →
    ((b ≡ true) × (x' ≡ x) × (xs ≡ ys')) ⊕ ((ys : List α) × Ins x ys xs × InsIf x' b ys ys')
  | _, _, _, _, .skip, pos => .inr ⟨_, pos, .skip⟩
  | _, _, _, _, .ins i, pos =>
    match Ins.diamond i pos with
    | .inl (p, q) => .inl (.refl, p, q)
    | .inr ⟨ys, pos', i'⟩ => .inr ⟨ys, pos', .ins i'⟩

/-- The identity permutation. -/
def Perm.refl : (xs : List α) → Perm xs xs
  | [] => .nil
  | _ :: xs => .cons .here (Perm.refl xs)
termination_by structural xs => xs

/-- A permutation with one more element on its two sides. -/
def Perm.ins {x : α} : {xs xs' ys ys' : List α} → Ins x xs xs' → Ins x ys ys' → Perm xs ys →
    Perm xs' ys'
  | _, _, _, _, .here, j, p => .cons j p
  | _, _, _, _, .there i, j, .cons k p =>
    match Ins.swap k j with
    | ⟨_, j', k'⟩ => .cons k' (Perm.ins i j' p)
termination_by structural _ _ _ _ i _ _ => i

/-- The inverse permutation. -/
def Perm.symm : {xs ys : List α} → Perm xs ys → Perm ys xs
  | _, _, .nil => .nil
  | _, _, .cons i p => Perm.ins i .here (Perm.symm p)
termination_by structural _ _ p => p

/-- The position of an element of the first list in the second list, and the permutation of
the two remainders. -/
def Perm.pull {x : α} : {xs xs' ys' : List α} → Ins x xs xs' → Perm xs' ys' →
    (ys : List α) × Ins x ys ys' × Perm xs ys
  | _, _, _, .here, .cons j p => ⟨_, j, p⟩
  | _, _, _, .there i, .cons k p =>
    match Perm.pull i p with
    | ⟨_, j, p'⟩ =>
      match Ins.swap j k with
      | ⟨us, k', j'⟩ => ⟨us, j', .cons k' p'⟩
termination_by structural _ _ _ i _ => i

/-- The composite of two permutations. -/
def Perm.trans : {xs ys zs : List α} → Perm xs ys → Perm ys zs → Perm xs zs
  | _, _, _, .nil, q => q
  | _, _, _, .cons i p, q =>
    match Perm.pull i q with
    | ⟨_, j, q'⟩ => .cons j (Perm.trans p q')
termination_by structural _ _ _ p _ => p

/-- The position of an element under a flag in a permutation of its list, and the permutation
of the two remainders. -/
def InsIf.pull {x : α} : {b : Bool} → {xs xs' ys' : List α} → InsIf x b xs xs' →
    Perm xs' ys' → (ys : List α) × InsIf x b ys ys' × Perm xs ys
  | _, _, _, _, .skip, p => ⟨_, .skip, p⟩
  | _, _, _, _, .ins i, p =>
    match Perm.pull i p with
    | ⟨ys, j, p'⟩ => ⟨ys, .ins j, p'⟩

/-- A permutation with one more element on its two sides, under two flags that agree. -/
def InsIf.both {x : α} : {b c : Bool} → {xs xs' ys ys' : List α} → b = c → InsIf x b xs xs' →
    InsIf x c ys ys' → Perm xs ys → Perm xs' ys'
  | _, _, _, _, _, _, _, .skip, .skip, p => p
  | _, _, _, _, _, _, _, .ins i, .ins j, p => Perm.ins i j p
  | _, _, _, _, _, _, h, .skip, .ins _, _ => nomatch h
  | _, _, _, _, _, _, h, .ins _, .skip, _ => nomatch h

/-! ### Separations of bags -/

/-- `Sep ok xs ys zs`: a separation of the bag `zs` into the bags `xs` and `ys`. One step of a
derivation puts an element `x` at a position of `zs`, at a position of `xs` when the flag `l`
is set, and at a position of `ys` when the flag `r` is set. The flags of each step satisfy
`ok`. -/
inductive Sep {α : Type} (ok : Bool → Bool → Bool) : List α → List α → List α → Type where
  /-- The separation of the empty bag. -/
  | nil : Sep ok [] [] []
  /-- One more element of the whole, in the parts that the flags `l` and `r` give. -/
  | cons {x : α} {l r : Bool} {xs xs' ys ys' zs zs' : List α} : ok l r = true →
      InsIf x l xs xs' → InsIf x r ys ys' → Ins x zs zs' → Sep ok xs ys zs → Sep ok xs' ys' zs'

/-- The condition of a disjoint separation: the element is in one part. -/
def inOne (l r : Bool) : Bool :=
  match l with
  | true => !r
  | false => r

/-- The condition of a separation with overlap: the element is in one part or in the two. -/
def inSome (l r : Bool) : Bool :=
  match l with
  | true => true
  | false => r

/-- Disjoint separation of bags, `xs ⊔ ys ≃ zs`: each element of `zs` is an element of one of
the two parts. -/
abbrev Split {α : Type} : List α → List α → List α → Type := Sep inOne

/-- Separation of bags with overlap, `xs ∪ ys ≃ zs`: each element of `zs` is an element of one
of the two parts or of the two. -/
abbrev Cover {α : Type} : List α → List α → List α → Type := Sep inSome

namespace Sep

variable {ok ok₁ ok₂ : Bool → Bool → Bool}

/-- The condition on the flags `l` and `r` of an element at an insertion into the whole under
the flag `w`: the flags satisfy `ok` when `w` is set, and no flag is set when `w` is not. -/
def link (ok : Bool → Bool → Bool) (l r w : Bool) : Bool :=
  match w with
  | true => ok l r
  | false => !(l || r)

/-- A separation, at three insertions of an element under flags. -/
def consIf {x : α} : {l r w : Bool} → {xs xs' ys ys' zs zs' : List α} → link ok l r w = true →
    InsIf x l xs xs' → InsIf x r ys ys' → InsIf x w zs zs' → Sep ok xs ys zs →
    Sep ok xs' ys' zs'
  | _, _, _, _, _, _, _, _, _, h, il, ir, .ins iw, s => .cons h il ir iw s
  | _, _, _, _, _, _, _, _, _, _, .skip, .skip, .skip, s => s
  | _, _, _, _, _, _, _, _, _, h, .ins _, _, .skip, _ => nomatch h
  | _, _, _, _, _, _, _, _, _, h, .skip, .ins _, .skip, _ => nomatch h

/-- The two parts of a separation change places. -/
def swap {ok' : Bool → Bool → Bool} (h : ∀ l r, ok l r = true → ok' r l = true) :
    {xs ys zs : List α} → Sep ok xs ys zs → Sep ok' ys xs zs
  | _, _, _, .nil => .nil
  | _, _, _, .cons k il ir iw s => .cons (h _ _ k) ir il iw (swap h s)
termination_by structural _ _ _ s => s

/-- The separation of a permutation of the whole. -/
def permW : {xs ys zs zs' : List α} → Sep ok xs ys zs → Perm zs zs' → Sep ok xs ys zs'
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .cons k il ir iw s, p =>
    match Perm.pull iw p with
    | ⟨_, jw, p'⟩ => .cons k il ir jw (permW s p')
termination_by structural _ _ _ _ s _ => s

/-- The separation into a permutation of the left part. -/
def permL : {xs xs' ys zs : List α} → Sep ok xs ys zs → Perm xs xs' → Sep ok xs' ys zs
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .cons k il ir iw s, p =>
    match InsIf.pull il p with
    | ⟨_, jl, p'⟩ => .cons k jl ir iw (permL s p')
termination_by structural _ _ _ _ s _ => s

/-- The separation into a permutation of the right part. -/
def permR : {xs ys ys' zs : List α} → Sep ok xs ys zs → Perm ys ys' → Sep ok xs ys' zs
  | _, _, _, _, .nil, .nil => .nil
  | _, _, _, _, .cons k il ir iw s, p =>
    match InsIf.pull ir p with
    | ⟨_, jr, p'⟩ => .cons k il jr iw (permR s p')
termination_by structural _ _ _ _ s _ => s

/-- A separation respects the permutations in its three positions. -/
def resp {xs xs' ys ys' zs zs' : List α} (p : Perm xs xs') (q : Perm ys ys') (r : Perm zs zs')
    (s : Sep ok xs ys zs) : Sep ok xs' ys' zs' :=
  ((s.permL p).permR q).permW r

/-- The empty bag is a left unit. -/
def idLeft (h : ok false true = true) : (zs : List α) → Sep ok [] zs zs
  | [] => .nil
  | _ :: zs => .cons h .skip (.ins .here) .here (idLeft h zs)
termination_by structural zs => zs

/-- The empty bag is a right unit. -/
def idRight (h : ok true false = true) : (zs : List α) → Sep ok zs [] zs
  | [] => .nil
  | _ :: zs => .cons h (.ins .here) .skip .here (idRight h zs)
termination_by structural zs => zs

/-- An element that is not in the left part is in the right part. -/
theorem right_of_not_left (h : ok false false = false) :
    {l r : Bool} → l = false → ok l r = true → r = true
  | false, true, _, _ => rfl
  | false, false, _, k => Bool.noConfusion (h.symm.trans k)
  | true, _, hl, _ => nomatch hl

/-- A separation with an empty left part is a permutation from the right part to the whole. -/
def idLeftInvAt (h : ok false false = false) : {xs ys zs : List α} → xs ≡ [] →
    Sep ok xs ys zs → Perm ys zs
  | _, _, _, _, .nil => .nil
  | _, _, _, e, .cons (x := x) (l := l) k il ir iw s =>
    match InsIf.ofNil (Identity.transport (fun t => InsIf x l _ t) e il) with
    | ⟨hl, e'⟩ => InsIf.both (right_of_not_left h hl k) ir (.ins iw) (idLeftInvAt h e' s)
termination_by structural _ _ _ _ s => s

/-- A separation with an empty right part is a permutation from the left part to the whole. -/
def idRightInvAt (h : ok false false = false) {xs ys zs : List α} (e : ys ≡ [])
    (s : Sep ok xs ys zs) : Perm xs zs :=
  idLeftInvAt (ok := fun l r => ok r l) h e (swap (fun _ _ k => k) s)

/-- The parts of a separation of the empty bag are empty. -/
def ofNil : {xs ys : List α} → Sep ok xs ys [] → (xs ≡ []) × (ys ≡ [])
  | _, _, .nil => (.refl, .refl)
  | _, _, .cons _ _ _ iw _ => nomatch iw

/-- A separation of the empty bag, as two separations with an empty right part. -/
def splitNil : {xs ys : List α} → Sep ok xs ys [] → Sep ok xs [] [] × Sep ok ys [] []
  | _, _, .nil => (.nil, .nil)
  | _, _, .cons _ _ _ iw _ => nomatch iw

/-- The step of a derivation at an insertion into the whole under the flag `w`: the flags of
the element, its insertions into the two parts, and the separation without the element. With
`w` not set, the element is in no part and the separation is the same. -/
structure AtW (ok : Bool → Bool → Bool) (x : α) (w : Bool) (xs ys zs : List α) : Type where
  /-- The element is in the left part. -/
  l : Bool
  /-- The element is in the right part. -/
  r : Bool
  /-- The condition on the two flags. -/
  link : link ok l r w = true
  /-- The left part without the element. -/
  left : List α
  /-- The right part without the element. -/
  right : List α
  /-- The insertion into the left part. -/
  il : InsIf x l left xs
  /-- The insertion into the right part. -/
  ir : InsIf x r right ys
  /-- The separation without the element. -/
  rest : Sep ok left right zs

/-- The step of each position of the whole. -/
def takeAt {x : α} : {xs ys zs zs' : List α} → Sep ok xs ys zs' → Ins x zs zs' →
    AtW ok x true xs ys zs
  | _, _, _, _, .nil, pos => nomatch pos
  | _, _, _, _, .cons (l := l) (r := r) (xs := xs₁) (ys := ys₁) k il ir iw s, pos =>
    match Ins.diamond iw pos with
    | .inl (p, q) =>
      { l := l
        r := r
        link := k
        left := xs₁
        right := ys₁
        il := Identity.transport (fun t => InsIf t l xs₁ _) p il
        ir := Identity.transport (fun t => InsIf t r ys₁ _) p ir
        rest := Identity.transport (fun t => Sep ok xs₁ ys₁ t) q s }
    | .inr ⟨_, pos', iw'⟩ =>
      match takeAt s pos' with
      | ⟨l', r', k', _, _, jl, jr, rest⟩ =>
        match InsIf.swap jl il, InsIf.swap jr ir with
        | ⟨_, il', jl'⟩, ⟨_, ir', jr'⟩ => ⟨l', r', k', _, _, jl', jr', .cons k il' ir' iw' rest⟩
termination_by structural _ _ _ _ s _ => s

/-- The step of an insertion into the whole under a flag. -/
def takeW {x : α} : {w : Bool} → {xs ys zs zs' : List α} → InsIf x w zs zs' →
    Sep ok xs ys zs' → AtW ok x w xs ys zs
  | _, _, _, _, _, .skip, s => ⟨false, false, rfl, _, _, .skip, .skip, s⟩
  | _, _, _, _, _, .ins pos, s => takeAt s pos

/-- Associativity, at a condition on `ok`: an element of `abc` with the flags `l` and `r` for
`ab` and `c`, and the flags `p` and `q` for `a` and `b`, is an element of `bc` when `q` or `r`
is set. -/
def assoc (h : ∀ l r p q, ok l r = true → link ok p q l = true →
      ok p (q || r) = true ∧ link ok q r (q || r) = true) :
    {a b ab c abc : List α} → Sep ok a b ab → Sep ok ab c abc →
    (bc : List α) × Sep ok a bc abc × Sep ok b c bc
  | _, _, _, _, _, σ₁, .nil =>
    match splitNil σ₁ with
    | (τ₁, τ₂) => ⟨[], τ₁, τ₂⟩
  | _, _, _, _, _, σ₁, .cons (x := x) (l := l) (r := r) k il ir iw σ₂ =>
    match takeW il σ₁ with
    | ⟨p, q, lk, _, _, ia, ib, σ₁'⟩ =>
      match assoc h σ₁' σ₂ with
      | ⟨bc, τ₁, τ₂⟩ =>
        ⟨pushIf (q || r) x bc, .cons (h l r p q k lk).1 ia (.head (q || r)) iw τ₁,
          consIf (h l r p q k lk).2 ib ir (.head (q || r)) τ₂⟩
termination_by structural _ _ _ _ _ _ σ₂ => σ₂

/-- The step of a derivation at a position of the left part: the flag of the element for the
right part, its insertions into the right part and into the whole, and the separation without
the element. -/
structure AtL (ok : Bool → Bool → Bool) (x : α) (xs ys zs : List α) : Type where
  /-- The element is in the right part. -/
  r : Bool
  /-- The condition on the flag. -/
  on : ok true r = true
  /-- The right part without the element. -/
  right : List α
  /-- The whole without the element. -/
  whole : List α
  /-- The insertion into the right part. -/
  ir : InsIf x r right ys
  /-- The insertion into the whole. -/
  iw : Ins x whole zs
  /-- The separation without the element. -/
  rest : Sep ok xs right whole

/-- The step of each position of the left part. -/
def takeL {x : α} : {xs xs' ys zs : List α} → Sep ok xs' ys zs → Ins x xs xs' →
    AtL ok x xs ys zs
  | _, _, _, _, .nil, pos => nomatch pos
  | _, _, _, _, .cons (r := r) (ys := ys₁) (zs := zs₁) k il ir iw s, pos =>
    match InsIf.find il pos with
    | .inl (hl, p, q) =>
      { r := r
        on := Identity.transport (fun b => ok b r = true) hl k
        right := ys₁
        whole := zs₁
        ir := Identity.transport (fun t => InsIf t r ys₁ _) p ir
        iw := Identity.transport (fun t => Ins t zs₁ _) p iw
        rest := Identity.transport (fun t => Sep ok t ys₁ zs₁) q s }
    | .inr ⟨_, pos', il'⟩ =>
      match takeL s pos' with
      | ⟨r', k', _, _, jr, jw, rest⟩ =>
        match InsIf.swap jr ir, Ins.swap jw iw with
        | ⟨_, ir', jr'⟩, ⟨_, iw', jw'⟩ => ⟨r', k', _, _, jr', jw', .cons k il' ir' iw' rest⟩
termination_by structural _ _ _ _ s _ => s

/-- The flags of an element with the flags `r` and `s`, in the two pieces of a part that has
the element under the flag `p`. -/
theorem link_row : (p : Bool) → {r s : Bool} → ok r s = true →
    link ok (p && r) (p && s) p = true
  | true, _, _, h => h
  | false, _, _, _ => rfl

/-- The flags of an element with the flags `p` and `q`, in the two pieces of a part that has
the element under the flag `r`. -/
theorem link_col : {p q : Bool} → (r : Bool) → ok p q = true →
    link ok (p && r) (q && r) r = true
  | true, true, true, h => h
  | true, false, true, h => h
  | false, true, true, h => h
  | false, false, true, h => h
  | true, true, false, _ => rfl
  | true, false, false, _ => rfl
  | false, true, false, _ => rfl
  | false, false, false, _ => rfl

/-- The two parts of a separation of the empty bag, each as a whole with two empty pieces. -/
def crossNil : {p q : List α} → Sep ok₁ p q [] → Sep ok₂ [] [] p × Sep ok₂ [] [] q
  | _, _, .nil => (.nil, .nil)
  | _, _, .cons _ _ _ iw _ => nomatch iw

/-- Two separations of one whole have four pieces: an element of the whole is in the piece of
`p` and `r` when it is in `p` and in `r`, and the same for the other three pieces. -/
def cross : {p q r s z : List α} → Sep ok₁ p q z → Sep ok₂ r s z →
    (pr : List α) × (ps : List α) × (qr : List α) × (qs : List α) ×
      Sep ok₂ pr ps p × Sep ok₂ qr qs q × Sep ok₁ pr qr r × Sep ok₁ ps qs s
  | _, _, _, _, _, σ, .nil =>
    match crossNil σ with
    | (P, Q) => ⟨[], [], [], [], P, Q, .nil, .nil⟩
  | _, _, _, _, _, σ, .cons (x := x) (l := lr) (r := ls) k ir js iw τ =>
    match takeAt σ iw with
    | ⟨lp, lq, k₁, _, _, ip, iq, σ'⟩ =>
      match cross σ' τ with
      | ⟨pr, ps, qr, qs, P, Q, R, S⟩ =>
        ⟨pushIf (lp && lr) x pr, pushIf (lp && ls) x ps, pushIf (lq && lr) x qr,
          pushIf (lq && ls) x qs,
          consIf (link_row lp k) (.head _) (.head _) ip P,
          consIf (link_row lq k) (.head _) (.head _) iq Q,
          consIf (link_col lr k₁) (.head _) (.head _) ir R,
          consIf (link_col ls k₁) (.head _) (.head _) js S⟩
termination_by structural _ _ _ _ _ _ τ => τ

end Sep

/-! ### Disjoint separation -/

namespace Split

/-- The empty bag is a left unit. -/
def idLeft (zs : List α) : Split [] zs zs := Sep.idLeft rfl zs

/-- The empty bag is a right unit. -/
def idRight (zs : List α) : Split zs [] zs := Sep.idRight rfl zs

/-- A disjoint separation with a left part identical to the empty bag is a permutation from
the right part to the whole. -/
def idLeftInvAt {xs ys zs : List α} (e : xs ≡ []) (s : Split xs ys zs) : Perm ys zs :=
  Sep.idLeftInvAt rfl e s

/-- A disjoint separation with a right part identical to the empty bag is a permutation from
the left part to the whole. -/
def idRightInvAt {xs ys zs : List α} (e : ys ≡ []) (s : Split xs ys zs) : Perm xs zs :=
  Sep.idRightInvAt rfl e s

/-- A disjoint separation with an empty left part is a permutation from the right part to the
whole. -/
def idLeftInv {ys zs : List α} (s : Split [] ys zs) : Perm ys zs := idLeftInvAt .refl s

/-- The two parts change places. -/
def comm {xs ys zs : List α} (s : Split xs ys zs) : Split ys xs zs :=
  Sep.swap (by decide) s

/-- The condition of `Sep.assoc` at the disjoint separation. -/
theorem assoc_flags : ∀ l r p q, inOne l r = true → Sep.link inOne p q l = true →
    inOne p (q || r) = true ∧ Sep.link inOne q r (q || r) = true := by decide

/-- Associativity of the disjoint separation. -/
def assoc {a b ab c abc : List α} (σ₁ : Split a b ab) (σ₂ : Split ab c abc) :
    (bc : List α) × Split a bc abc × Split b c bc :=
  Sep.assoc assoc_flags σ₁ σ₂

/-- The disjoint separation respects the permutations in its three positions. -/
def resp {xs xs' ys ys' zs zs' : List α} (p : Perm xs xs') (q : Perm ys ys') (r : Perm zs zs')
    (s : Split xs ys zs) : Split xs' ys' zs' :=
  Sep.resp p q r s

/-- An element of the left part is not in the right part. -/
theorem not_right : {r : Bool} → inOne true r = true → r = false
  | false, _ => rfl
  | true, k => nomatch k

/-- An insertion into the left part under a flag is an insertion into the whole under the
flag, and the right part is the same. -/
def takeIfL {x : α} : {b : Bool} → {xs xs' ys zs' : List α} → InsIf x b xs xs' →
    Split xs' ys zs' → (zs : List α) × InsIf x b zs zs' × Split xs ys zs
  | _, _, _, _, _, .skip, s => ⟨_, .skip, s⟩
  | _, _, _, _, _, .ins pos, s =>
    match Sep.takeL s pos with
    | ⟨_, k, _, zs, ir, iw, rest⟩ =>
      ⟨zs, .ins iw, Identity.transport (fun t => Split _ t zs) (InsIf.skipId ir (not_right k))
        rest⟩

/-- Four pieces with the rows `p` and `q` under `ok` and the disjoint columns `r` and `s` have
a whole: the disjoint separation into `p` and `q`, which is the separation under `ok` into `r`
and `s`. -/
def uncross {ok : Bool → Bool → Bool} : {pr ps p qr qs q r s : List α} →
    Sep ok pr ps p → Sep ok qr qs q → Split pr qr r → Split ps qs s →
    (z : List α) × Split p q z × Sep ok r s z
  | _, _, _, _, _, q, _, _, .nil, Q, R, S =>
    ⟨q, idLeft q, Sep.resp (idLeftInv R) (idLeftInv S) (Perm.refl q) Q⟩
  | _, _, _, _, _, _, _, _, .cons (x := x) k il ir iw P, Q, R, S =>
    match takeIfL il R, takeIfL ir S with
    | ⟨_, jr, R'⟩, ⟨_, js, S'⟩ =>
      match uncross P Q R' S' with
      | ⟨z, sp, cv⟩ => ⟨x :: z, .cons rfl (.ins iw) .skip .here sp, .cons k jr js .here cv⟩
termination_by structural _ _ _ _ _ _ _ _ P _ _ _ => P

end Split

/-! ### Separation with overlap -/

namespace Cover

/-- The empty bag is a left unit. -/
def idLeft (zs : List α) : Cover [] zs zs := Sep.idLeft rfl zs

/-- The empty bag is a right unit. -/
def idRight (zs : List α) : Cover zs [] zs := Sep.idRight rfl zs

/-- A separation with overlap with a left part identical to the empty bag is a permutation
from the right part to the whole. -/
def idLeftInvAt {xs ys zs : List α} (e : xs ≡ []) (s : Cover xs ys zs) : Perm ys zs :=
  Sep.idLeftInvAt rfl e s

/-- A separation with overlap with a right part identical to the empty bag is a permutation
from the left part to the whole. -/
def idRightInvAt {xs ys zs : List α} (e : ys ≡ []) (s : Cover xs ys zs) : Perm xs zs :=
  Sep.idRightInvAt rfl e s

/-- A separation with overlap with an empty left part is a permutation from the right part to
the whole. -/
def idLeftInv {ys zs : List α} (s : Cover [] ys zs) : Perm ys zs := idLeftInvAt .refl s

/-- The two parts change places. -/
def comm {xs ys zs : List α} (s : Cover xs ys zs) : Cover ys xs zs :=
  Sep.swap (by decide) s

/-- The condition of `Sep.assoc` at the separation with overlap. -/
theorem assoc_flags : ∀ l r p q, inSome l r = true → Sep.link inSome p q l = true →
    inSome p (q || r) = true ∧ Sep.link inSome q r (q || r) = true := by decide

/-- Associativity of the separation with overlap. An element is in `bc` one time when `b` and
`c` share it. -/
def assoc {a b ab c abc : List α} (σ₁ : Cover a b ab) (σ₂ : Cover ab c abc) :
    (bc : List α) × Cover a bc abc × Cover b c bc :=
  Sep.assoc assoc_flags σ₁ σ₂

/-- The separation with overlap respects the permutations in its three positions. -/
def resp {xs xs' ys ys' zs zs' : List α} (p : Perm xs xs') (q : Perm ys ys') (r : Perm zs zs')
    (s : Cover xs ys zs) : Cover xs' ys' zs' :=
  Sep.resp p q r s

end Cover

/-- The bags with the disjoint separation are a proof-relevant separation algebra relative to
the permutations. -/
@[reducible] def Split.prsa : PRSA (List α) where
  Eqv := Perm
  eqvRefl := Perm.refl
  eqvSymm := Perm.symm
  eqvTrans := Perm.trans
  Sep := Split
  unit := []
  idLeft := Split.idLeft
  idLeftInv := Split.idLeftInv
  comm := Split.comm
  assoc := Split.assoc
  resp := Split.resp

/-- The bags with the separation with overlap are a proof-relevant separation algebra relative
to the permutations. -/
@[reducible] def Cover.prsa : PRSA (List α) where
  Eqv := Perm
  eqvRefl := Perm.refl
  eqvSymm := Perm.symm
  eqvTrans := Perm.trans
  Sep := Cover
  unit := []
  idLeft := Cover.idLeft
  idLeftInv := Cover.idLeftInv
  comm := Cover.comm
  assoc := Cover.assoc
  resp := Cover.resp

/-! ### Interfaces and their composition -/

/-- A label interface: the exports are the label binders of a code fragment, and the imports
are its label references. -/
structure Intf (α : Type) where
  /-- The label binders. -/
  exp : List α
  /-- The label references. -/
  imp : List α

/-- The equivalence of interfaces: a permutation of the exports and a permutation of the
imports. -/
structure Intf.Eqv (K K' : Intf α) : Type where
  /-- The permutation of the exports. -/
  exp : Perm K.exp K'.exp
  /-- The permutation of the imports. -/
  imp : Perm K.imp K'.imp

/-- The identity equivalence. -/
def Intf.Eqv.refl (K : Intf α) : Intf.Eqv K K := ⟨Perm.refl K.exp, Perm.refl K.imp⟩

/-- The inverse equivalence. -/
def Intf.Eqv.symm {K K' : Intf α} (h : Intf.Eqv K K') : Intf.Eqv K' K :=
  ⟨h.exp.symm, h.imp.symm⟩

/-- The composite of two equivalences. -/
def Intf.Eqv.trans {K K' K'' : Intf α} (h : Intf.Eqv K K') (h' : Intf.Eqv K' K'') :
    Intf.Eqv K K'' :=
  ⟨h.exp.trans h'.exp, h.imp.trans h'.imp⟩

/-- A binding of imports to exports. The imports `I` are a disjoint separation into the imports
`Im` that remain and the bound imports `B`. The exports `E` are a separation with overlap into
the exports `Em` that remain and `B`: a bound export stays in `Em` or leaves it, and an export
that is not bound stays. -/
structure Binds (E I Em Im : List α) : Type where
  /-- The bound imports. -/
  {B : List α}
  /-- The imports, as the imports that remain and the bound imports. -/
  imp : Split Im B I
  /-- The exports, as the exports that remain and the exports of the bound imports. -/
  exp : Cover Em B E

/-- A composition of the interfaces `K₁` and `K₂` into `K`. The exports of each part bind
imports of the other part. The exports of `K` are a disjoint separation into the exports that
remain of the two parts, and the imports of `K` are a separation with overlap into the imports
that remain of the two parts. -/
structure Comp (K₁ K₂ K : Intf α) : Type where
  /-- The exports and the imports that remain of each part. -/
  {E₁m I₁m E₂m I₂m : List α}
  /-- The exports of `K₁` bind imports of `K₂`. -/
  b₁ : Binds K₁.exp K₂.imp E₁m I₂m
  /-- The exports of `K₂` bind imports of `K₁`. -/
  b₂ : Binds K₂.exp K₁.imp E₂m I₁m
  /-- The exports of `K`, as the exports that remain of the two parts. -/
  exp : Split E₁m E₂m K.exp
  /-- The imports of `K`, as the imports that remain of the two parts. -/
  imp : Cover I₁m I₂m K.imp

namespace Comp

/-- The empty interface is a left unit: it binds no import. -/
def idLeft (K : Intf α) : Comp ⟨[], []⟩ K K :=
  { b₁ := { imp := Split.idRight K.imp, exp := .nil }
    b₂ := { imp := .nil, exp := Cover.idRight K.exp }
    exp := Split.idLeft K.exp
    imp := Cover.idLeft K.imp }

/-- A composition with the empty interface as its first part is an equivalence of the second
part and the whole. -/
def idLeftInv {K₁ K : Intf α} (σ : Comp ⟨[], []⟩ K₁ K) : Intf.Eqv K₁ K :=
  match Sep.ofNil σ.b₁.exp, Sep.ofNil σ.b₂.imp with
  | (e₁, b₁), (i₁, b₂) =>
    ⟨(Cover.idRightInvAt b₂ σ.b₂.exp).symm.trans (Split.idLeftInvAt e₁ σ.exp),
      (Split.idRightInvAt b₁ σ.b₁.imp).symm.trans (Cover.idLeftInvAt i₁ σ.imp)⟩

/-- The two parts of a composition change places. -/
def comm {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) : Comp K₂ K₁ K :=
  { b₁ := σ.b₂, b₂ := σ.b₁, exp := σ.exp.comm, imp := σ.imp.comm }

/-- The composition respects the equivalence of interfaces in its three positions: each
context of an interface is the whole of one separation. -/
def resp {K₁ K₁' K₂ K₂' K K' : Intf α} (h₁ : Intf.Eqv K₁ K₁') (h₂ : Intf.Eqv K₂ K₂')
    (h : Intf.Eqv K K') (σ : Comp K₁ K₂ K) : Comp K₁' K₂' K' :=
  { b₁ := { imp := σ.b₁.imp.permW h₂.imp, exp := σ.b₁.exp.permW h₁.exp }
    b₂ := { imp := σ.b₂.imp.permW h₁.imp, exp := σ.b₂.exp.permW h₂.exp }
    exp := σ.exp.permW h.exp
    imp := σ.imp.permW h.imp }

/-- The composition is associative. In the comments, `A`, `B`, `C` are the exports of `a`, `b`,
`c`, and `N` is the imports of `abc`: `A[c]` is the exports of `a` with a use in `c`, `N[a]` is
the imports of `abc` with a use in `a`, and `x` is a use in the exports of `abc`. -/
def assoc {a b ab c abc : Intf α} (σ₁ : Comp a b ab) (σ₂ : Comp ab c abc) :
    (bc : Intf α) × Comp a bc abc × Comp b c bc :=
  -- `ex : A[x] ⊔ B[x] ≃ σ₂.E₁m`, `bx : A[c] ⊔ B[c] ≃ σ₂.b₁.B`, `ea : A[x] ∪ A[c] ≃ σ₁.E₁m`,
  -- `eb : B[x] ∪ B[c] ≃ σ₁.E₂m`.
  match Sep.cross σ₂.b₁.exp σ₁.exp with
  | ⟨_, _, _, _, ex, bx, ea, eb⟩ =>
    -- `ix : N[a] ∪ N[b] ≃ σ₂.I₁m`, `cx : C[a] ∪ C[b] ≃ σ₂.b₂.B`, `ia : N[a] ⊔ C[a] ≃ σ₁.I₁m`,
    -- `ib : N[b] ⊔ C[b] ≃ σ₁.I₂m`.
    match Sep.cross σ₂.b₂.imp σ₁.imp with
    | ⟨_, _, _, _, ix, cx, ia, ib⟩ =>
      -- The imports of `c` that no export of `b` binds, `A[c] ⊔ N[c]`.
      match Split.assoc (Split.comm bx) (Split.comm σ₂.b₁.imp) with
      | ⟨_, icOut, icIn⟩ =>
        -- The exports of `b` with a use in `a` or in `abc`, `B[x] ∪ B[a]`.
        match Cover.assoc (Cover.comm eb) σ₁.b₂.exp with
        | ⟨_, ebOut, ebIn⟩ =>
          -- The imports of `b` that no export of `c` binds, `N[b] ⊔ A[b]`.
          match Split.assoc (Split.comm ib) σ₁.b₁.imp with
          | ⟨_, ibOut, ibIn⟩ =>
            -- The exports of `c` with a use in `a` or in `abc`, `C[a] ∪ C[x]`.
            match Cover.assoc (Cover.comm cx) (Cover.comm σ₂.b₂.exp) with
            | ⟨_, ecOut, ecIn⟩ =>
              -- The imports of `bc` that an export of `a` binds, `A[c] ∪ A[b]`.
              match Cover.assoc ea σ₁.b₁.exp with
              | ⟨_, eaOut, eaIn⟩ =>
                -- The imports of `bc` that stay in `abc`, `N[b] ∪ N[c]`.
                match Cover.assoc ix σ₂.imp with
                | ⟨_, iOut, iIn⟩ =>
                  -- The imports of `a` that an export of `bc` binds, `C[a] ⊔ B[a]`.
                  match Split.assoc ia σ₁.b₂.imp with
                  | ⟨_, iaOut, iaIn⟩ =>
                    -- The exports of `bc` that stay in `abc`, `B[x] ⊔ C[x]`.
                    match Split.assoc ex σ₂.exp with
                    | ⟨_, eOut, eIn⟩ =>
                      -- The imports of `bc`, and then its exports.
                      match Split.uncross iIn (Cover.comm eaIn) ibIn (Split.comm icIn),
                        Split.uncross ebIn (Cover.comm ecIn) eIn (Split.comm iaIn) with
                      | ⟨Ibc, impSplit, impCover⟩, ⟨Ebc, expSplit, expCover⟩ =>
                        ⟨⟨Ebc, Ibc⟩,
                          { b₁ := { imp := impSplit, exp := eaOut }
                            b₂ := { imp := iaOut, exp := expCover }
                            exp := eOut
                            imp := iOut },
                          { b₁ := { imp := Split.comm icOut, exp := Cover.comm ebOut }
                            b₂ := { imp := Split.comm ibOut, exp := Cover.comm ecOut }
                            exp := expSplit
                            imp := impCover }⟩

end Comp

/-- The label interfaces with their composition are a proof-relevant separation algebra
relative to the permutations of the exports and of the imports. -/
instance Intf.prsa : PRSA (Intf α) where
  Eqv := Intf.Eqv
  eqvRefl := Intf.Eqv.refl
  eqvSymm := Intf.Eqv.symm
  eqvTrans := Intf.Eqv.trans
  Sep := Comp
  unit := ⟨[], []⟩
  idLeft := Comp.idLeft
  idLeftInv := Comp.idLeftInv
  comm := Comp.comm
  assoc := Comp.assoc
  resp := Comp.resp

end Sonatina
