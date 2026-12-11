import Prelude.Identity

/-!
# Decisions with evidence in `Type`

`Dec α` is a decision of a type: a witness, or a refutation. `DecEq α` is the class of the types
with a decision of the identity of each two elements, and `decideEq` is its function.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v

namespace Prelude

/-- A refutation of a type: a function to `Empty`. -/
abbrev Refute (α : Type u) := α → Empty

/-- A decision of a type: a witness, or a refutation. -/
inductive Dec (α : Type u) : Type u where
  /-- The type has a witness. -/
  | yes : α → Dec α
  /-- The type has a refutation. -/
  | no : Refute α → Dec α

namespace Dec

variable {α : Type u} {β : Type v}

/-- `true` when the decision has a witness. -/
def isYes : Dec α → Bool
  | .yes _ => true
  | .no _ => false

/-- Transport a decision along maps in both directions. -/
def map (f : α → β) (g : β → α) : Dec α → Dec β
  | .yes a => .yes (f a)
  | .no refute => .no (fun b => refute (g b))

/-- Short-circuiting decision of a product: decides `β` from the witness of `α`. -/
def andThen (a : Dec α) (b : α → Dec β) : Dec (α × β) :=
  match a with
  | .no refute => .no (fun p => refute p.1)
  | .yes x =>
      match b x with
      | .yes y => .yes (x, y)
      | .no refute => .no (fun p => refute p.2)

/-- The decision of a product, from the decisions of its two parts. -/
def product (a : Dec α) (b : Dec β) : Dec (α × β) :=
  a.andThen fun _ => b

/-- The decision of a sum, from the decisions of its two parts. -/
def sum (a : Dec α) (b : Dec β) : Dec (Sum α β) :=
  match a, b with
  | .yes x, _ => .yes (.inl x)
  | _, .yes y => .yes (.inr y)
  | .no na, .no nb => .no (fun s => match s with
      | .inl x => na x
      | .inr y => nb y)

/-- The decision of the refutations of a type. -/
def negate : Dec α → Dec (Refute α)
  | .yes a => .no (fun refute => refute a)
  | .no refute => .yes refute

/-- Lean's decision of `Nonempty α`. It extracts no witness from a Prop-valued proof of
existence. -/
def toDecidable : Dec α → Decidable (Nonempty α)
  | .yes a => isTrue ⟨a⟩
  | .no refute => isFalse (fun ⟨a⟩ => (refute a).elim)

/-- The decision of the lift of a decidable proposition. -/
def ofDecidable (p : Prop) [Decidable p] : Dec (PLift p) :=
  if h : p then .yes ⟨h⟩ else .no (fun x => (h x.down).elim)

/-- Lean's decision of a proposition, from a decision of its lift. -/
def toPropDecidable {p : Prop} : Dec (PLift p) → Decidable p
  | .yes x => isTrue x.down
  | .no refute => isFalse (fun h => (refute ⟨h⟩).elim)

/-- The identity proof of a decision of an identity. It does not use the given proof when the
decision has a proof. -/
def path {a b : α} : Dec (a ≡ b) → a ≡ b → a ≡ b
  | .yes q, _ => q
  | .no refute, p => (refute p).elim

/-- The identity proof of a decision is the same for each given proof. -/
def pathSame {a b : α} : (d : Dec (a ≡ b)) → (p q : a ≡ b) → path d p ≡ path d q
  | .yes _, _, _ => .refl
  | .no refute, p, _ => (refute p).elim

/-- An identity proof is the composite of the two identity proofs of a decision. -/
def pathSplit (dec : (x y : α) → Dec (x ≡ y)) {a b : α} (p : a ≡ b) :
    p ≡ (path (dec a a) .refl).symm.trans (path (dec a b) p) :=
  Identity.ind
    (fun (b : α) (p : a ≡ b) => p ≡ (path (dec a a) .refl).symm.trans (path (dec a b) p))
    (Identity.symmTrans (path (dec a a) .refl)).symm p

/-- Each identity type of a type with a decision of identity is a proposition. -/
def unique (dec : (x y : α) → Dec (x ≡ y)) {a b : α} : IsProp (a ≡ b) := fun p q =>
  (pathSplit dec p).trans
    ((Identity.cong (fun r => (path (dec a a) .refl).symm.trans r)
        (pathSame (dec a b) p q)).trans
      (pathSplit dec q).symm)

/-- The decision of the identity of an element with itself is the reflexivity. -/
def yesRefl (dec : (x y : α) → Dec (x ≡ y)) (x : α) : dec x x ≡ .yes .refl :=
  let self : (d : Dec (x ≡ x)) → d ≡ .yes .refl
    | .yes p => Identity.cong Dec.yes (unique dec p .refl)
    | .no refute => (refute .refl).elim
  self (dec x x)

/-- The transport of a value of a family along a decision of identity: the transported value
when the decision has an identity proof, and no value when it has none. -/
def transport? {a b : α} (P : α → Type v) (x : P a) : Dec (a ≡ b) → Option (P b)
  | .yes p => some (Identity.transport P p x)
  | .no _ => none

/-- The decision of the identity of two dependent pairs, from a decision for the first
components and a decision for the second components over each first component. -/
def sigma {P : α → Type v} (base : (a b : α) → Dec (a ≡ b))
    (fiber : (a : α) → (x y : P a) → Dec (x ≡ y)) (x y : Sigma P) : Dec (x ≡ y) :=
  match base x.1 y.1 with
  | .no refute => .no fun p => refute (Identity.cong Sigma.fst p)
  | .yes p =>
      (fiber y.1 (Identity.transport P p x.2) y.2).map (Identity.sigma p) fun q =>
        (Identity.cong (fun path => Identity.transport P path x.2)
          (unique base p (Identity.cong Sigma.fst q))).trans (Identity.sigmaSnd q)

end Dec

/-- Decidable internal identity. -/
class DecEq (α : Type u) where
  decEq : (a b : α) → Dec (a ≡ b)

/-- The decision of the identity of two elements of a type with a `DecEq` instance. -/
def decideEq {α : Type u} [DecEq α] (a b : α) : Dec (a ≡ b) := DecEq.decEq a b

/-! Instances by structural recursion. Each refutation transports an inhabitant
of `Unit` into `Empty` along the offered identity. `DecEq.nat` and `DecEq.fin`
are explicit unary helpers (cost linear in the smaller argument) and are not
registered as global instances, so they do not override `Prelude.Eq` or hang on
large numeric keys. -/

namespace DecEq

variable {α : Type u} {β : Type v}

instance : DecEq Unit where
  decEq _ _ := .yes .refl

instance : DecEq Bool where
  decEq
    | false, false => .yes .refl
    | true, true => .yes .refl
    | false, true => .no (fun p => Identity.transport (fun b => bif b then Empty else Unit) p ())
    | true, false => .no (fun p => Identity.transport (fun b => bif b then Unit else Empty) p ())

/-- Unary identity decision for `Nat` (cost linear in the smaller argument). -/
def nat : (a b : Nat) → Dec (a ≡ b)
  | 0, 0 => .yes .refl
  | 0, _ + 1 => .no (fun p => Identity.transport (Nat.rec Unit fun _ _ => Empty) p ())
  | _ + 1, 0 => .no (fun p => Identity.transport (Nat.rec Empty fun _ _ => Unit) p ())
  | a + 1, b + 1 =>
      match nat a b with
      | .yes p => .yes (Identity.cong Nat.succ p)
      | .no refute => .no (fun p => refute (Identity.cong Nat.pred p))

/-- Equal values give equal elements of `Fin n`; the bound is a proposition. -/
def finExt {n : Nat} : {a b : Fin n} → a.val ≡ b.val → a ≡ b
  | ⟨x, hx⟩, ⟨_, hy⟩, p =>
    Identity.ind (fun y _ => (hy : y < n) → (⟨x, hx⟩ : Fin n) ≡ ⟨y, hy⟩) (fun _ => .refl) p hy

/-- Explicit unary identity decision for `Fin n`. -/
def fin {n : Nat} (a b : Fin n) : Dec (a ≡ b) :=
  (nat a.val b.val).map finExt (Identity.cong Fin.val)

instance [DecEq α] : DecEq (Option α) where
  decEq
    | none, none => .yes .refl
    | some a, some b => (decideEq a b).map (Identity.cong some) Identity.someInject
    | none, some _ => .no Identity.noneNotSome
    | some _, none => .no Identity.someNotNone

instance [DecEq α] [DecEq β] : DecEq (Sum α β) where
  decEq
    | .inl a, .inl b => (decideEq a b).map (Identity.cong Sum.inl) Identity.inlInject
    | .inr a, .inr b => (decideEq a b).map (Identity.cong Sum.inr) Identity.inrInject
    | .inl _, .inr _ => .no Identity.inlNotInr
    | .inr _, .inl _ => .no Identity.inrNotInl

instance [DecEq α] [DecEq β] : DecEq (α × β) where
  decEq
    | (a, x), (b, y) =>
        match decideEq a b with
        | .no refute => .no (fun p => refute (Identity.cong Prod.fst p))
        | .yes px =>
            match decideEq x y with
            | .no refute => .no (fun p => refute (Identity.cong Prod.snd p))
            | .yes py => .yes (Identity.pair px py)

def list [DecEq α] : (xs ys : List α) → Dec (xs ≡ ys)
  | [], [] => .yes .refl
  | [], _ :: _ => .no (fun p => Identity.transport
      (fun l => match l with | [] => Unit | _ :: _ => Empty) p ())
  | _ :: _, [] => .no (fun p => Identity.transport
      (fun l => match l with | [] => Empty | _ :: _ => Unit) p ())
  | x :: xs, y :: ys =>
      match decideEq x y with
      | .no refute => .no (fun p => refute (Identity.cong (fun l => l.headD x) p))
      | .yes px =>
          match list xs ys with
          | .no refute => .no (fun p => refute (Identity.cong List.tail p))
          | .yes pxs => .yes (Identity.cong₂ List.cons px pxs)

instance [DecEq α] : DecEq (List α) := ⟨list⟩

end DecEq

end Prelude
