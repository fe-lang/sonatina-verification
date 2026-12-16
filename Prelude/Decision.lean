import Init

/-!
# Decisions with evidence in `Type`

`Dec α` is a decision of a `Type`-valued family: a witness, or a refutation (`Refute α`).
For `Prop`-valued equalities and predicates, use Lean's built-in `Decidable` and `DecidableEq`.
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

/-- The decision of the lift of a decidable proposition. -/
def ofDecidable (p : Prop) [Decidable p] : Dec (PLift p) :=
  if h : p then .yes ⟨h⟩ else .no (fun x => (h x.down).elim)

end Dec

end Prelude
