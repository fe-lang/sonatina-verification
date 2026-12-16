import Init

/-!
# Positions and environments over lists

Type-valued positions (`Elem a xs`) and dependent environments (`All P xs`) over ordinary Lean
lists. `All P xs` is stored as right-nested products without retaining runtime index fields.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v w

namespace Prelude

/-- A position occupied by `a`; repeated occurrences have distinct witnesses. -/
inductive Elem {α : Type u} (a : α) : List α → Type u where
  /-- The first position. -/
  | here {xs : List α} : Elem a (a :: xs)
  /-- A position of the tail. -/
  | there {b : α} {xs : List α} : Elem a xs → Elem a (b :: xs)

namespace Elem

variable {α : Type u} {a : α}

/-- The type of the case analysis of a position, as a function of its list. -/
def ConsCases (a : α) (zs : List α) : Elem a zs → Type (max u (w + 1)) :=
  List.casesOn (motive := fun zs => Elem a zs → Type (max u (w + 1))) zs (fun _ => PUnit)
    (fun b xs i => (motive : (c : α) → Elem c (b :: xs) → Type w) → motive b .here →
      ((c : α) → (j : Elem c xs) → motive c (.there j)) → motive a i)

def consCasesOn {zs : List α} (i : Elem a zs) : ConsCases.{u, w} a zs i :=
  Elem.casesOn (motive := fun zs i => ConsCases.{u, w} a zs i) i
    (fun _ here _ => here) (fun j _ _ there => there a j)

/-- The case analysis of a position of a nonempty list. -/
def consCases {b : α} {xs : List α} {motive : (c : α) → Elem c (b :: xs) → Type w}
    (i : Elem a (b :: xs)) (here : motive b .here)
    (there : (c : α) → (j : Elem c xs) → motive c (.there j)) : motive a i :=
  consCasesOn.{u, w} i motive here there

/-- A position of a nonempty list is the first position (with equality of the elements)
or a position of the tail. -/
def uncons {b : α} {xs : List α} (i : Elem a (b :: xs)) : PLift (a = b) ⊕ Elem a xs :=
  consCases (motive := fun c (_ : Elem c (b :: xs)) => PLift (c = b) ⊕ Elem c xs) i (.inl ⟨rfl⟩)
    (fun _ j => .inr j)

/-- A value of each type or proposition from a position of the empty list. -/
def ofNil {β : Sort w} (i : Elem a ([] : List α)) : β :=
  nomatch i

end Elem

/-- One value of `P a` for each element `a` of a list, stored as right-nested products without
retaining runtime index fields. -/
def All {α : Type u} (P : α → Type v) : List α → Type v
  | [] => PUnit.{v + 1}
  | a :: xs => P a × All P xs

namespace All

variable {α : Type u} {P : α → Type v} {Q : α → Type w}

/-- The empty environment. -/
abbrev nil : All P [] := PUnit.unit

/-- Prepend a value to an environment. -/
abbrev cons {a : α} {xs : List α} (x : P a) (rest : All P xs) : All P (a :: xs) :=
  (x, rest)

/-- The first value of an environment of a nonempty list. -/
def head {a : α} {xs : List α} (env : All P (a :: xs)) : P a :=
  env.1

/-- The other values of an environment of a nonempty list. -/
def tail {a : α} {xs : List α} (env : All P (a :: xs)) : All P xs :=
  env.2

/-- The value at a position. -/
def lookup {a : α} {xs : List α} (env : All P xs) (i : Elem a xs) : P a :=
  Elem.casesOn (motive := fun xs _ => All P xs → P a) i (fun env => env.1)
    (fun j env => lookup env.2 j) env

/-- The environment with the value of a function at each value. -/
def map (f : (a : α) → P a → Q a) : {xs : List α} → All P xs → All Q xs
  | [], _ => .nil
  | _ :: _, env => (f _ env.1, map f env.2)

end All

end Prelude
