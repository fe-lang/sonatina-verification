import Sonatina.Label

/-!
# The routes of labels along a composition of interfaces

A composition `Comp K₁ K₂ K` of two interfaces has the data of each binding, so a position of a
label in one interface has a position in another one:

* `Comp.entry`: a binder of the composite is a binder of one of the two parts.
* `Comp.exitLeft`, `Comp.exitRight`: a reference of one part is a reference of the composite,
  or a binder of the other part binds it.

The positions are elements of `Prelude.Elem`. A separation of bags gives the position in the
whole of a position of a part (`Sep.ofLeft`, `Sep.ofRight`), and the position in a part of a
position of the whole when each step of the separation has a part (`Sep.toPart`).

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021: §4.3 for the composition of interfaces and its
bindings.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude
open scoped Prelude

variable {α : Type}

/-! ### Positions along an insertion -/

/-- The new position of an insertion. -/
def Ins.new {x : α} : {xs ys : List α} → Ins x xs ys → Elem x ys
  | _, _, .here => .here
  | _, _, .there i => .there i.new

/-- A position of the list before an insertion, in the list after it. -/
def Ins.old {x y : α} : {xs ys : List α} → Ins x xs ys → Elem y xs → Elem y ys
  | _, _, .here, e => .there e
  | _, _, .there _, .here => .here
  | _, _, .there i, .there e => .there (i.old e)

/-- A position after an insertion is the new position, or a position of the list before. -/
def Ins.part {x : α} : {y : α} → {xs ys : List α} → Ins x xs ys → Elem y ys →
    (y ≡ x) ⊕ Elem y xs
  | _, _, _, .here, .here => .inl .refl
  | _, _, _, .here, .there e => .inr e
  | _, _, _, .there _, .here => .inr .here
  | _, _, _, .there i, .there e =>
    match i.part e with
    | .inl h => .inl h
    | .inr e' => .inr (.there e')

/-- A position of the list before an optional insertion, in the list after it. -/
def InsIf.old {x y : α} : {b : Bool} → {xs ys : List α} → InsIf x b xs ys → Elem y xs →
    Elem y ys
  | _, _, _, .skip, e => e
  | _, _, _, .ins i, e => i.old e

/-- A position after an optional insertion is the new position, or a position of the list
before. -/
def InsIf.part {x y : α} : {b : Bool} → {xs ys : List α} → InsIf x b xs ys → Elem y ys →
    (y ≡ x) ⊕ Elem y xs
  | _, _, _, .skip, e => .inr e
  | _, _, _, .ins i, e => i.part e

/-- The new position of an insertion whose flag is set. -/
def InsIf.new {x : α} : {xs ys : List α} → InsIf x true xs ys → Elem x ys
  | _, _, .ins i => i.new

/-! ### Positions along a separation of bags -/

namespace Sep

variable {ok : Bool → Bool → Bool}

/-- A position of the left part, in the whole. -/
def ofLeft {y : α} : {xs ys zs : List α} → Sep ok xs ys zs → Elem y xs → Elem y zs
  | _, _, _, .nil, e => e.ofNil
  | _, _, _, .cons _ il _ iw s, e =>
    match il.part e with
    | .inl h => Identity.transport (fun t => Elem t _) h.symm iw.new
    | .inr e' => iw.old (ofLeft s e')

/-- A position of the right part, in the whole. -/
def ofRight {y : α} : {xs ys zs : List α} → Sep ok xs ys zs → Elem y ys → Elem y zs
  | _, _, _, .nil, e => e.ofNil
  | _, _, _, .cons _ _ ir iw s, e =>
    match ir.part e with
    | .inl h => Identity.transport (fun t => Elem t _) h.symm iw.new
    | .inr e' => iw.old (ofRight s e')

/-- The part of the element of one step of a separation: the left part when its flag is set,
and the right part when the flag of the left part is not set. -/
def newPart {x : α} (h0 : ok false false = false) : {l r : Bool} → {xs xs' ys ys' : List α} →
    ok l r = true → InsIf x l xs xs' → InsIf x r ys ys' → Elem x xs' ⊕ Elem x ys'
  | true, _, _, _, _, _, _, il, _ => .inl il.new
  | false, true, _, _, _, _, _, _, ir => .inr ir.new
  | false, false, _, _, _, _, k, _, _ => Bool.noConfusion (h0.symm.trans k)

/-- A position of the whole, in one part, when each element of the whole is in a part. -/
def toPart (h0 : ok false false = false) {y : α} : {xs ys zs : List α} → Sep ok xs ys zs →
    Elem y zs → Elem y xs ⊕ Elem y ys
  | _, _, _, .nil, e => e.ofNil
  | _, _, _, .cons k il ir iw s, e =>
    match iw.part e with
    | .inl h => Identity.transport (fun t => Elem t _ ⊕ Elem t _) h.symm (newPart h0 k il ir)
    | .inr e' =>
      match toPart h0 s e' with
      | .inl a => .inl (il.old a)
      | .inr b => .inr (ir.old b)

end Sep

/-- A list with a permutation to the empty list has no position. -/
def Perm.noElem {y : α} : {xs : List α} → Perm xs [] → Elem y xs → Empty
  | _, .cons i _, _ => nomatch i
  | _, .nil, e => e.ofNil

/-- A position of a list of one element is at this element. -/
def singleElem {x y : α} (e : Elem y [x]) : y ≡ x :=
  match e.uncons with
  | .inl same => same
  | .inr e' => e'.ofNil

/-! ### The routes of a composition -/

namespace Comp

variable {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K)

/-- A binder of the composite is a binder of one part. -/
def entry {ℓ : α} (e : Elem ℓ K.exp) : Elem ℓ K₁.exp ⊕ Elem ℓ K₂.exp :=
  match Sep.toPart rfl σ.exp e with
  | .inl a => .inl (Sep.ofLeft σ.b₁.exp a)
  | .inr b => .inr (Sep.ofLeft σ.b₂.exp b)

/-- A reference of the first part is a reference of the composite, or a binder of the second
part binds it. -/
def exitLeft {ℓ : α} (e : Elem ℓ K₁.imp) : Elem ℓ K.imp ⊕ Elem ℓ K₂.exp :=
  match Sep.toPart rfl σ.b₂.imp e with
  | .inl a => .inl (Sep.ofLeft σ.imp a)
  | .inr b => .inr (Sep.ofRight σ.b₂.exp b)

/-- A reference of the second part is a reference of the composite, or a binder of the first
part binds it. -/
def exitRight {ℓ : α} (e : Elem ℓ K₂.imp) : Elem ℓ K.imp ⊕ Elem ℓ K₁.exp :=
  match Sep.toPart rfl σ.b₁.imp e with
  | .inl a => .inl (Sep.ofRight σ.imp a)
  | .inr b => .inr (Sep.ofRight σ.b₁.exp b)

end Comp

end Sonatina
