import Prelude

/-!
# The separating conjunction over a list

In a proof-relevant separation algebra, `Stars P xs` is the separating conjunction of the
condition `P x` at each element `x` of a list: the unit condition at the empty list, and
`P x ∗ Stars P xs` at `x :: xs`. `Others P xs i` is the conjunction at each position other than
the position `i`.

- `Stars.focus` gives the condition at a position and the conditions at the other positions,
  and `Stars.unfocus` gives the conjunction over the list from them (round-tripping up to
  `Identity` at `.here` via `Stars.unfocusFocus_here` and `Stars.focusUnfocus_here`; `.there`
  round-trips preserve element values on concrete algebras while general `Identity` would require
  associativity/commutativity coherence laws not assumed by minimal `PRSA`).
- `Stars.mapWith` and `Others.mapWith` map the condition at each element. The map of an element
  has a composition of the part of that element with a fixed part `l` that composes with the
  whole. A condition at `l` and the composition refute a condition of the element that does
  not separate from it.

The separating conjunction of the algebra is of Rouvoet, Krebbers, Visser, "Intrinsically Typed
Compilation with Nameless Labels", Proc. ACM Program. Lang. 5 (POPL), 2021, and the iterated
conjunction is of Reynolds, "Separation Logic: A Logic for Shared Mutable Data Structures",
LICS 2002.
-/

set_option autoImplicit false

universe u v w z w₁ w₂

namespace Sonatina

open Prelude
open scoped Prelude

variable {R : Type u} [PRSA R]

/-! ### Laws of the binary conjunction -/

section Binary

variable {A : R → Type w} {B : R → Type z} {A' : R → Type w₁} {B' : R → Type w₂} {a : R}

/-- A map of the two conditions of a conjunction, each with a composition of its part and a
fixed part that composes with the whole. -/
def starMapWith {l r : R} (σ : PRSA.Sep l r a)
    (f : {r₁ ab : R} → PRSA.Sep l r₁ ab → A r₁ → A' r₁)
    (g : {r₂ ab : R} → PRSA.Sep l r₂ ab → B r₂ → B' r₂) (h : PRSA.Star A B r) :
    PRSA.Star A' B' r :=
  { px := f (PRSA.assocLeftOuter (fun _ => σ) (fun _ => h.sep)) h.px, sep := h.sep,
    qx := g (PRSA.assocLeftOuter (fun _ => σ) (fun _ => PRSA.comm h.sep)) h.qx }

end Binary

/-! ### The conjunction over a list -/

variable {X : Type v}

/-- The separating conjunction of a condition at each element of a list. -/
def Stars (P : X → R → Type w) : List X → R → Type (max u w)
  | [] => fun r => ULift.{w} (PRSA.Emp r)
  | x :: xs => PRSA.Star (P x) (Stars P xs)

/-- The separating conjunction of the condition at each other position of a list. -/
def Others (P : X → R → Type w) : (xs : List X) → {x : X} → Elem x xs → R → Type (max u w)
  | [], _, i => fun _ => i.ofNil
  | y :: ys, _, i =>
      match i.uncons with
      | .inl _ => Stars P ys
      | .inr j => PRSA.Star (P y) (Others P ys j)

/-- The condition at a position, and the conditions at the other positions. -/
def Stars.focus (P : X → R → Type w) : (xs : List X) → {x : X} → (i : Elem x xs) → {a : R} →
    Stars P xs a → PRSA.Star (P x) (Others P xs i) a
  | [], _, i, _, _ => i.ofNil
  | y :: ys, _, i, a, h =>
      Elem.consCases (motive := fun c i => PRSA.Star (P c) (Others P (y :: ys) i) a) i h
        (fun _ j => PRSA.Star.swap { px := h.px, sep := h.sep, qx := Stars.focus P ys j h.qx })

/-- The conjunction over the list, from the condition at a position and the conditions at the
other positions. -/
def Stars.unfocus (P : X → R → Type w) : (xs : List X) → {x : X} → (i : Elem x xs) → {a : R} →
    PRSA.Star (P x) (Others P xs i) a → Stars P xs a
  | [], _, i, _, _ => i.ofNil
  | y :: ys, _, i, a, h =>
      Elem.consCases
        (motive := fun c i => PRSA.Star (P c) (Others P (y :: ys) i) a → Stars P (y :: ys) a) i
        (fun h => h)
        (fun _ j h =>
          let s := PRSA.Star.swap h
          { px := s.px, sep := s.sep, qx := Stars.unfocus P ys j s.qx })
        h

/-- Focusing and immediately refocusing the head element is the identity. -/
def Stars.unfocusFocus_here (P : X → R → Type w) (x : X) (xs : List X) {a : R}
    (h : Stars P (x :: xs) a) :
    Stars.unfocus P (x :: xs) .here (Stars.focus P (x :: xs) .here h) ≡ h :=
  .refl

/-- Refocusing and immediately focusing the head element is the identity. -/
def Stars.focusUnfocus_here (P : X → R → Type w) (x : X) (xs : List X) {a : R}
    (h : PRSA.Star (P x) (Others P (x :: xs) .here) a) :
    Stars.focus P (x :: xs) .here (Stars.unfocus P (x :: xs) .here h) ≡ h :=
  .refl

/-- A map of the condition at each element, with a composition of its part and a fixed
part. -/
def Stars.mapWith {P : X → R → Type w} {Q : X → R → Type z} {l : R}
    (f : (x : X) → {r ab : R} → PRSA.Sep l r ab → P x r → Q x r) :
    (xs : List X) → {r a : R} → PRSA.Sep l r a → Stars P xs r → Stars Q xs r
  | [], _, _, _, h => ⟨h.down⟩
  | x :: xs, _, _, σ, h =>
      starMapWith σ (fun τ px => f x τ px) (fun τ rest => Stars.mapWith f xs τ rest) h

/-- A map of the condition at each other position, with a composition of its part and a fixed
part. -/
def Others.mapWith {P : X → R → Type w} {Q : X → R → Type z} {l : R}
    (f : (x : X) → {r ab : R} → PRSA.Sep l r ab → P x r → Q x r) :
    (xs : List X) → {x : X} → (i : Elem x xs) → {r a : R} → PRSA.Sep l r a →
      Others P xs i r → Others Q xs i r
  | [], _, i, _, _, _, _ => i.ofNil
  | y :: ys, _, i, r, _, σ, h =>
      Elem.consCases (motive := fun _ i => Others P (y :: ys) i r → Others Q (y :: ys) i r) i
        (fun h => Stars.mapWith f ys σ h)
        (fun _ j h =>
          starMapWith σ (fun τ px => f y τ px)
            (fun τ rest => Others.mapWith f ys j τ rest) h)
        h

end Sonatina
