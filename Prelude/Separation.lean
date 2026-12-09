import Prelude.Identity

/-!
# Proof-relevant separation algebras

A proof-relevant separation algebra (PRSA) on a carrier `A` is a commutative partial monoid whose
operation is a ternary relation with values in `Type`. An element of `Sep a b c` is one way to
compose `a` and `b` into `c`. The relation is not functional: `a` and `b` can compose into
different elements, and `Sep a b c` can have different elements.

The laws are the left identity, its inverse, commutativity, and associativity, relative to an
equivalence `Eqv` of the carrier with values in `Type`. The composition respects the equivalence
in its three positions.

A PRSA gives a separation logic on the predicates `A → Type`. `PRSA.Emp` is the predicate of the
unit, and `PRSA.Star P Q` is the separating conjunction: a composition of two parts with `P` at
the left part and `Q` at the right part. `PRSA.Star.comm` and `PRSA.Star.assoc` are the laws of
the conjunction, and `PRSA.Star.map` is its monotonicity in the two predicates, the frame rule
of the algebra.

Two algebras are general. A cell with at most one owner is an `Option`: `PRSA.Join a b c` is
the composition of two cells, where a cell with no owner composes with each cell and two owned
cells do not compose. A family of algebras gives the algebra of its dependent functions, with
the composition and the equivalence at each index. A partial map with one owner of each key
is a function to cells, and its equivalence is the identity of the cells at each key.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021: §4.1 for the algebras, and §4.2 for the predicates.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Prelude

/-- A proof-relevant separation algebra on `A`, with its laws relative to an equivalence. -/
class PRSA (A : Type) where
  /-- The equivalence of the carrier. -/
  Eqv : A → A → Type
  /-- Each element is equivalent to itself. -/
  eqvRefl : (a : A) → Eqv a a
  /-- The inverse of an equivalence. -/
  eqvSymm : {a b : A} → Eqv a b → Eqv b a
  /-- The composite of two equivalences. -/
  eqvTrans : {a b c : A} → Eqv a b → Eqv b c → Eqv a c
  /-- The ways to compose two elements into a third. -/
  Sep : A → A → A → Type
  /-- The unit of the composition. -/
  unit : A
  /-- Each element is a composite of the unit and itself. -/
  idLeft : (a : A) → Sep unit a a
  /-- A composite of the unit and an element is equivalent to that element. -/
  idLeftInv : {a b : A} → Sep unit a b → Eqv a b
  /-- A composition of two elements is a composition in the other order. -/
  comm : {a b c : A} → Sep a b c → Sep b a c
  /-- Associativity: a composition of `a` and `b` into `ab`, and a composition of `ab` and `c`
  into `abc`, give a composite `bc` of `b` and `c`, and a composition of `a` and `bc` into
  `abc`. -/
  assoc : {a b ab c abc : A} → Sep a b ab → Sep ab c abc → (bc : A) × Sep a bc abc × Sep b c bc
  /-- The composition respects the equivalence in its three positions. -/
  resp : {a a' b b' c c' : A} → Eqv a a' → Eqv b b' → Eqv c c' → Sep a b c → Sep a' b' c'

namespace PRSA

variable {A : Type} [PRSA A]

/-! ### Derived laws -/

/-- Each element is a composite of itself and the unit. -/
def idRight (a : A) : Sep a unit a :=
  comm (idLeft a)

/-- A composite of an element and the unit is equivalent to that element. -/
def idRightInv {a b : A} (σ : Sep a unit b) : Eqv a b :=
  idLeftInv (comm σ)

/-- Associativity in the other direction. -/
def assocLeft {a b c bc abc : A} (σ₁ : Sep a bc abc) (σ₂ : Sep b c bc) :
    (ab : A) × Sep a b ab × Sep ab c abc :=
  match assoc (comm σ₂) (comm σ₁) with
  | ⟨ab, τ₁, τ₂⟩ => ⟨ab, comm τ₂, comm τ₁⟩

/-! ### Predicates -/

/-- The predicate of the unit: the elements equivalent to the unit. -/
def Emp : A → Type :=
  fun a => Eqv a unit

/-- The separating conjunction of `P` and `Q` at `a`: a composition of two parts into `a`, with
`P` at the left part and `Q` at the right part. -/
structure Star (P Q : A → Type) (a : A) : Type where
  /-- The left part. -/
  {left : A}
  /-- The right part. -/
  {right : A}
  /-- The predicate `P` at the left part. -/
  px : P left
  /-- The composition of the two parts. -/
  sep : Sep left right a
  /-- The predicate `Q` at the right part. -/
  qx : Q right

namespace Star

variable {P P' Q Q' R : A → Type} {a : A}

/-- The separating conjunction is commutative. -/
def comm (s : Star P Q a) : Star Q P a :=
  { px := s.qx, sep := PRSA.comm s.sep, qx := s.px }

/-- The separating conjunction is associative. -/
def assoc (s : Star (Star P Q) R a) : Star P (Star Q R) a :=
  match PRSA.assoc s.px.sep s.sep with
  | ⟨_, τ₁, τ₂⟩ => { px := s.px.px, sep := τ₁, qx := { px := s.px.qx, sep := τ₂, qx := s.qx } }

/-- The separating conjunction is monotone in its two predicates. -/
def map (f : {b : A} → P b → P' b) (g : {b : A} → Q b → Q' b) (s : Star P Q a) :
    Star P' Q' a :=
  { px := f s.px, sep := s.sep, qx := g s.qx }

end Star

/-! ### Cells with at most one owner -/

/-- The compositions of two cells with at most one owner. A cell with no owner and a cell
compose into that cell, and two owned cells do not compose. -/
def Join {α : Type} : Option α → Option α → Option α → Type
  | none, b, c => b ≡ c
  | some a, none, c => some a ≡ c
  | some _, some _, _ => Empty

namespace Join

variable {α : Type}

/-- An owned cell and a cell with no owner compose into the owned cell. -/
def owned (x : α) : Join (some x) none (some x) := .refl

/-- A composition of two cells is a composition in the other order. -/
def comm : {a b c : Option α} → Join a b c → Join b a c
  | none, none, _, h => h
  | none, some _, _, h => h
  | some _, none, _, h => h
  | some _, some _, _, h => h.elim

/-- The associativity of the composition of cells. -/
def assoc : {a b ab c abc : Option α} → Join a b ab → Join ab c abc →
    (bc : Option α) × Join a bc abc × Join b c bc
  | none, _, _, c, abc, h₁, h₂ =>
      ⟨abc, .refl, Identity.transport (fun x => Join x c abc) h₁.symm h₂⟩
  | some _, none, _, none, abc, h₁, h₂ =>
      ⟨none, Identity.transport (fun x => Join x none abc) h₁.symm h₂, .refl⟩
  | some _, none, _, some y, abc, h₁, h₂ =>
      (Identity.transport (fun x => Join x (some y) abc) h₁.symm h₂).elim
  | some _, some _, _, _, _, h₁, _ => h₁.elim

/-- The composition of cells respects the identity in its three positions. -/
def resp {a a' b b' c c' : Option α} (ea : a ≡ a') (eb : b ≡ b') (ec : c ≡ c')
    (h : Join a b c) : Join a' b' c' :=
  Identity.transport (fun x => Join x b' c') ea
    (Identity.transport (fun x => Join a x c') eb (Identity.transport (Join a b) ec h))

end Join

/-- The algebra of a cell with at most one owner. Its equivalence is the identity, and its unit
is the cell with no owner. -/
instance cell {α : Type} : PRSA (Option α) where
  Eqv a b := a ≡ b
  eqvRefl _ := .refl
  eqvSymm h := h.symm
  eqvTrans h k := h.trans k
  Sep := Join
  unit := none
  idLeft _ := .refl
  idLeftInv σ := σ
  comm := Join.comm
  assoc := Join.assoc
  resp := Join.resp

/-! ### Dependent functions -/

/-- The algebra of the dependent functions to a family of algebras, with the equivalence, the
composition, and the unit at each index. -/
instance pi {ι : Type} {B : ι → Type} [(i : ι) → PRSA (B i)] : PRSA ((i : ι) → B i) where
  Eqv p q := (i : ι) → Eqv (p i) (q i)
  eqvRefl p i := eqvRefl (p i)
  eqvSymm h i := eqvSymm (h i)
  eqvTrans h k i := eqvTrans (h i) (k i)
  Sep p q r := (i : ι) → Sep (p i) (q i) (r i)
  unit := fun _ => unit
  idLeft p i := idLeft (p i)
  idLeftInv σ i := idLeftInv (σ i)
  comm σ i := comm (σ i)
  assoc σ₁ σ₂ :=
    ⟨fun i => (assoc (σ₁ i) (σ₂ i)).1, fun i => (assoc (σ₁ i) (σ₂ i)).2.1,
      fun i => (assoc (σ₁ i) (σ₂ i)).2.2⟩
  resp ea eb ec σ i := resp (ea i) (eb i) (ec i) (σ i)

end PRSA

end Prelude
