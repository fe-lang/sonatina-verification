import Prelude.Identity

/-!
# Proof-relevant separation algebras

A proof-relevant separation algebra (PRSA) on a carrier `A : Type u` is a commutative partial monoid
whose operation is a ternary relation with values in `Type u`. An element of `Sep a b c` is one way
to compose `a` and `b` into `c`. The relation is not functional: `a` and `b` can compose into
different elements, and `Sep a b c` can have different elements.

The laws are the left identity, its inverse, commutativity, and associativity, relative to an
equivalence `Eqv` of the carrier with values in `Type u`. The composition respects the equivalence
in its three positions.

A PRSA gives a separation logic on predicates `A → Type v`: `PRSA.Emp` is the unit predicate,
`PRSA.Star P Q` is the separating conjunction (with commutativity, associativity, monotonicity,
and `Emp` unit laws for `RespectsEqv` predicates), and `PRSA.Wand P Q` is separating implication
(`-★`). In `PRSA.Conj` the right predicate depends on the left witness. `PRSA.DWand` lets
the result depend on the entire conjunction. General instances cover `PUnit`, products `A × B`, single-owner `Option` cells
(`PRSA.Join`), and dependent function spaces (`PRSA.pi`).

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021: §4.1 for the algebras, and §4.2 for the predicates.
A. J. Rouvoet, "Correct by Construction Language Implementations", PhD dissertation,
TU Delft, 2021, p. 96, Figure 4.8 for `Conj`.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v w z v' w'

namespace Prelude

/-- A proof-relevant separation algebra on `A`, with its laws relative to an equivalence. -/
class PRSA (A : Type u) where
  /-- The equivalence of the carrier. -/
  Eqv : A → A → Type u
  /-- Each element is equivalent to itself. -/
  eqvRefl : (a : A) → Eqv a a
  /-- The inverse of an equivalence. -/
  eqvSymm : {a b : A} → Eqv a b → Eqv b a
  /-- The composite of two equivalences. -/
  eqvTrans : {a b c : A} → Eqv a b → Eqv b c → Eqv a c
  /-- The ways to compose two elements into a third. -/
  Sep : A → A → A → Type u
  /-- The unit of the composition. -/
  unit : A
  /-- Each element is a composite of the unit and itself. -/
  idLeft : (a : A) → Sep unit a a
  /-- A composite of the unit and an element is equivalent to that element. -/
  idLeftInv : {a b : A} → Sep unit a b → Eqv a b
  /-- A composition of two elements is a composition in the other order. -/
  comm : {a b c : A} → Sep a b c → Sep b a c
  /-- Lazy middle composite for associativity (thunked inputs let `pi`/`cell` avoid forcing inner
  witnesses). -/
  assocMid : {a b ab c abc : A} → (Unit → Sep a b ab) → (Unit → Sep ab c abc) → A
  /-- Lazy outer witness for associativity. -/
  assocOuter : {a b ab c abc : A} → (σ₁ : Unit → Sep a b ab) → (σ₂ : Unit → Sep ab c abc) →
      Sep a (assocMid σ₁ σ₂) abc
  /-- Lazy inner witness for associativity. -/
  assocInner : {a b ab c abc : A} → (σ₁ : Unit → Sep a b ab) → (σ₂ : Unit → Sep ab c abc) →
      Sep b c (assocMid σ₁ σ₂)
  /-- Associativity: a composition of `a` and `b` into `ab`, and a composition of `ab` and `c`
  into `abc`, give a composite `bc` of `b` and `c`, and a composition of `a` and `bc` into
  `abc`. -/
  assoc : {a b ab c abc : A} → Sep a b ab → Sep ab c abc → (bc : A) × Sep a bc abc × Sep b c bc :=
    fun σ₁ σ₂ =>
      ⟨assocMid (fun _ => σ₁) (fun _ => σ₂),
        assocOuter (fun _ => σ₁) (fun _ => σ₂),
        assocInner (fun _ => σ₁) (fun _ => σ₂)⟩
  /-- The composition respects the equivalence in its three positions. -/
  resp : {a a' b b' c c' : A} → Eqv a a' → Eqv b b' → Eqv c c' → Sep a b c → Sep a' b' c'

namespace PRSA

variable {A : Type u} [PRSA A]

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

/-- Lazy left-associative middle composite. -/
def assocLeftMid {a b c bc abc : A} (σ₁ : Unit → Sep a bc abc) (σ₂ : Unit → Sep b c bc) : A :=
  assocMid (fun _ => comm (σ₂ ())) (fun _ => comm (σ₁ ()))

/-- Lazy left-associative outer witness `Sep a b ab`. -/
def assocLeftOuter {a b c bc abc : A} (σ₁ : Unit → Sep a bc abc) (σ₂ : Unit → Sep b c bc) :
    Sep a b (assocLeftMid σ₁ σ₂) :=
  comm (assocInner (fun _ => comm (σ₂ ())) (fun _ => comm (σ₁ ())))

/-- Lazy left-associative inner witness `Sep ab c abc`. -/
def assocLeftInner {a b c bc abc : A} (σ₁ : Unit → Sep a bc abc) (σ₂ : Unit → Sep b c bc) :
    Sep (assocLeftMid σ₁ σ₂) c abc :=
  comm (assocOuter (fun _ => comm (σ₂ ())) (fun _ => comm (σ₁ ())))

/-! ### Predicates -/

/-- The predicate of the unit: the elements equivalent to the unit. -/
def Emp : A → Type u :=
  fun a => Eqv a unit

/-- A predicate respects the carrier equivalence `Eqv`. -/
abbrev RespectsEqv (P : A → Type v) : Type (max u v) :=
  {a b : A} → Eqv a b → P a → P b

/-- The separating conjunction of `P` and `Q` at `a`: a composition of two parts into `a`, with
`P` at the left part and `Q` at the right part. -/
structure Star (P : A → Type v) (Q : A → Type w) (a : A) : Type (max u v w) where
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

variable {P : A → Type v} {Q : A → Type w} {a : A}

/-- The separating conjunction is commutative. -/
def comm (s : Star P Q a) : Star Q P a :=
  { px := s.qx, sep := PRSA.comm s.sep, qx := s.px }

/-- The separating conjunction is associative (left-to-right). -/
def assoc {R : A → Type z} (s : Star (Star P Q) R a) : Star P (Star Q R) a :=
  { left := s.px.left
    right := PRSA.assocMid (fun _ => s.px.sep) (fun _ => s.sep)
    px := s.px.px
    sep := PRSA.assocOuter (fun _ => s.px.sep) (fun _ => s.sep)
    qx :=
      { left := s.px.right
        right := s.right
        px := s.px.qx
        sep := PRSA.assocInner (fun _ => s.px.sep) (fun _ => s.sep)
        qx := s.qx } }

/-- The separating conjunction is associative (right-to-left). -/
def assocLeft {R : A → Type z} (s : Star P (Star Q R) a) : Star (Star P Q) R a :=
  { left := PRSA.assocLeftMid (fun _ => s.sep) (fun _ => s.qx.sep)
    right := s.qx.right
    px :=
      { left := s.left
        right := s.qx.left
        px := s.px
        sep := PRSA.assocLeftOuter (fun _ => s.sep) (fun _ => s.qx.sep)
        qx := s.qx.px }
    sep := PRSA.assocLeftInner (fun _ => s.sep) (fun _ => s.qx.sep)
    qx := s.qx.qx }

/-- Swap the first two predicates in a three-way separating conjunction. -/
def swap {R : A → Type z} (s : Star P (Star Q R) a) : Star Q (Star P R) a :=
  assoc (Star.assocLeft s |> fun s' => { px := s'.px.comm, sep := s'.sep, qx := s'.qx })

/-- The separating conjunction is monotone in its two predicates. -/
def map {P' : A → Type v'} {Q' : A → Type w'} (f : {b : A} → P b → P' b)
    (g : {b : A} → Q b → Q' b) (s : Star P Q a) : Star P' Q' a :=
  { px := f s.px, sep := s.sep, qx := g s.qx }

/-- Introduce `Emp` on the left of a predicate. -/
def introEmpLeft (p : P a) : Star (Emp (A := A)) P a :=
  { px := eqvRefl unit, sep := idLeft a, qx := p }

/-- Introduce `Emp` on the right of a predicate. -/
def introEmpRight (p : P a) : Star P (Emp (A := A)) a :=
  { px := p, sep := idRight a, qx := eqvRefl unit }

/-- Eliminate `Emp` on the left when `P` respects `Eqv`. -/
def elimEmpLeft (respP : RespectsEqv P) (s : Star (Emp (A := A)) P a) : P a :=
  respP (idLeftInv (PRSA.resp s.px (eqvRefl s.right) (eqvRefl a) s.sep)) s.qx

/-- Eliminate `Emp` on the right when `P` respects `Eqv`. -/
def elimEmpRight (respP : RespectsEqv P) (s : Star P (Emp (A := A)) a) : P a :=
  elimEmpLeft respP s.comm

/-- `Star P Q` unconditionally respects the carrier equivalence `Eqv`. -/
def resp : RespectsEqv (Star P Q) :=
  fun e s => { px := s.px, sep := PRSA.resp (eqvRefl s.left) (eqvRefl s.right) e s.sep, qx := s.qx }

end Star

/-- Separating implication (magic wand): given any disjoint `P`-resource that composes with `a`
into `c`, yields `Q c`. -/
def Wand (P : A → Type v) (Q : A → Type w) (a : A) : Type (max u v w) :=
  {b c : A} → Sep a b c → P b → Q c

namespace Wand

variable {P : A → Type v} {Q : A → Type w} {R : A → Type z}

/-- Modus ponens for separating implication along a composition `Sep a b c`. -/
def apply {a b c : A} (w : Wand P Q a) (σ : Sep a b c) (p : P b) : Q c :=
  w σ p

/-- Currying for `Star` into `Wand`. -/
def curry (f : {c : A} → Star P Q c → R c) {a : A} (p : P a) : Wand Q R a :=
  fun σ q => f { px := p, sep := σ, qx := q }

/-- Uncurrying `Wand` over `Star`. -/
def uncurry (f : {a : A} → P a → Wand Q R a) {c : A} (s : Star P Q c) : R c :=
  f s.px s.sep s.qx

/-- `Wand P Q` unconditionally respects the carrier equivalence `Eqv`. -/
def resp : RespectsEqv (Wand P Q) :=
  fun {_ _} e w {_ c} σ p => w (PRSA.resp (eqvSymm e) (eqvRefl _) (eqvRefl c) σ) p

end Wand

/-! ### Dependent separating conjunction and implication -/

/-- The first witness determines the predicate required of the second resource. -/
structure Conj (P : A → Type v) (Q : {a : A} → P a → A → Type w) (c : A) where
  {left : A}
  {right : A}
  px : P left
  sep : Sep left right c
  qx : Q px right

section Dependent

variable {P : A → Type v} {Q : {a : A} → P a → A → Type w}
  {D : (c : A) → Conj P Q c → Type z}

/-- The result can inspect both witnesses and the particular way their resources compose. -/
def DWand (D : (c : A) → Conj P Q c → Type z) {a : A} (p : P a) :=
  {b c : A} → (σ : Sep a b c) → (q : Q p b) →
    D c { px := p, sep := σ, qx := q }

namespace DWand

def curry (f : (c : A) → (s : Conj P Q c) → D c s) {a : A} (p : P a) : DWand D p :=
  fun σ q => f _ { px := p, sep := σ, qx := q }

def uncurry (g : {a : A} → (p : P a) → DWand D p)
    (c : A) (s : Conj P Q c) : D c s :=
  g s.px s.sep s.qx

def uncurryCurry (f : (c : A) → (s : Conj P Q c) → D c s) (c : A) (s : Conj P Q c) :
    uncurry (curry f) c s ≡ f c s := .refl

def curryUncurry (g : {a : A} → (p : P a) → DWand D p) {a b c : A}
    (p : P a) (σ : Sep a b c) (q : Q p b) :
    curry (uncurry g) p σ q ≡ g p σ q := .refl

end DWand

end Dependent

/-! ### Trivial and product algebras -/

/-- The trivial algebra on `PUnit`. -/
instance punit : PRSA PUnit.{u + 1} where
  Eqv _ _ := PUnit.{u + 1}
  eqvRefl _ := .unit
  eqvSymm _ := .unit
  eqvTrans _ _ := .unit
  Sep _ _ _ := PUnit.{u + 1}
  unit := .unit
  idLeft _ := .unit
  idLeftInv _ := .unit
  comm _ := .unit
  assoc _ _ := ⟨.unit, .unit, .unit⟩
  assocMid _ _ := .unit
  assocOuter _ _ := .unit
  assocInner _ _ := .unit
  resp _ _ _ _ := .unit

/-- The product of two separation algebras. -/
instance prod {A : Type u} {B : Type v} [PRSA A] [PRSA B] : PRSA (A × B) where
  Eqv a b := Eqv a.1 b.1 × Eqv a.2 b.2
  eqvRefl a := (eqvRefl a.1, eqvRefl a.2)
  eqvSymm h := (eqvSymm h.1, eqvSymm h.2)
  eqvTrans h k := (eqvTrans h.1 k.1, eqvTrans h.2 k.2)
  Sep a b c := Sep a.1 b.1 c.1 × Sep a.2 b.2 c.2
  unit := (unit, unit)
  idLeft a := (idLeft a.1, idLeft a.2)
  idLeftInv σ := (idLeftInv σ.1, idLeftInv σ.2)
  comm σ := (comm σ.1, comm σ.2)
  assoc σ₁ σ₂ :=
    let r₁ := assoc σ₁.1 σ₂.1
    let r₂ := assoc σ₁.2 σ₂.2
    ⟨(r₁.1, r₂.1), (r₁.2.1, r₂.2.1), (r₁.2.2, r₂.2.2)⟩
  assocMid σ₁ σ₂ :=
    (assocMid (fun _ => (σ₁ ()).1) (fun _ => (σ₂ ()).1),
      assocMid (fun _ => (σ₁ ()).2) (fun _ => (σ₂ ()).2))
  assocOuter σ₁ σ₂ :=
    (assocOuter (fun _ => (σ₁ ()).1) (fun _ => (σ₂ ()).1),
      assocOuter (fun _ => (σ₁ ()).2) (fun _ => (σ₂ ()).2))
  assocInner σ₁ σ₂ :=
    (assocInner (fun _ => (σ₁ ()).1) (fun _ => (σ₂ ()).1),
      assocInner (fun _ => (σ₁ ()).2) (fun _ => (σ₂ ()).2))
  resp ea eb ec σ := (resp ea.1 eb.1 ec.1 σ.1, resp ea.2 eb.2 ec.2 σ.2)

/-! ### Cells with at most one owner -/

/-- The compositions of two cells with at most one owner. A cell with no owner and a cell
compose into that cell, and two owned cells do not compose. -/
def Join {α : Type u} : Option α → Option α → Option α → Type u
  | none, b, c => b ≡ c
  | some a, none, c => some a ≡ c
  | some _, some _, _ => PEmpty.{u + 1}

namespace Join

variable {α : Type u}

/-- An owned cell and a cell with no owner compose into the owned cell. -/
def owned (x : α) : Join (some x) none (some x) := .refl

/-- A composition into `none` requires both cells to be `none`. -/
def empty : {a b : Option α} → Join a b none → (a ≡ none) × (b ≡ none)
  | none, none, p => (.refl, p)
  | none, some _, p => (Identity.noneNotSome p.symm).elim
  | some _, none, p => (Identity.noneNotSome p.symm).elim
  | some _, some _, h => h.elim

/-- Two owned cells never compose. -/
def exclusive {x y : α} {c : Option α} (h : Join (some x) (some y) c) : Empty :=
  h.elim

/-- `Join` is deterministic in its composite cell. -/
def det : {a b c d : Option α} → Join a b c → Join a b d → c ≡ d
  | none, _, _, _, h₁, h₂ => h₁.symm.trans h₂
  | some _, none, _, _, h₁, h₂ => h₁.symm.trans h₂
  | some _, some _, _, _, h₁, _ => h₁.elim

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

/-- Lazy middle cell for associativity (inspects only the left option, avoiding inner calls). -/
def assocMid {a b ab c abc : Option α} (_ : Unit → Join a b ab) (_ : Unit → Join ab c abc) :
    Option α :=
  match a with
  | none => abc
  | some _ => none

/-- Lazy outer witness for cell associativity. -/
def assocOuter : {a b ab c abc : Option α} →
    (σ₁ : Unit → Join a b ab) → (σ₂ : Unit → Join ab c abc) →
    Join a (assocMid σ₁ σ₂) abc
  | none, _, _, _, _, _, _ => .refl
  | some _, none, _, none, abc, σ₁, σ₂ =>
      Identity.transport (fun x => Join x none abc) (σ₁ ()).symm (σ₂ ())
  | some _, none, _, some y, abc, σ₁, σ₂ =>
      (Identity.transport (fun x => Join x (some y) abc) (σ₁ ()).symm (σ₂ ())).elim
  | some _, some _, _, _, _, σ₁, _ => (σ₁ ()).elim

/-- Lazy inner witness for cell associativity. -/
def assocInner : {a b ab c abc : Option α} →
    (σ₁ : Unit → Join a b ab) → (σ₂ : Unit → Join ab c abc) →
    Join b c (assocMid σ₁ σ₂)
  | none, _, _, c, abc, σ₁, σ₂ =>
      Identity.transport (fun x => Join x c abc) (σ₁ ()).symm (σ₂ ())
  | some _, none, _, none, _, _, _ => .refl
  | some _, none, _, some y, abc, σ₁, σ₂ =>
      (Identity.transport (fun x => Join x (some y) abc) (σ₁ ()).symm (σ₂ ())).elim
  | some _, some _, _, _, _, σ₁, _ => (σ₁ ()).elim

/-- The composition of cells respects the identity in its three positions. -/
def resp {a a' b b' c c' : Option α} (ea : a ≡ a') (eb : b ≡ b') (ec : c ≡ c')
    (h : Join a b c) : Join a' b' c' :=
  Identity.transport (fun x => Join x b' c') ea
    (Identity.transport (fun x => Join a x c') eb (Identity.transport (Join a b) ec h))

end Join

/-- The algebra of a cell with at most one owner. Its equivalence is the identity, and its unit
is the cell with no owner. -/
instance cell {α : Type u} : PRSA (Option α) where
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
  assocMid := Join.assocMid
  assocOuter := Join.assocOuter
  assocInner := Join.assocInner
  resp := Join.resp

/-! ### Dependent functions -/

/-- The algebra of the dependent functions to a family of algebras, with the equivalence, the
composition, and the unit at each index. -/
instance pi {ι : Type u} {B : ι → Type v} [(i : ι) → PRSA (B i)] : PRSA ((i : ι) → B i) where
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
    ⟨fun i => assocMid (fun _ => σ₁ i) (fun _ => σ₂ i),
      fun i => assocOuter (fun _ => σ₁ i) (fun _ => σ₂ i),
      fun i => assocInner (fun _ => σ₁ i) (fun _ => σ₂ i)⟩
  assocMid σ₁ σ₂ i := assocMid (fun _ => σ₁ () i) (fun _ => σ₂ () i)
  assocOuter σ₁ σ₂ i := assocOuter (fun _ => σ₁ () i) (fun _ => σ₂ () i)
  assocInner σ₁ σ₂ i := assocInner (fun _ => σ₁ () i) (fun _ => σ₂ () i)
  resp ea eb ec σ i := resp (ea i) (eb i) (ec i) (σ i)

end PRSA

end Prelude
