import Sonatina.Core.Contextual

/-!
# Sharing a continuation

Several imports of the same type may be routed to a common destination.
The port polynomial P describes data on wires. C describes an interpreted
call and its possible responses. No equation between these two types is assumed.

The proofs assume total providers and a single visit to an entry.
Feedback and lowering to machine instructions remain outside their scope.
-/

set_option autoImplicit false
set_option genInjectivity false

universe i j s p w z w' z' l r e f a o x k s' p'

namespace Sonatina.Sharing

open Prelude Prelude.Container Sonatina.Contextual

variable {I : Type i} {P : Container.{s', p'}} {C : Container.{s, p}}

/-- Control routing for any family of identical ports, with identity data wiring. -/
def merge (I : Type i) (P : Container.{s', p'}) : Hom (sigma (fun _ : I => P)) P :=
  Hom.copair fun _ => Hom.id P

theorem route (i : I) :
    (Hom.inj (fun _ : I => P) i).trans (merge I P) = Hom.id P := rfl

/-- The incoming occurrence survives only in the evidence. -/
def shared (S : I → DepPoly.{s, p, w, z} C) : DepPoly.{s, p, max i w, z} C where
  Pre x := (i : I) × (S i).Pre x
  Post x pre y := (S pre.1).Post x pre.2 y

variable {S : I → DepPoly.{s, p, w, z} C} {T : DepPoly.{s, p, w', z'} C}
  {k : Section C}

def gather (h : (i : I) → Evidence (S i) k) : Evidence (shared S) k :=
  fun x pre => h pre.1 x pre.2

def distribute (h : Evidence (shared S) k) (i : I) : Evidence (S i) k :=
  fun x c => h x ⟨i, c⟩

/-- Universal property for maps of specifications on a fixed interface. -/
def copair (f : (i : I) → DepPoly.Map (S i) T) : DepPoly.Map (shared S) T :=
  fun x c => f c.1 x c.2

def restrict (f : DepPoly.Map (shared S) T) (i : I) : DepPoly.Map (S i) T :=
  fun x c => f x ⟨i, c⟩

theorem restrictCopair (f : (i : I) → DepPoly.Map (S i) T) (i : I)
    (x : C.Shape) (c : (S i).Pre x) :
    restrict (copair f) i x c = f i x c := rfl

theorem copairRestrict (f : DepPoly.Map (shared S) T)
    (x : C.Shape) (c : (shared S).Pre x) :
    copair (restrict f) x c = f x c := rfl

section Groups

variable {J : Type j} (q : I → J) {bodies : J → Section C}

/-- A destination is responsible for exactly the sites routed to it. -/
def atLabel (s : I → DepPoly.{s, p, w, z} C) (j : J) :=
  shared (fun edge : { i : I // q i = j } => s edge.1)

def gatherAt (h : (i : I) → Evidence (S i) (bodies (q i))) (j : J) :
    Evidence (atLabel q S j) (bodies j) :=
  fun x pre =>
    let i := pre.1.1
    let proof := Eq.rec (motive := fun l _ => Evidence (S i) (bodies l)) (h i) pre.1.2
    proof x pre.2

def distributeAt (h : (j : J) → Evidence (atLabel q S j) (bodies j)) (i : I) :
    Evidence (S i) (bodies (q i)) :=
  fun x pre => h (q i) x ⟨⟨i, rfl⟩, pre⟩

end Groups

section Frame
variable {R : Type r} {E : Type e} [PRSA R]
  (s : I → DepPoly.{max s r, max p r e, w, z} (C.runtime R E)) (F : R → Type f)

/-- The original split, its two pieces, and the frame witness pass through unchanged. -/
def frameIn : DepPoly.Map ((shared s).frame F) (shared fun i => (s i).frame F) :=
  fun _ w => ⟨⟨w.px.1, { px := w.px.2, sep := w.sep, qx := w.qx }⟩, fun _ post => post⟩

def frameOut : DepPoly.Map (shared fun i => (s i).frame F) ((shared s).frame F) :=
  fun _ w => ⟨{ px := ⟨w.1, w.2.px⟩, sep := w.2.sep, qx := w.2.qx }, fun _ post => post⟩

theorem frameRound (x : (C.runtime R E).Shape) (c : ((shared s).frame F).Pre x) :
    DepPoly.Map.trans (frameIn s F) (frameOut s F) x c = DepPoly.Map.id _ x c := rfl

theorem sharedRound (x : (C.runtime R E).Shape)
    (c : (shared fun i => (s i).frame F).Pre x) :
    DepPoly.Map.trans (frameOut s F) (frameIn s F) x c = DepPoly.Map.id _ x c := rfl

end Frame

section Observations
variable {O : Type o}
  (A : I → C.Shape → Type a)
  (observe : I → (x : C.Shape) → C.Pos x → O)

/-- Each incoming edge has an admitted input and an enclosing observation. -/
def tests : Tests (I → Section C) O where
  Test := (i : I) × (x : C.Shape) × A i x
  observe t f := observe t.1 t.2.1 (f t.1 t.2.1)

/-- The source body at each site determines the required observation there. -/
def obligation (f : I → Section C) (i : I) : DepPoly.{s, p, a, 0} C where
  Pre := A i
  Post x _ y := PLift (observe i x (f i x) = observe i x y)

theorem sound (f : I → Section C) (body : Section C)
    (h : Evidence (shared (obligation A observe f)) body) :
    Equivalent (tests A observe) f (fun _ => body) :=
  fun t => (h t.2.1 ⟨t.1, t.2.2⟩).down

def complete (f : I → Section C) (body : Section C)
    (h : Equivalent (tests A observe) f (fun _ => body)) :
    Evidence (shared (obligation A observe f)) body :=
  fun x c => ⟨h ⟨c.1, x, c.2⟩⟩

end Observations

/-! ## A directed comparison of layouts at a fixed set of jump sites -/

/-- A choice of destinations and bodies. An arrow separately certifies a change of layout. -/
structure Layout (I : Type i) (C : Container.{s, p}) where
  Label : Type l
  target : I → Label
  body : Label → Section C

def Layout.run (d : Layout I C) (i : I) : Section C :=
  d.body (d.target i)

/-- The polynomial routing induced by a choice of destinations. -/
def routing {J : Type j} (q : I → J) (P : Container.{s', p'}) :
    Hom (sigma (fun _ : I => P)) (sigma (fun _ : J => P)) where
  shape a := ⟨q a.1, a.2⟩
  position _ := id

section Arrows

variable {O : Type o} {A : I → C.Shape → Type a}
  {observe : I → (x : C.Shape) → C.Pos x → O}

structure Arrow (A : I → C.Shape → Type a) (observe : I → (x : C.Shape) → C.Pos x → O)
    (d : Layout I C) (e : Layout I C) where
  onLabel : d.Label → e.Label
  commutes : ∀ i : I, onLabel (d.target i) = e.target i
  correct : Equivalent (tests A observe) d.run e.run

variable {d : Layout I C} {e : Layout I C} {f : Layout I C}

/-- The routing square commutes on every port, including all its data. -/
theorem Arrow.wire (a : Arrow A observe d e) (P : Container.{s', p'}) {X : Type x}
    (v : (sigma (fun _ : I => P)).Ext X) :
    (routing a.onLabel P).apply ((routing d.target P).apply v) =
      (routing e.target P).apply v :=
  congrArg (fun j : e.Label =>
    (⟨⟨j, v.1.2⟩, v.2⟩ : (sigma (fun _ : e.Label => P)).Ext X)) (a.commutes v.1.1)

def Arrow.identity (A : I → C.Shape → Type a) (obs : I → (x : C.Shape) → C.Pos x → O)
    (d : Layout I C) : Arrow A obs d d :=
  ⟨id, fun _ => rfl, .refl _ _⟩

def Arrow.trans (a : Arrow A observe d e) (b : Arrow A observe e f) : Arrow A observe d f :=
  ⟨b.onLabel ∘ a.onLabel,
    fun i => (congrArg b.onLabel (a.commutes i)).trans (b.commutes i),
    a.correct.trans b.correct⟩

def duplicated (old : I → Section C) : Layout I C := ⟨I, id, old⟩

def single (I : Type i) (body : Section C) : Layout I C :=
  ⟨Unit, fun _ => (), fun _ => body⟩

def share (old : I → Section C) (body : Section C)
    (h : Evidence (shared (obligation A observe old)) body) :
    Arrow A observe (duplicated old) (single I body) :=
  ⟨fun _ => (), fun _ => rfl, sound A observe old body h⟩

/-- A further merge must satisfy all the original sites that reach each new label. -/
def regroup (d : Layout I C) {J : Type j} (m : d.Label → J) (bodies : J → Section C)
    (h : (j : J) → Evidence (atLabel (m ∘ d.target) (obligation A observe d.run) j)
      (bodies j)) :
    Arrow A observe d ⟨J, m ∘ d.target, bodies⟩ :=
  ⟨m, fun _ => rfl, fun t =>
    (distributeAt (m ∘ d.target) (S := obligation A observe d.run) (bodies := bodies)
      h t.1 t.2.1 t.2.2).down⟩

end Arrows

/-! ## Selecting a single implementation for a family of obligations -/

variable {Code : Type k}

/-- Only the code determines the response. Evidence may depend on the incoming site. -/
structure Block (run : Code → Section C) (spec : DepPoly.{s, p, w, z} C) where
  code : Code
  evidence : Evidence spec (run code)

variable {run : Code → Section C} {spec : DepPoly.{s, p, w, z} C}

/-- Change the obligations via a specification map, keeping the implementation. -/
def Block.adapt (f : DepPoly.Map T spec) (b : Block run spec) : Block run T :=
  ⟨b.code, fun x pre =>
    let w := f x pre
    w.2 _ (b.evidence x w.1)⟩

abbrev Selection (run : Code → Section C) (spec : DepPoly.{s, p, w, z} C) (pool : List Code) :=
  (b : Block run spec) × Elem b.code pool

/-- Given an exact checker, return a verified candidate or refute every candidate in the pool. -/
def select (check : (c : Code) → Dec (Evidence spec (run c))) :
    (pool : List Code) → Dec (Selection run spec pool)
  | [] => .no (fun w => w.2.ofNil)
  | c :: cs =>
    match check c with
    | .yes h => .yes ⟨⟨c, h⟩, .here⟩
    | .no bad =>
      match select check cs with
      | .yes w => .yes ⟨w.1, .there w.2⟩
      | .no rest => .no fun w =>
        match w.2.uncons with
        | .inl eq => bad (Eq.rec (motive := fun c _ => Evidence spec (run c)) w.1.evidence eq.down)
        | .inr tail => rest ⟨w.1, tail⟩

/-- Applying a selected block with the observational specification certifies the merge. -/
def Block.mergeArrow {O : Type o} {A : I → C.Shape → Type a}
    {observe : I → (x : C.Shape) → C.Pos x → O} {old : I → Section C}
    (b : Block run (shared (obligation A observe old))) :
    Arrow A observe (duplicated old) (single I (run b.code)) :=
  share old _ b.evidence

end Sonatina.Sharing
