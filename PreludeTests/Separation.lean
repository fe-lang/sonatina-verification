import Prelude
import Prelude.Container.Commute

/-! Checks for universe-polymorphic `PRSA`, `Wand`, `Emp` unit laws, `PRSA.prod`/`punit`,
`DepPoly.frame{Map,Assoc,AssocInv,EmpElim,EmpIntro}`, `ImplDep.{preMap,postMap,threadTrans}`,
`Evidence.frame`, `Loop.frame`, `Machine.exec`/`execEqRun`, `Machine.congruenceOn` (disjoint
writes up to `PRSA.Eqv` without `funext`), read-only `Copyable.bind`, executed framed runs by
`.refl`, and mixed-universe `DepPoly.invariant`/`ImplDep.thread`. -/

set_option autoImplicit false
set_option genInjectivity false

open Prelude Container
open scoped Prelude

namespace PreludeTests.Separation

open PRSA (Sep Star Join Wand)

/-! ### Universe-polymorphic `PRSA`, `Wand`, `Emp`, `prod`, `punit`, and `Join` -/

abbrev HighOpt (v : Nat) : Option Nat → Type 1
  | none => PEmpty.{2}
  | some w => ULift.{1} (w ≡ v)

def pairHighStar (n : Nat) :
    Star (fun x : Option Nat × Option Nat => HighOpt n x.1)
      (fun x : Option Nat × Option Nat => HighOpt (n + 1) x.2) (some n, some (n + 1)) :=
  { left := (some n, none), right := (none, some (n + 1)),
    px := ⟨.refl⟩, sep := (.refl, .refl), qx := ⟨.refl⟩ }

def typeCarrierEmp (α : Type) :
    Star (PRSA.Emp (A := Option Type)) (fun (o : Option Type) => o ≡ some α) (some α) :=
  Star.introEmpLeft (A := Option Type) (P := fun o => o ≡ some α) .refl

def prodPUnitSep (x : Option Nat) : Sep (none, PUnit.unit) (x, PUnit.unit) (x, PUnit.unit) :=
  PRSA.idLeft (x, (PUnit.unit : PUnit.{1}))

def starMapMixed {A : Option Nat → Type} {B : Option Nat → Type 1} {r : Option Nat}
    (s : Star A B r) : Star A (fun o => ULift.{1} (B o)) r :=
  Star.map id (fun x => ⟨x⟩) s

def starMapMixedId {A : Option Nat → Type} {B : Option Nat → Type 1} {r : Option Nat}
    (s : Star A B r) : Star.map _root_.id _root_.id s ≡ s :=
  .refl

def starSwapCheck {A B C : Option Nat → Type 1} {r : Option Nat} (h : Star A (Star B C) r) :
    Star B (Star A C) r :=
  Star.swap h

universe u v w z

def wandRoundTrip {A : Type u} [PRSA A] {P : A → Type v} {Q : A → Type w} {R : A → Type z}
    (f : {c : A} → Star P Q c → R c) {c : A} (s : Star P Q c) :
    Wand.uncurry (Wand.curry f) s ≡ f s :=
  .refl

def wandRespCheck {A : Type} [PRSA A] {P Q : A → Type} {a b : A} (e : PRSA.Eqv a b)
    (w : Wand P Q a) : Wand P Q b :=
  Wand.resp e w

namespace Dependent

abbrev Cells := Option Nat × Option Nat

def First (r : Cells) := (n : Nat) × PRSA.Eqv r (some n, none)

def Next {r : Cells} (p : First r) (s : Cells) := ULift.{1} (PRSA.Eqv s (none, some (p.1 + 1)))

def consecutive (n : Nat) : PRSA.Conj First Next (some n, some (n + 1)) :=
  { left := (some n, none), right := (none, some (n + 1)),
    px := ⟨n, .refl, .refl⟩, sep := (.refl, .refl), qx := ⟨.refl, .refl⟩ }

def output (c : Cells) (z : PRSA.Conj First Next c) :=
  c ≡ (some z.px.1, some (z.px.1 + 1))

def recombine (c : Cells) (z : PRSA.Conj First Next c) : output c z :=
  let σ := PRSA.resp z.px.2 z.qx.down (PRSA.eqvRefl c) z.sep
  Identity.cong₂ Prod.mk (Join.det σ.1 .refl) (Join.det σ.2 .refl)

def curryCells (n : Nat) :
    PRSA.DWand.curry (D := output) recombine (consecutive n).px
      (consecutive n).sep (consecutive n).qx ≡ .refl := .refl

variable {A : Type u} [PRSA A] {P : A → Type v} {Q : A → Type w} {S : A → Type z}

def ordinaryStar {a : A} :
    Star P Q a ≡ PRSA.Conj P (fun _ => Q) a := .refl

def ordinaryWand {a : A} (p : P a) :
    PRSA.DWand (Q := fun _ => Q) (fun c _ => S c) p ≡ Wand Q S a := .refl

/-- Dependent currying on an ordinary conjunction returns the very split supplied. -/
def currySplit {c : A} (s : Star P Q c) :
    PRSA.DWand.curry (Q := fun _ => Q) (D := fun t z => Sep z.left z.right t)
      (fun _ z => z.sep) s.px s.sep s.qx ≡ s.sep := .refl

end Dependent

def empUnitLaw (v : Nat) {c : Option Nat} (h : c ≡ some v) :
    Star.elimEmpLeft (fun {a b : Option Nat} (e : a ≡ b) p => e.symm.trans p)
      (Star.introEmpLeft h) ≡ h :=
  .refl

def joinEmptyCheck {a b : Option Nat} (j : Join a b none) : (a ≡ none) × (b ≡ none) :=
  Join.empty j

def joinExclCheck {x y : Nat} {c : Option Nat} (j : Join (some x) (some y) c) : Empty :=
  Join.exclusive j

def joinDetCheck {a b c d : Option Nat} (j₁ : Join a b c) (j₂ : Join a b d) : c ≡ d :=
  Join.det j₁ j₂

/-! ### Minimal two-cell machine: frame laws, `congruenceOn` without `funext`, and `threadTrans` -/

abbrev Cells : Type := Bool → Option Nat

inductive StoreOp : Type where
  | get (b : Bool)
  | put (b : Bool) (v : Nat)

abbrev Store : Container.{0, 0} where
  Shape := StoreOp
  Pos
    | .get _ => Nat
    | .put _ _ => PUnit.{1}

def putCell (v : Nat) (x : Option Nat) : Bool → Bool → Option Nat
  | true, true => some v
  | false, false => some v
  | true, false => x
  | false, true => x

def write (p : Cells) (b : Bool) (v : Nat) : Cells := fun c => putCell v (p c) b c

def writeEqv {p q : Cells} (e : PRSA.Eqv p q) (b : Bool) (v : Nat) :
    PRSA.Eqv (write p b v) (write q b v) :=
  fun c => match b, c with
    | true, true => .refl
    | false, false => .refl
    | true, false => e false
    | false, true => e true

def writeCommute (s : Cells) (v₁ v₂ : Nat) :
    PRSA.Eqv (write (write s true v₁) false v₂) (write (write s false v₂) true v₁)
  | true => .refl
  | false => .refl

def getOut (c : Option Nat) (p : Cells) : Unit ⊕ (Nat × Cells) :=
  match c with
  | some v => .inr (v, p)
  | none => .inl ()

def putOut (c : Option Nat) (p' : Cells) : Unit ⊕ (PUnit.{1} × Cells) :=
  match c with
  | some _ => .inr (⟨⟩, p')
  | none => .inl ()

def store : Machine Store Cells Unit
  | (.get b, p) => getOut (p b) p
  | (.put b v, p) => putOut (p b) (write p b v)

def storeOwns : DepPoly (Store.runtime Cells Unit) where
  Pre
    | (.get b, p) => (w : Nat) × (p b ≡ some w)
    | (.put b _, p) => (w : Nat) × (p b ≡ some w)
  Post
    | (.get b, _), pre => fun
        | .inl _ => Empty
        | .inr y => (y.1 ≡ pre.1) × (y.2 b ≡ some pre.1)
    | (.put b v, _), _ => fun
        | .inl _ => Empty
        | .inr y => y.2 b ≡ some v

def storeOwnsEmpElim : (storeOwns.frame (PRSA.Emp (A := Cells))).Map storeOwns :=
  storeOwns.frameEmpElim
    (fun op {_ _} e pre =>
      match op with
      | .get b => ⟨pre.1, (e b).symm.trans pre.2⟩
      | .put b _ => ⟨pre.1, (e b).symm.trans pre.2⟩)
    (fun op {_ _} _ {_ res} post =>
      match op, res with
      | .get _, .inl _ => post
      | .get _, .inr _ => post
      | .put _ _, .inl _ => post
      | .put _ _, .inr _ => post)

def storeOwnsEmpIntro : storeOwns.Map (storeOwns.frame (PRSA.Emp (A := Cells))) :=
  storeOwns.frameEmpIntro fun op =>
    match op with
    | .get b => fun _ _ _ {_ _} e post => (post.1, (e b).symm.trans post.2)
    | .put b _ => fun _ _ _ {_ _} e post => (e b).symm.trans post

def storeOwnsAssoc (F₁ : Cells → Type 1) (F₂ : Cells → Type) :
    ((storeOwns.frame F₁).frame F₂).Map (storeOwns.frame (Star F₁ F₂)) :=
  DepPoly.frameAssoc storeOwns F₁ F₂

def storeOwnsAssocInv (F₁ : Cells → Type 1) (F₂ : Cells → Type) :
    (storeOwns.frame (Star F₁ F₂)).Map ((storeOwns.frame F₁).frame F₂) :=
  DepPoly.frameAssocInv storeOwns F₁ F₂ fun σ₁ σ₂ b => Join.det (σ₁ b) (σ₂ b)

def OutcomeEqv {α : Type} : Unit ⊕ (α × Cells) → Unit ⊕ (α × Cells) → Type
  | .inl e₁, .inl e₂ => e₁ ≡ e₂
  | .inr y₁, .inr y₂ => (y₁.1 ≡ y₂.1) × PRSA.Eqv y₁.2 y₂.2
  | .inl _, .inr _ => Empty
  | .inr _, .inl _ => Empty

def outcomeEqvRefl {α : Type} : (o : Unit ⊕ (α × Cells)) → OutcomeEqv o o
  | .inl _ => .refl
  | .inr y => (.refl, PRSA.eqvRefl y.2)

def outcomeEqvSymm {α : Type} :
    {o₁ o₂ : Unit ⊕ (α × Cells)} → OutcomeEqv o₁ o₂ → OutcomeEqv o₂ o₁
  | .inl _, .inl _, e => e.symm
  | .inr _, .inr _, (e₁, e₂) => (e₁.symm, PRSA.eqvSymm e₂)

def outcomeEqvTrans {α : Type} :
    {o₁ o₂ o₃ : Unit ⊕ (α × Cells)} → OutcomeEqv o₁ o₂ → OutcomeEqv o₂ o₃ → OutcomeEqv o₁ o₃
  | .inl _, .inl _, .inl _, e₁, e₂ => e₁.trans e₂
  | .inr _, .inr _, .inr _, (a₁, b₁), (a₂, b₂) => (a₁.trans a₂, PRSA.eqvTrans b₁ b₂)

def getPreservesTrue (s : Cells) (inv : (w : Nat) × (s true ≡ some w)) : (c : Option Nat) →
    Sum.casesOn (motive := fun _ => Type) (getOut c s) (fun _ => PUnit)
      (fun next => (w : Nat) × (next.2 true ≡ some w))
  | none => .unit
  | some _ => inv

def putPreservesTrue (s : Cells) (inv : (w : Nat) × (s true ≡ some w)) (b : Bool) (v : Nat) :
    (c : Option Nat) →
      Sum.casesOn (motive := fun _ => Type) (putOut c (write s b v)) (fun _ => PUnit)
        (fun next => (w : Nat) × (next.2 true ≡ some w))
  | none => .unit
  | some _ =>
      match b with
      | true => ⟨v, .refl⟩
      | false => inv

def storePreservesTrue : store.PreservesInv (fun s => (w : Nat) × (s true ≡ some w)) :=
  fun a {s} inv =>
    match a with
    | .get b => getPreservesTrue s inv (s b)
    | .put b v => putPreservesTrue s inv b v (s b)

def eqvCong (α : Type) : Free.Congruence Store α :=
  store.congruenceOn (fun s => (w : Nat) × (s true ≡ some w)) storePreservesTrue
    OutcomeEqv outcomeEqvRefl outcomeEqvSymm outcomeEqvTrans

def runGetEqv {α : Type} (k : Nat → Free Store α) (b : Bool) (s₁ s₂ : Cells)
    (ih : (v : Nat) → OutcomeEqv (store.run (k v) s₁) (store.run (k v) s₂)) :
    (c : Option Nat) → s₁ b ≡ c → s₂ b ≡ c →
      OutcomeEqv
        ((Free.resume (E := Unit) k (getOut (s₁ b) s₁)).run store)
        ((Free.resume (E := Unit) k (getOut (s₂ b) s₂)).run store)
  | none, h₁, h₂ =>
      Identity.transport
        (fun c₁ =>
          OutcomeEqv ((Free.resume k (getOut c₁ s₁)).run store)
            ((Free.resume k (getOut (s₂ b) s₂)).run store))
        h₁.symm
        (Identity.transport
          (fun c₂ =>
            OutcomeEqv ((Free.resume k (getOut none s₁)).run store)
              ((Free.resume k (getOut c₂ s₂)).run store))
          h₂.symm .refl)
  | some v, h₁, h₂ =>
      Identity.transport
        (fun c₁ =>
          OutcomeEqv ((Free.resume k (getOut c₁ s₁)).run store)
            ((Free.resume k (getOut (s₂ b) s₂)).run store))
        h₁.symm
        (Identity.transport
          (fun c₂ =>
            OutcomeEqv ((Free.resume k (getOut (some v) s₁)).run store)
              ((Free.resume k (getOut c₂ s₂)).run store))
          h₂.symm (ih v))

def runPutEqv {α : Type} (k : PUnit.{1} → Free Store α) (b : Bool) (v : Nat) (s₁ s₂ : Cells)
    (ih : OutcomeEqv (store.run (k ⟨⟩) (write s₁ b v)) (store.run (k ⟨⟩) (write s₂ b v))) :
    (c : Option Nat) → s₁ b ≡ c → s₂ b ≡ c →
      OutcomeEqv
        ((Free.resume (E := Unit) k (putOut (s₁ b) (write s₁ b v))).run store)
        ((Free.resume (E := Unit) k (putOut (s₂ b) (write s₂ b v))).run store)
  | none, h₁, h₂ =>
      Identity.transport
        (fun c₁ =>
          OutcomeEqv ((Free.resume k (putOut c₁ (write s₁ b v))).run store)
            ((Free.resume k (putOut (s₂ b) (write s₂ b v))).run store))
        h₁.symm
        (Identity.transport
          (fun c₂ =>
            OutcomeEqv ((Free.resume k (putOut none (write s₁ b v))).run store)
              ((Free.resume k (putOut c₂ (write s₂ b v))).run store))
          h₂.symm .refl)
  | some _, h₁, h₂ =>
      Identity.transport
        (fun c₁ =>
          OutcomeEqv ((Free.resume k (putOut c₁ (write s₁ b v))).run store)
            ((Free.resume k (putOut (s₂ b) (write s₂ b v))).run store))
        h₁.symm
        (Identity.transport
          (fun c₂ =>
            OutcomeEqv ((Free.resume k (putOut (some _) (write s₁ b v))).run store)
              ((Free.resume k (putOut c₂ (write s₂ b v))).run store))
          h₂.symm ih)

def runEqv {α : Type} : (x : Free Store α) → {s₁ s₂ : Cells} → PRSA.Eqv s₁ s₂ →
    OutcomeEqv (store.run x s₁) (store.run x s₂)
  | .pure _, _, _, e => (.refl, e)
  | .request (.get b) k, s₁, s₂, e =>
      runGetEqv k b s₁ s₂ (fun v => runEqv (k v) e) (s₁ b) .refl (e b).symm
  | .request (.put b v) k, s₁, s₂, e =>
      runPutEqv k b v s₁ s₂ (runEqv (k ⟨⟩) (writeEqv e b v)) (s₁ b) .refl (e b).symm

abbrev afterPut {α : Type} (k : PUnit.{1} → Free Store α) (c : Option Nat) (p' : Cells) :
    Unit ⊕ (α × Cells) :=
  (Free.resume (E := Unit) k (putOut c p')).run store

def putPutCells {α : Type} (v₁ v₂ : Nat) (k : PUnit.{1} → PUnit.{1} → Free Store α) (s : Cells) :
    (c₁ c₂ : Option Nat) → s true ≡ c₁ → s false ≡ c₂ →
      OutcomeEqv
        (afterPut (fun a : PUnit.{1} => Free.request (C := Store) (StoreOp.put false v₂) fun b : PUnit.{1} => k a b)
          (s true) (write s true v₁))
        (afterPut (fun b : PUnit.{1} => Free.request (C := Store) (StoreOp.put true v₁) fun a : PUnit.{1} => k a b)
          (s false) (write s false v₂))
  | none, none, e₁, e₂ =>
      Identity.transport
        (fun c₁ =>
          OutcomeEqv
            (afterPut (fun a : PUnit.{1} => Free.request (C := Store) (StoreOp.put false v₂) fun b : PUnit.{1} => k a b)
              c₁ (write s true v₁))
            (afterPut (fun b : PUnit.{1} => Free.request (C := Store) (StoreOp.put true v₁) fun a : PUnit.{1} => k a b)
              (s false) (write s false v₂)))
        e₁.symm
        (Identity.transport
          (fun c₂ =>
            OutcomeEqv (.inl ())
              (afterPut (fun b : PUnit.{1} => Free.request (C := Store) (StoreOp.put true v₁) fun a : PUnit.{1} => k a b)
                c₂ (write s false v₂)))
          e₂.symm .refl)
  | none, some _, e₁, e₂ =>
      Identity.transport
        (fun c₂ =>
          OutcomeEqv
            (afterPut (fun a : PUnit.{1} => Free.request (C := Store) (StoreOp.put false v₂) fun b : PUnit.{1} => k a b)
              (s true) (write s true v₁))
            (afterPut (fun b : PUnit.{1} => Free.request (C := Store) (StoreOp.put true v₁) fun a : PUnit.{1} => k a b)
              c₂ (write s false v₂)))
        e₂.symm
        (Identity.transport
          (fun c₁ =>
            OutcomeEqv
              (afterPut (fun a : PUnit.{1} => Free.request (C := Store) (StoreOp.put false v₂) fun b : PUnit.{1} => k a b)
                c₁ (write s true v₁))
              (afterPut (fun a : PUnit.{1} => k a ⟨⟩) c₁ (write (write s false v₂) true v₁)))
          e₁.symm .refl)
  | some _, none, e₁, e₂ =>
      Identity.transport
        (fun c₁ =>
          OutcomeEqv
            (afterPut (fun a : PUnit.{1} => Free.request (C := Store) (StoreOp.put false v₂) fun b : PUnit.{1} => k a b)
              c₁ (write s true v₁))
            (afterPut (fun b : PUnit.{1} => Free.request (C := Store) (StoreOp.put true v₁) fun a : PUnit.{1} => k a b)
              (s false) (write s false v₂)))
        e₁.symm
        (Identity.transport
          (fun c₂ =>
            OutcomeEqv
              (afterPut (fun b : PUnit.{1} => k ⟨⟩ b) c₂ (write (write s true v₁) false v₂))
              (afterPut (fun b : PUnit.{1} => Free.request (C := Store) (StoreOp.put true v₁) fun a : PUnit.{1} => k a b)
                c₂ (write s false v₂)))
          e₂.symm .refl)
  | some _, some _, e₁, e₂ =>
      Identity.transport
        (fun c₁ =>
          OutcomeEqv
            (afterPut (fun a : PUnit.{1} => Free.request (C := Store) (StoreOp.put false v₂) fun b : PUnit.{1} => k a b)
              c₁ (write s true v₁))
            (afterPut (fun b : PUnit.{1} => Free.request (C := Store) (StoreOp.put true v₁) fun a : PUnit.{1} => k a b)
              (s false) (write s false v₂)))
        e₁.symm
        (Identity.transport
          (fun c₂ =>
            OutcomeEqv
              (afterPut (fun b : PUnit.{1} => k ⟨⟩ b) c₂ (write (write s true v₁) false v₂))
              (afterPut (fun b : PUnit.{1} => Free.request (C := Store) (StoreOp.put true v₁) fun a : PUnit.{1} => k a b)
                c₂ (write s false v₂)))
          e₂.symm
          (Identity.transport
            (fun c₁ =>
              OutcomeEqv
                (store.run (k ⟨⟩ ⟨⟩) (write (write s true v₁) false v₂))
                (afterPut (fun a : PUnit.{1} => k a ⟨⟩) c₁ (write (write s false v₂) true v₁)))
            e₁.symm (runEqv (k ⟨⟩ ⟨⟩) (writeCommute s v₁ v₂))))

def putPutCommute (v₁ v₂ : Nat) {α : Type} :
    (eqvCong α).Commute (StoreOp.put true v₁) (StoreOp.put false v₂) :=
  fun k s _ => putPutCells v₁ v₂ k s (s true) (s false) .refl .refl

/-! ### `ImplDep.threadTrans` across two framed implementations -/

abbrev Bump : Container.{0, 0} := ⟨Unit, fun _ => Nat⟩

def incFirst : Impl Bump Store := fun _ =>
  .request (.get true) fun v => .request (.put true (v + 1)) fun _ => .pure v

def incTwice : Impl Bump Bump := fun _ =>
  .request () fun v => .request () fun _ => .pure v

def bumpPost (w : Nat) : Unit ⊕ (Nat × Cells) → Type
  | .inl _ => Empty
  | .inr y => (y.1 ≡ w) × (y.2 true ≡ some (w + 1))

def bumpSpec : DepPoly (Bump.runtime Cells Unit) where
  Pre a := (w : Nat) × (a.2 true ≡ some w)
  Post _ pre := bumpPost pre.1

def bump2Post (w : Nat) : Unit ⊕ (Nat × Cells) → Type
  | .inl _ => Empty
  | .inr y => (y.1 ≡ w) × (y.2 true ≡ some (w + 2))

def bump2Spec : DepPoly (Bump.runtime Cells Unit) where
  Pre a := (w : Nat) × (a.2 true ≡ some w)
  Post _ pre := bump2Post pre.1

def incFirstDep : ImplDep bumpSpec storeOwns incFirst.thread := fun a pre =>
  FreeDep.request (r := storeOwns) (shape := (.get true, a.2)) pre fun b =>
    Sum.casesOn
      (motive := fun b =>
        storeOwns.Post (.get true, a.2) pre b →
          FreeDep storeOwns (bumpSpec.Post a pre)
            (Sum.elim (fun stopped => Free.pure (.inl stopped))
              (fun next => (Free.request (StoreOp.put true (next.1 + 1)) (fun _ => .pure next.1)).thread next.2) b))
      b
      (fun _ post => post.elim)
      (fun y post =>
        FreeDep.request (r := storeOwns) (shape := (.put true (y.1 + 1), y.2)) ⟨pre.1, post.2⟩
          fun b' =>
            Sum.casesOn
              (motive := fun b' =>
                storeOwns.Post (.put true (y.1 + 1), y.2) ⟨pre.1, post.2⟩ b' →
                  FreeDep storeOwns (bumpSpec.Post a pre)
                    (Sum.elim (fun stopped => Free.pure (.inl stopped))
                      (fun next => (Free.pure y.1).thread next.2) b'))
              b'
              (fun _ post' => post'.elim)
              (fun _ post' =>
                .pure (post.1, Identity.transport (fun n => _ ≡ some (n + 1)) post.1 post')))

def incTwiceDep : ImplDep bump2Spec bumpSpec incTwice.thread := fun a pre =>
  FreeDep.request (r := bumpSpec) (shape := ((), a.2)) pre fun b =>
    Sum.casesOn
      (motive := fun b =>
        bumpSpec.Post ((), a.2) pre b →
          FreeDep bumpSpec (bump2Spec.Post a pre)
            (Sum.elim (fun stopped => Free.pure (.inl stopped))
              (fun next => (Free.request () (fun _ => .pure next.1)).thread next.2) b))
      b
      (fun _ post => post.elim)
      (fun y post =>
        FreeDep.request (r := bumpSpec) (shape := ((), y.2)) ⟨pre.1 + 1, post.2⟩
          fun b' =>
            Sum.casesOn
              (motive := fun b' =>
                bumpSpec.Post ((), y.2) ⟨pre.1 + 1, post.2⟩ b' →
                  FreeDep bumpSpec (bump2Spec.Post a pre)
                    (Sum.elim (fun stopped => Free.pure (.inl stopped))
                      (fun next => (Free.pure y.1).thread next.2) b'))
              b'
              (fun _ post' => post'.elim)
              (fun _ post' => .pure (post.1, post'.2)))

def framedComposed (F : Cells → Type 1) :
    ImplDep (bump2Spec.frame F) (storeOwns.frame F) (incTwice.trans incFirst).thread :=
  ImplDep.threadTrans (ImplDep.frame F incTwiceDep) (ImplDep.frame F incFirstDep)

def reframedComposed (F₁ F₂ : Cells → Type 1) :
    ImplDep ((bump2Spec.frame F₁).frame F₂) ((storeOwns.frame F₁).frame F₂)
      (incTwice.trans incFirst).thread :=
  ImplDep.frame F₂ (framedComposed F₁)

def framedComposedAssoc (F₁ F₂ : Cells → Type 1) :
    ImplDep ((bump2Spec.frame F₁).frame F₂) (storeOwns.frame (Star F₁ F₂))
      (incTwice.trans incFirst).thread :=
  ImplDep.postMap (DepPoly.frameAssoc storeOwns F₁ F₂) (reframedComposed F₁ F₂)

def framedComposedAssocInv (F₁ : Cells → Type 1) (F₂ : Cells → Type) :
    ImplDep (bump2Spec.frame (Star F₁ F₂)) ((storeOwns.frame F₁).frame F₂)
      (incTwice.trans incFirst).thread :=
  ImplDep.postMap (storeOwnsAssocInv F₁ F₂) (framedComposed (Star F₁ F₂))

def framedWithMap {F : Cells → Type} (F' : Cells → Type 1) (mf : {s : Cells} → F s → F' s) :
    ImplDep (bump2Spec.frame F) (storeOwns.frame F') (incTwice.trans incFirst).thread :=
  ImplDep.postMap (storeOwns.frameMap (DepPoly.Map.id storeOwns) mf)
    (ImplDep.threadTrans (ImplDep.frame F incTwiceDep) (ImplDep.frame F incFirstDep))

def bumpEmpIntro : bumpSpec.Map (bumpSpec.frame (PRSA.Emp (A := Cells))) :=
  bumpSpec.frameEmpIntro fun _ _ _ _ {_ _} e post => (post.1, (e true).symm.trans post.2)

def incFirstRoundTrip : ImplDep bumpSpec storeOwns incFirst.thread :=
  ImplDep.preMap bumpEmpIntro (ImplDep.postMap storeOwnsEmpElim (ImplDep.frame PRSA.Emp incFirstDep))

/-! ### Concrete machine execution checks (`.refl`, default `smartUnfolding`) for framed & composed proofs -/

def twoCell (a b : Nat) : Cells
  | true => some a
  | false => some b

def firstCell (a : Nat) : Cells
  | true => some a
  | false => none

def secondCell (b : Nat) : Cells
  | true => none
  | false => some b

def splitTwo (a b : Nat) : Sep (firstCell a) (secondCell b) (twoCell a b)
  | true => .refl
  | false => .refl

def storeEv : Evidence storeOwns store
  | (.get b, p), ⟨w, h⟩ =>
      Identity.transport (fun c => storeOwns.Post (.get b, p) ⟨w, h⟩ (getOut c p)) h.symm (.refl, h)
  | (.put b v, p), ⟨w, h⟩ =>
      Identity.transport (fun c => storeOwns.Post (.put b v, p) ⟨w, h⟩ (putOut c (write p b v))) h.symm
        (match b with | true => .refl | false => .refl)

def secF (b : Nat) : Cells → Type 1 := fun c => ULift.{1} (c false ≡ some b)

def storeLocalGet {s₁ s₂ s : Cells} (σ : Sep s₁ s₂ s) (b : Bool) :
    (c₁ c₂ c : Option Nat) → Join c₁ c₂ c → s₁ b ≡ c₁ → s b ≡ c →
      LocalAt (fun _ : Unit => Unit) s₂ (getOut (s₁ b) s₁) (getOut (s b) s)
  | none, _, _, _, h1, _ =>
      Identity.transport
        (fun x => LocalAt (fun _ : Unit => Unit) s₂ (getOut x s₁) (getOut (s b) s))
        h1.symm (.inl ())
  | some v, none, _, j, h1, h3 =>
      Identity.transport
        (fun x => LocalAt (fun _ : Unit => Unit) s₂ (getOut x s₁) (getOut (s b) s))
        h1.symm
        ⟨s, σ, ⟨Identity.transport (fun x => getOut x s ≡ .inr (v, s)) (h3.trans j.symm).symm .refl⟩⟩
  | some _, some _, _, j, _, _ => j.elim

def storeLocalPut {s₁ s₂ s : Cells} (σ : Sep s₁ s₂ s) (b : Bool) (v : Nat) :
    (c₁ c₂ c : Option Nat) → Join c₁ c₂ c → s₁ b ≡ c₁ → s₂ b ≡ c₂ → s b ≡ c →
      LocalAt (fun _ : Unit => Unit) s₂ (putOut (s₁ b) (write s₁ b v)) (putOut (s b) (write s b v))
  | none, _, _, _, h1, _, _ =>
      Identity.transport
        (fun x => LocalAt (fun _ : Unit => Unit) s₂ (putOut x (write s₁ b v)) (putOut (s b) (write s b v)))
        h1.symm (.inl ())
  | some _, none, _, j, h1, h2, h3 =>
      Identity.transport
        (fun x => LocalAt (fun _ : Unit => Unit) s₂ (putOut x (write s₁ b v)) (putOut (s b) (write s b v)))
        h1.symm
        ⟨write s b v,
          (fun c => match b, c with
            | true, true => Identity.transport (fun x => Join (some v) x (some v)) h2.symm .refl
            | false, false => Identity.transport (fun x => Join (some v) x (some v)) h2.symm .refl
            | true, false => σ false
            | false, true => σ true),
          ⟨Identity.transport (fun x => putOut x (write s b v) ≡ .inr (⟨⟩, write s b v))
            (h3.trans j.symm).symm .refl⟩⟩
  | some _, some _, _, j, _, _, _ => j.elim

def storeLocal : store.Local (fun _ : Unit => Unit) := fun {s₁ s₂ s} σ a =>
  match a with
  | .get b => storeLocalGet σ b (s₁ b) (s₂ b) (s b) (σ b) .refl .refl
  | .put b v => storeLocalPut σ b v (s₁ b) (s₂ b) (s b) (σ b) .refl .refl .refl

def storeSafe : (a : (Store.runtime Cells Unit).Shape) → (pre : storeOwns.Pre a) → (stopped : Unit) →
    storeOwns.Post a pre (.inl stopped) → Unit → Empty
  | (.get _, _), _, _, post, _ => post.elim
  | (.put _ _, _), _, _, post, _ => post.elim

def storeFramedEv (b : Nat) : Evidence (storeOwns.frame (secF b)) store :=
  Evidence.frame (secF b) storeLocal storeSafe storeEv

def runFramedComposedRefl (a b : Nat) :
    ((framedComposed (secF b)).run (storeFramedEv b) ((), twoCell a b)
      { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ }).2.2.1
      ≡ .refl := .refl

def runFramedComposedStateRefl (a b : Nat) :
    let res := (framedComposed (secF b)).run (storeFramedEv b) ((), twoCell a b)
      { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ }
    (res.1 true, res.2.1 false, res.2.2.2) ≡ (some (a + 2), .refl, .refl) := .refl

def runFrameOfComposedRefl (a b : Nat) :
    ((ImplDep.frame (secF b) (ImplDep.threadTrans incTwiceDep incFirstDep)).run (storeFramedEv b)
      ((), twoCell a b)
      { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ }).2.2.1
      ≡ .refl := .refl

def runFrameOfComposedStateRefl (a b : Nat) :
    let res := (ImplDep.frame (secF b) (ImplDep.threadTrans incTwiceDep incFirstDep)).run (storeFramedEv b)
      ((), twoCell a b)
      { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ }
    (res.1 true, res.2.1 false, res.2.2.2) ≡ (some (a + 2), .refl, .refl) := .refl

def secF2 : Cells → Type 1 := fun c => ULift.{1} (c true ≡ none)

def storeDoubleFramedEv (b : Nat) : Evidence ((storeOwns.frame (secF b)).frame secF2) store :=
  Evidence.frame secF2 storeLocal
    (fun a pre stopped post bad => storeSafe (a.1, pre.left) pre.px stopped post.down bad)
    (storeFramedEv b)

def runReframedComposedRefl (a b : Nat) :
    ((reframedComposed (secF b) secF2).run (storeDoubleFramedEv b) ((), twoCell a b)
      { left := twoCell a b, right := (fun _ => none),
        px := { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ },
        sep := PRSA.idRight (twoCell a b), qx := ⟨.refl⟩ }).2.2.2.2.1
      ≡ .refl := .refl

def runReframedComposedStateRefl (a b : Nat) :
    let res := (reframedComposed (secF b) secF2).run (storeDoubleFramedEv b) ((), twoCell a b)
      { left := twoCell a b, right := (fun _ => none),
        px := { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ },
        sep := PRSA.idRight (twoCell a b), qx := ⟨.refl⟩ }
    (res.2.2.1 true, res.2.2.2.1 false, res.2.2.2.2.2) ≡ (some (a + 2), .refl, .refl) := .refl

def storeAssocEv (b : Nat) : Evidence (storeOwns.frame (Star (secF b) secF2)) store :=
  Evidence.frame (Star (secF b) secF2) storeLocal storeSafe storeEv

def runFramedComposedAssocRefl (a b : Nat) :
    ((framedComposedAssoc (secF b) secF2).run (storeAssocEv b) ((), twoCell a b)
      { left := twoCell a b, right := (fun _ => none),
        px := { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ },
        sep := PRSA.idRight (twoCell a b), qx := ⟨.refl⟩ }).2.2.2.2.1
      ≡ .refl := .refl

def runFramedComposedAssocStateRefl (a b : Nat) :
    let res := (framedComposedAssoc (secF b) secF2).run (storeAssocEv b) ((), twoCell a b)
      { left := twoCell a b, right := (fun _ => none),
        px := { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ },
        sep := PRSA.idRight (twoCell a b), qx := ⟨.refl⟩ }
    (res.2.2.1 true, res.2.2.2.1 false, res.2.2.2.2.2) ≡ (some (a + 2), .refl, .refl) := .refl

def secF2Low : Cells → Type := fun c => c true ≡ none

def storeDoubleFramedLowEv (b : Nat) : Evidence ((storeOwns.frame (secF b)).frame secF2Low) store :=
  Evidence.frame secF2Low storeLocal
    (fun a pre stopped post bad => storeSafe (a.1, pre.left) pre.px stopped post.down bad)
    (storeFramedEv b)

def runFramedComposedAssocInvRefl (a b : Nat) :
    let res := (framedComposedAssocInv (secF b) secF2Low).run (storeDoubleFramedLowEv b) ((), twoCell a b)
      { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b,
        qx := { left := secondCell b, right := fun _ => none, px := ⟨.refl⟩,
                sep := PRSA.idRight (secondCell b), qx := .refl } }
    (res.1 true, res.2.1 false, res.2.2.1, res.2.2.2) ≡ (some (a + 2), .refl, .refl, .refl) := .refl

def runFramedWithMapRefl (a b : Nat) :
    ((framedWithMap (F := fun c : Cells => c false ≡ some b) (secF b) (fun h => ⟨h⟩)).run
      (storeFramedEv b) ((), twoCell a b)
      { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := .refl }).2.2.1
      ≡ .refl := .refl

def runFramedWithMapStateRefl (a b : Nat) :
    let res := (framedWithMap (F := fun c : Cells => c false ≡ some b) (secF b) (fun h => ⟨h⟩)).run
      (storeFramedEv b) ((), twoCell a b)
      { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := .refl }
    (res.1 true, res.2.1 false, res.2.2.2) ≡ (some (a + 2), .refl, .refl) := .refl

def runIncFirstRoundTripRefl (a b : Nat) :
    (incFirstRoundTrip.run storeEv ((), twoCell a b) ⟨a, .refl⟩).1 ≡ .refl := .refl

def runIncFirstRoundTripStateRefl (a b : Nat) :
    (incFirstRoundTrip.run storeEv ((), twoCell a b) ⟨a, .refl⟩).2 ≡ .refl := .refl

/-! ### Mixed-universe `DepPoly.invariant` and `ImplDep.thread` check -/

abbrev CellInv (s : Nat) : Type := (w : Nat) × (s ≡ w)
abbrev CellHighStop (_ : Empty) : Type 2 := PEmpty.{3}

def highInvBumpSpec : DepPoly.{0, 0, 0, 1} Bump where
  Pre _ := Unit
  Post _ _ r := ULift.{1} (r ≡ r)

def highInvCellSpec : DepPoly.{0, 0, 0, 0} (cell Nat) where
  Pre _ := Unit
  Post _ _ _ := PUnit.{1}

def tickCell : Impl Bump (cell Nat) := fun _ =>
  .request .get fun (s : Nat) => .request (.put (s + 1)) fun _ => .pure s

def tickInvMixedDep : ImplDep highInvBumpSpec highInvCellSpec tickCell := fun _ _ =>
  .request () fun _ _ => .request () fun _ _ => .pure ⟨.refl⟩

def tickInvThreaded :
    ImplDep (highInvBumpSpec.invariant CellInv CellHighStop)
      (highInvCellSpec.invariant CellInv CellHighStop) tickCell.thread :=
  ImplDep.thread (T := CellInv) (Z := CellHighStop) tickInvMixedDep

def cellInvEv : Evidence (highInvCellSpec.invariant CellInv CellHighStop) (Machine.cell Nat Empty)
  | (.get, _), (inv, _) => ⟨(⟨⟩, inv)⟩
  | (.put v, _), _ => ⟨(⟨⟩, ⟨v, .refl⟩)⟩

def runMixedInvariantRefl (a : Nat) :
    (tickInvThreaded.run cellInvEv ((), a) (⟨a, .refl⟩, ())).down.2.1 ≡ a + 1 :=
  .refl

/-! ### High-universe error `Evidence.frame` (`E : Type 1`, `Bad : E → Type 1`) and mixed `Loop.frame` -/

abbrev HighErr : Type 1 := ULift.{1} Unit

def highOut (c : Option Nat) (p : Cells) : HighErr ⊕ (Nat × Cells) :=
  match c with
  | some v => .inr (v, p)
  | none => .inl (.up ())

def highMachine : Machine (⟨Unit, fun _ => Nat⟩ : Container.{0, 0}) Cells HighErr
  | (_, p) => highOut (p true) p

def highLocalAt {p₁ p₂ p : Cells} (σ : Sep p₁ p₂ p) :
    (c₁ c₂ c : Option Nat) → Join c₁ c₂ c →
      LocalAt (fun e : HighErr => ULift.{1} (e ≡ .up ())) p₂ (highOut c₁ p₁) (highOut c p)
  | none, _, _, _ => .inl ⟨.refl⟩
  | some v, none, _, j => ⟨p, σ, ⟨Identity.transport (fun x => highOut x p ≡ .inr (v, p)) j .refl⟩⟩
  | some _, some _, _, j => j.elim

def highLocal : highMachine.Local (fun e => ULift.{1} (e ≡ .up ())) :=
  fun {p₁ p₂ p} σ _ => highLocalAt σ (p₁ true) (p₂ true) (p true) (σ true)

def highPost (v : Nat) : HighErr ⊕ (Nat × Cells) → Type
  | .inl _ => PEmpty.{1}
  | .inr y => (y.1 ≡ v) × (y.2 true ≡ some v)

def highSpec : DepPoly ((⟨Unit, fun _ => Nat⟩ : Container.{0, 0}).runtime Cells HighErr) where
  Pre a := (w : Nat) × (a.2 true ≡ some w)
  Post _ pre := highPost pre.1

def highSafe : (a : ((⟨Unit, fun _ => Nat⟩ : Container.{0, 0}).runtime Cells HighErr).Shape) →
    (pre : highSpec.Pre a) → (stopped : HighErr) →
    highSpec.Post a pre (.inl stopped) → ULift.{1} (stopped ≡ .up ()) → Empty
  | _, _, _, post, _ => post.elim

def highEvidence : Evidence highSpec highMachine
  | (_, p), ⟨v, h⟩ =>
      Identity.transport (fun c => highPost v (highOut c p)) h.symm (.refl, h)

def highErrFramed (F : Cells → Type 1) : Evidence (highSpec.frame F) highMachine :=
  Evidence.frame F highLocal highSafe highEvidence

def highErrFramedRunRefl (a b : Nat) :
    let res := highErrFramed (secF b) ((), twoCell a b)
      { left := firstCell a, right := secondCell b, px := ⟨a, .refl⟩, sep := splitTwo a b, qx := ⟨.refl⟩ }
    (res.1 true, res.2.1 false, res.2.2.1, res.2.2.2) ≡ (some a, .refl, .refl, .refl) := .refl

def highErrFramedMissingRefutes (w : Nat) :
    ((highSpec.frame (secF w)).Pre ((), secondCell w)) → Empty := fun pre =>
  let s₁Empty : pre.left true ≡ none := (Join.empty (pre.sep true)).1
  Identity.someNotNone (pre.px.2.symm.trans s₁Empty)

def mixedBody : Rel.{0, 1, 1} (Nat × Cells) ((HighErr × Cells) ⊕ (Nat × Cells))
  | (0, s), .inl (b, s') => (b ≡ (.up () : HighErr)) × ULift.{1} (PRSA.Eqv s s')
  | (_ + 1, _), .inl _ => PEmpty.{2}
  | (n + 1, s), .inr (n', s') => ULift.{1} ((n ≡ n') × PRSA.Eqv s s')
  | (0, _), .inr _ => PEmpty.{2}

def mixedRoundLocal {s₂ : Cells} : {s₁ s : Cells} → Sep s₁ s₂ s → (n : Nat) →
    (out₁ : (HighErr × Cells) ⊕ (Nat × Cells)) → mixedBody (n, s₁) out₁ →
    (out : (HighErr × Cells) ⊕ (Nat × Cells)) ×
      mixedBody (n, s) out × RoundFramed (A := Nat) (B := HighErr) s₂ out₁ out
  | _, _, σ, 0, .inl (_, _), (hb, hs) =>
      ⟨.inl (.up (), _), (.refl, ⟨PRSA.eqvRefl _⟩),
        (⟨hb⟩, PRSA.resp hs.down (PRSA.eqvRefl _) (PRSA.eqvRefl _) σ)⟩
  | _, _, _, _ + 1, .inl _, h => h.elim
  | _, _, _, 0, .inr _, h => h.elim
  | _, s, σ, _ + 1, .inr (n', _), h =>
      ⟨.inr (n', s), (⟨(h.down.1, PRSA.eqvRefl s)⟩),
        (⟨.refl⟩, PRSA.resp h.down.2 (PRSA.eqvRefl _) (PRSA.eqvRefl _) σ)⟩

def mixedLoopFramed (v w : Nat) :
    Loop.Framed mixedBody (fun c => if c then none else some w)
      (1, fun c => if c then some v else none) (.up (), fun c => if c then some v else none) :=
  let run : Loop mixedBody (1, fun c => if c then some v else none)
      (.up (), fun c => if c then some v else none) :=
    .next (a' := (0, fun c => if c then some v else none)) ⟨(.refl, PRSA.eqvRefl _)⟩
      (.exit (.refl, ⟨PRSA.eqvRefl _⟩))
  Loop.frame (A := Nat) (B := HighErr) (fun σ => mixedRoundLocal σ) run

def ifSep (v w : Nat) :
    Sep (fun c => if c then some v else none) (fun c => if c then none else some w)
      (twoCell v w)
  | true => .refl
  | false => .refl

def mixedLoopRunFalseRefl (v w : Nat) :
    (mixedLoopFramed v w (ifSep v w)).1 false ≡ some w :=
  .refl

/-! ### Read-only `Copyable.bind` and `Machine.exec` -/

def IsGet : CellOp Nat → Type
  | .get => Unit
  | .put _ => Empty

def getCommute : (a b : CellOp Nat) → IsGet a → IsGet b →
    (Machine.cell Nat Empty).congruence (α := Nat).Commute a b
  | .get, .get, _, _ => fun _ _ => .refl
  | .put _, _, h, _ => h.elim
  | _, .put _, _, h => h.elim

def getCopy : (a : CellOp Nat) → IsGet a →
    (Machine.cell Nat Empty).congruence (α := Nat).Copyable a
  | .get, _ => fun _ _ => .refl
  | .put _, h => h.elim

def readTwice : Free (cell Nat) Nat :=
  .request (CellOp.get : (cell Nat).Shape) fun (x : Nat) =>
    .request (CellOp.get : (cell Nat).Shape) fun (y : Nat) => .pure (x + y)

def readTwiceClass : FreeDep (DepPoly.admit IsGet) (fun _ => Unit) readTwice :=
  .request () fun _ _ => .request () fun _ _ => .pure ()

def readTwiceCopyable (k : Nat → Nat → Free (cell Nat) Nat) :
    (Machine.cell Nat Empty).congruence.Rel
      (readTwice.bind fun i => readTwice.bind fun j => k i j)
      (readTwice.bind fun i => k i i) :=
  Free.Congruence.Copyable.bind getCommute getCopy readTwiceClass k

def execReadTwiceRefl (s : Nat) :
    (Machine.cell Nat Empty).exec readTwice s ≡ .inr (s + s, s) :=
  .refl

def execEqRunReadTwice (s : Nat) :
    (Machine.cell Nat Empty).exec readTwice s ≡ (Machine.cell Nat Empty).run readTwice s :=
  (Machine.cell Nat Empty).execEqRun readTwice s

/-! ### Zero-axiom guards -/

/-- info: 'Prelude.PRSA.Wand.curry' does not depend on any axioms -/
#guard_msgs in #print axioms PRSA.Wand.curry

/-- info: 'Prelude.PRSA.Star.elimEmpLeft' does not depend on any axioms -/
#guard_msgs in #print axioms PRSA.Star.elimEmpLeft

/-- info: 'Prelude.PRSA.prod' does not depend on any axioms -/
#guard_msgs in #print axioms PRSA.prod

/-- info: 'Prelude.PRSA.punit' does not depend on any axioms -/
#guard_msgs in #print axioms PRSA.punit

/-- info: 'Prelude.PRSA.Join.det' does not depend on any axioms -/
#guard_msgs in #print axioms PRSA.Join.det

/-- info: 'Prelude.Container.ImplDep.threadTrans' does not depend on any axioms -/
#guard_msgs in #print axioms Container.ImplDep.threadTrans

/-- info: 'Prelude.Container.Machine.exec' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Machine.exec

/-- info: 'Prelude.Container.Machine.execEqRun' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Machine.execEqRun

/-- info: 'Prelude.Container.Machine.congruenceOn' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Machine.congruenceOn

/-- info: 'Prelude.Container.DepPoly.frameAssoc' does not depend on any axioms -/
#guard_msgs in #print axioms Container.DepPoly.frameAssoc

/-- info: 'Prelude.Container.DepPoly.frameAssocInv' does not depend on any axioms -/
#guard_msgs in #print axioms Container.DepPoly.frameAssocInv

/-- info: 'Prelude.Container.DepPoly.frameEmpElim' does not depend on any axioms -/
#guard_msgs in #print axioms Container.DepPoly.frameEmpElim

/-- info: 'Prelude.Container.Free.Congruence.Copyable.bind' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Free.Congruence.Copyable.bind

/-- info: 'Prelude.Container.FreeDep.runReindex' does not depend on any axioms -/
#guard_msgs in #print axioms Container.FreeDep.runReindex

/-- info: 'Prelude.All.split' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.All.split

/-- info: 'Prelude.All.decide' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.All.decide

/-- info: 'Prelude.Loop.fuel' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.Loop.fuel

/-- info: 'Prelude.PRSA.Star.map' does not depend on any axioms -/
#guard_msgs in #print axioms PRSA.Star.map

/-- info: 'Prelude.Container.DepPoly.frameMap' does not depend on any axioms -/
#guard_msgs in #print axioms Container.DepPoly.frameMap

/-- info: 'Prelude.Container.DepPoly.frameEmpIntro' does not depend on any axioms -/
#guard_msgs in #print axioms Container.DepPoly.frameEmpIntro

/-- info: 'Prelude.Container.ImplDep.preMap' does not depend on any axioms -/
#guard_msgs in #print axioms Container.ImplDep.preMap

/-- info: 'Prelude.Container.ImplDep.postMap' does not depend on any axioms -/
#guard_msgs in #print axioms Container.ImplDep.postMap

/-- info: 'Prelude.Elem.ofFilterMap' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.Elem.ofFilterMap

/-- info: 'Prelude.Elem.ofFlatMap' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.Elem.ofFlatMap

/-- info: 'Prelude.DecEq.nat' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.DecEq.nat

/-- info: 'PreludeTests.Separation.putPutCommute' does not depend on any axioms -/
#guard_msgs in #print axioms putPutCommute

/-- info: 'PreludeTests.Separation.reframedComposed' does not depend on any axioms -/
#guard_msgs in #print axioms reframedComposed

/-- info: 'PreludeTests.Separation.framedComposedAssoc' does not depend on any axioms -/
#guard_msgs in #print axioms framedComposedAssoc

/-- info: 'PreludeTests.Separation.framedWithMap' does not depend on any axioms -/
#guard_msgs in #print axioms framedWithMap

/-- info: 'PreludeTests.Separation.incFirstRoundTrip' does not depend on any axioms -/
#guard_msgs in #print axioms incFirstRoundTrip

/-- info: 'PreludeTests.Separation.highErrFramed' does not depend on any axioms -/
#guard_msgs in #print axioms highErrFramed

/-- info: 'PreludeTests.Separation.mixedLoopFramed' does not depend on any axioms -/
#guard_msgs in #print axioms mixedLoopFramed

/-- info: 'PreludeTests.Separation.readTwiceCopyable' does not depend on any axioms -/
#guard_msgs in #print axioms readTwiceCopyable

/-- info: 'PreludeTests.Separation.storeOwnsEmpElim' does not depend on any axioms -/
#guard_msgs in #print axioms storeOwnsEmpElim

/-- info: 'PreludeTests.Separation.runFramedComposedRefl' does not depend on any axioms -/
#guard_msgs in #print axioms runFramedComposedRefl

/-- info: 'PreludeTests.Separation.runReframedComposedRefl' does not depend on any axioms -/
#guard_msgs in #print axioms runReframedComposedRefl

/-- info: 'PreludeTests.Separation.runFramedComposedAssocRefl' does not depend on any axioms -/
#guard_msgs in #print axioms runFramedComposedAssocRefl

/-- info: 'PreludeTests.Separation.runMixedInvariantRefl' does not depend on any axioms -/
#guard_msgs in #print axioms runMixedInvariantRefl

/-- info: 'PreludeTests.Separation.mixedLoopRunFalseRefl' does not depend on any axioms -/
#guard_msgs in #print axioms mixedLoopRunFalseRefl

/-- info: 'PreludeTests.Separation.runFramedComposedStateRefl' does not depend on any axioms -/
#guard_msgs in #print axioms runFramedComposedStateRefl

/-- info: 'PreludeTests.Separation.runFramedComposedAssocStateRefl' does not depend on any axioms -/
#guard_msgs in #print axioms runFramedComposedAssocStateRefl

/-- info: 'PreludeTests.Separation.runFramedComposedAssocInvRefl' does not depend on any axioms -/
#guard_msgs in #print axioms runFramedComposedAssocInvRefl

/-- info: 'PreludeTests.Separation.highErrFramedRunRefl' does not depend on any axioms -/
#guard_msgs in #print axioms highErrFramedRunRefl

/-- info: 'PreludeTests.Separation.highErrFramedMissingRefutes' does not depend on any axioms -/
#guard_msgs in #print axioms highErrFramedMissingRefutes

/-- info: 'Prelude.Container.Impl.runId' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Impl.runId

/-- info: 'Prelude.Container.Evidence.map' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Evidence.map

/-- info: 'Prelude.Container.Machine.PreservesInv.run' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Machine.PreservesInv.run

/-- info: 'Prelude.Container.Machine.congruenceOn_rel' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Machine.congruenceOn_rel

/-- info: 'Prelude.Container.Free.Congruence.Central.commute' does not depend on any axioms -/
#guard_msgs in #print axioms Container.Free.Congruence.Central.commute

/-- info: 'Prelude.Elem.mapThere' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.Elem.mapThere

/-- info: 'Prelude.Elem.Distinct.nil' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.Elem.Distinct.nil

/-- info: 'Prelude.All.splitAppend' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.All.splitAppend

/-- info: 'Prelude.All.appendSplit' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.All.appendSplit

/-- info: 'Prelude.All.lookupSetSame' does not depend on any axioms -/
#guard_msgs in #print axioms Prelude.All.lookupSetSame

end PreludeTests.Separation
