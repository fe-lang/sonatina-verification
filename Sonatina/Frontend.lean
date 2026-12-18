import Sonatina.Sequent

/-!
# Building sequents in an ambient scope

Each child carries its own minimal support. A node with two children takes
their union by occurrence, so two uses of one variable share a wire while
two variables of the same type remain distinct. Binders reuse the support
projection of sequent substitution (McBride, *Everybody’s Got To Be
Somewhere*, MSFP 2018, §§6–7).
-/

set_option autoImplicit false
universe s p e u v w

namespace Sonatina.Frontend
open Prelude Binding Sequent

/-- The most recent binding shadows every earlier occurrence of the name. -/
inductive Scope (Base : Type s) : Ctx Base → Type s where
  | empty : Scope Base []
  | push {Γ} : Scope Base Γ → String → (A : Ty Base) → Scope Base (A :: Γ)

inductive ScopeError where
  | unknown (name : String)
  | mismatch (name : String)

namespace Scope
variable {Base : Type s} {Γ : Ctx Base}

def resolve : {Γ : Ctx Base} → Scope Base Γ → String →
    Except ScopeError ((A : Ty Base) × Elem A Γ)
  | _, .empty, name => .error (.unknown name)
  | _, .push outer key A, name =>
    match name == key with
    | true => .ok ⟨A, .here⟩
    | false => do
      let x ← outer.resolve name
      return ⟨x.1, .there x.2⟩

def lookup [DecidableEq Base] (scope : Scope Base Γ) (name : String) (A : Ty Base) :
    Except ScopeError (Elem A Γ) := do
  let x ← scope.resolve name
  match decEq x.1 A with
  | .isTrue h => return h ▸ x.2
  | .isFalse _ => throw (.mismatch name)

end Scope

abbrev TProd (L : Sig.{s,p,e}) (A : Ty L.Base) := Thinned (Producer L A)
abbrev TCons (L : Sig.{s,p,e}) (A : Ty L.Base) (D : Ctx L.Base) := BiThinned (Consumer L A) D
abbrev TCmd (L : Sig.{s,p,e}) (D : Ctx L.Base) := BiThinned (Command L) D

variable {L : Sig.{s,p,e}} {A B : Ty L.Base} {Γ D : Ctx L.Base}

def rename {S : Type s} {P : List S → Type u} {X Y : List S}
    (t : Thin X Y) (d : Thinned P X) : Thinned P Y :=
  ⟨_, d.thin.comp t, d.term⟩

def weaken {S : Type s} {P : List S → Type u} {X : List S} {a : S}
    (d : Thinned P X) : Thinned P (a :: X) :=
  ⟨_, .skip d.thin, d.term⟩

def singleton {S : Type s} {x : S} : {X : List S} → Elem x X → Thin [x] X
  | _, .here => .keep (thinEmpty _)
  | _, .there i => .skip (singleton i)

@[inline] private def merge {S : Type s} {P : List S → Type u} {Q : List S → Type v}
    {T : List S → Type w} {X : List S}
    (node : ∀ {U V W}, P U → Cover U V W → Q V → T W)
    (x : Thinned P X) (y : Thinned Q X) : Thinned T X :=
  let r := x.thin.coprod y.thin
  ⟨r.1, r.2.1, node x.term r.2.2 y.term⟩

def var (i : Elem A Γ) : TProd L A Γ := ⟨_, singleton i, .var⟩

def named [DecidableEq L.Base] (scope : Scope L.Base Γ) (name : String) (A : Ty L.Base) :
    Except ScopeError (TProd L A Γ) :=
  match scope.lookup name A with
  | .ok i => .ok (var i)
  | .error e => .error e

def unit : TProd L .one Γ := ⟨[], thinEmpty Γ, .unit⟩

def prim (op : L.Pure A B) (p : TProd L A Γ) : TProd L B Γ := ⟨_, p.thin, .prim op p.term⟩

def const (op : L.Pure .one A) : TProd L A Γ := prim op unit

def pair (x : TProd L A Γ) (y : TProd L B Γ) : TProd L (.tensor A B) Γ :=
  merge Producer.pair x y

def inl (p : TProd L A Γ) : TProd L (.sum A B) Γ := ⟨_, p.thin, .inl p.term⟩

def inr (p : TProd L B Γ) : TProd L (.sum A B) Γ := ⟨_, p.thin, .inr p.term⟩

/-- Transport the input support without touching the exit positions. -/
def renameInputs {S : Type s} {P : List S → List S → Type u} {D X Y : List S}
    (t : Thin X Y) (d : BiThinned P D X) : BiThinned P D Y :=
  ⟨_, d.thinD, _, d.thinG.comp t, d.term⟩

/-- Renaming exits composes thinnings and leaves the command tree intact. -/
def renameExits {S : Type s} {P : List S → List S → Type u} {X Y Γ : List S}
    (t : Thin X Y) (d : BiThinned P X Γ) : BiThinned P Y Γ :=
  ⟨_, d.thinD.comp t, _, d.thinG, d.term⟩

def covar (i : Elem A D) : TCons L A D Γ :=
  ⟨[A], singleton i, [], thinEmpty Γ, .covar⟩

def absurd : TCons L .zero D Γ :=
  ⟨[], thinEmpty D, [], thinEmpty Γ, .absurd⟩

def bind (d : TCmd L D (A :: Γ)) : TCons L A D Γ :=
  let k := bindOne ⟨_, d.thinG, d.term⟩
  ⟨_, d.thinD, _, k.thin, k.term⟩

def drop (d : TCmd L D Γ) : TCons L A D Γ :=
  ⟨_, d.thinD, _, d.thinG, .drop d.term⟩

def splitPair (d : TCmd L D (A :: B :: Γ)) : TCons L (.tensor A B) D Γ :=
  let k := bindPair (.id [A,B]) ⟨_, d.thinG, d.term⟩
  ⟨_, d.thinD, _, k.thin, k.term⟩

def caseSum (l : TCons L A D Γ) (r : TCons L B D Γ) : TCons L (.sum A B) D Γ :=
  let e := l.thinD.coprod r.thinD
  let g := l.thinG.coprod r.thinG
  ⟨_, e.2.1, _, g.2.1, .caseSum l.term e.2.2 g.2.2 r.term⟩

def cut (p : TProd L A Γ) (k : TCons L A D Γ) : TCmd L D Γ :=
  let g := p.thin.coprod k.thinG
  ⟨_, k.thinD, _, g.2.1, .cut p.term g.2.2 k.term⟩

def letBind (p : TProd L A Γ) (d : TCmd L D (A :: Γ)) : TCmd L D Γ :=
  cut p (bind d)

def perform (op : L.Eff A B) (p : TProd L A Γ) (k : TCons L B D Γ) : TCmd L D Γ :=
  let g := p.thin.coprod k.thinG
  ⟨_, k.thinD, _, g.2.1, .perform op p.term g.2.2 k.term⟩

/-- A skipped head excludes the handler and its inputs in constant time. -/
def join : TCmd L (A :: D) Γ → TCons L A D Γ → TCmd L D Γ
  | ⟨_, .skip t, _, g, d⟩, _ => ⟨_, t, _, g, d⟩
  | ⟨_, .keep t, _, g, d⟩, k =>
    let e := t.coprod k.thinD
    let u := g.coprod k.thinG
    ⟨_, e.2.1, _, u.2.1, .join d e.2.2 u.2.2 k.term⟩

/-- A body with no back-edge executes once as a cut. -/
def loop (p : TProd L A Γ) : TCons L A (A :: D) Γ → TCmd L D Γ
  | ⟨_, .skip t, _, g, k⟩ => cut p ⟨_, t, _, g, k⟩
  | ⟨_, .keep t, _, g, k⟩ =>
    let u := p.thin.coprod g
    ⟨_, t, _, u.2.1, .loop p.term u.2.2 k⟩

def returnVal (p : TProd L A Γ) : TCmd L (A :: D) Γ := cut p (covar .here)

/-- Closing the inputs keeps the exact exits, including an empty return
support for a dispatcher that always aborts. -/
def TCmd.closed : TCmd L D [] → ScopedCmd L D []
  | ⟨_, e, _, .nil, d⟩ => ⟨_, e, d⟩

/-- Extend the environment just for the continuation. The support of its
result determines whether the bound value needs a slot. -/
def Scope.letBind (scope : Scope L.Base Γ) (name : String) (p : TProd L A Γ)
    (body : Scope L.Base (A :: Γ) → Except ScopeError (TCmd L D (A :: Γ))) :
    Except ScopeError (TCmd L D Γ) :=
  match body (scope.push name A) with
  | .error e => .error e
  | .ok d => .ok (Frontend.letBind p d)

/-- Reassignment requires a binding of the same type. Lookup of the right
side uses the old scope, lookup in the continuation sees the new version. -/
def Scope.setVar [DecidableEq L.Base] (scope : Scope L.Base Γ) (name : String) (p : TProd L A Γ)
    (body : Scope L.Base (A :: Γ) → Except ScopeError (TCmd L D (A :: Γ))) :
    Except ScopeError (TCmd L D Γ) :=
  match scope.lookup name A with
  | .error e => .error e
  | .ok _ => scope.letBind name p body

/-- Boolean conditions use the right injection for true. -/
def branch (test : TProd L (.sum .one .one) Γ) (yes no : TCmd L D Γ) : TCmd L D Γ :=
  cut test (caseSum (drop no) (drop yes))

/-- Both arms can send their updated local frame to one continuation,
or leave by an outer exit. The frame can be a heterogeneous product. -/
def ifThenElse (test : TProd L (.sum .one .one) Γ) (yes no : TCmd L (A :: D) Γ)
    (next : TCons L A D Γ) : TCmd L D Γ :=
  join (branch test yes no) next

/-- Only the changing frame travels around the back-edge. Read-only locals
remain in Γ and become captures exactly where the test or body uses them.
Exit zero continues and exit one resumes the shared continuation. -/
def whileLoop (init : TProd L A Γ) (test : TProd L (.sum .one .one) (A :: Γ))
    (body : TCmd L (A :: A :: D) (A :: Γ)) (next : TCons L A D Γ) : TCmd L D Γ :=
  join (loop init (bind (branch test body (cut (var .here) (covar (.there .here)))))) next

/-- A false guard invokes the chosen dialect's abort operation. -/
def require (abort : L.Eff .one .zero) (test : TProd L (.sum .one .one) Γ)
    (next : TCmd L D Γ) : TCmd L D Γ :=
  branch test next (perform abort unit absurd)

/-- Bind the result of a call in a continuation. The operation may be
injected into any composite dialect. -/
def call (op : L.Eff A B) (p : TProd L A Γ) (body : TCmd L D (B :: Γ)) : TCmd L D Γ :=
  perform op p (bind body)

end Sonatina.Frontend
