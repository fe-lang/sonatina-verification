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
abbrev TCons (L : Sig.{s,p,e}) (A : Ty L.Base) := BiThinned (Consumer L A)
abbrev TCmd (L : Sig.{s,p,e}) := BiThinned (Command L)

variable {L : Sig.{s,p,e}} {A B : Ty L.Base} {Γ Δ : Ctx L.Base}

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
def renameInputs {S : Type s} {P : List S → List S → Type u} {Δ X Y : List S}
    (t : Thin X Y) (d : BiThinned P X Δ) : BiThinned P Y Δ :=
  ⟨_, d.thinΓ.comp t, _, d.thinΔ, d.term⟩

/-- Renaming exits composes thinnings and leaves the command tree intact. -/
def renameExits {S : Type s} {P : List S → List S → Type u} {X Y Γ : List S}
    (t : Thin X Y) (d : BiThinned P Γ X) : BiThinned P Γ Y :=
  ⟨_, d.thinΓ, _, d.thinΔ.comp t, d.term⟩

def covar (i : Elem A Δ) : TCons L A Γ Δ :=
  ⟨[], thinEmpty Γ, [A], singleton i, .covar⟩

def absurd : TCons L .zero Γ Δ :=
  ⟨[], thinEmpty Γ, [], thinEmpty Δ, .absurd⟩

def bind (d : TCmd L (A :: Γ) Δ) : TCons L A Γ Δ :=
  let k := bindOne ⟨_, d.thinΓ, d.term⟩
  ⟨_, k.thin, _, d.thinΔ, k.term⟩

def drop (d : TCmd L Γ Δ) : TCons L A Γ Δ :=
  ⟨_, d.thinΓ, _, d.thinΔ, .drop d.term⟩

def splitPair (d : TCmd L (A :: B :: Γ) Δ) : TCons L (.tensor A B) Γ Δ :=
  let k := bindPair ⟨_, d.thinΓ, d.term⟩
  ⟨_, k.thin, _, d.thinΔ, k.term⟩

def caseSum (l : TCons L A Γ Δ) (r : TCons L B Γ Δ) : TCons L (.sum A B) Γ Δ :=
  let e := l.thinΔ.coprod r.thinΔ
  let g := l.thinΓ.coprod r.thinΓ
  ⟨_, g.2.1, _, e.2.1, .caseSum l.term g.2.2 e.2.2 r.term⟩

def cut (p : TProd L A Γ) (k : TCons L A Γ Δ) : TCmd L Γ Δ :=
  let g := p.thin.coprod k.thinΓ
  ⟨_, g.2.1, _, k.thinΔ, .cut p.term g.2.2 k.term⟩

/-- A dead local releases its pure initializer and all private inputs. -/
def letBind (p : TProd L A Γ) : TCmd L (A :: Γ) Δ → TCmd L Γ Δ
  | ⟨_, .skip g, _, t, d⟩ => ⟨_, g, _, t, d⟩
  | ⟨_, .keep g, _, t, d⟩ => cut p ⟨_, g, _, t, .muTilde d⟩

def perform (op : L.Eff A B) (p : TProd L A Γ) (k : TCons L B Γ Δ) : TCmd L Γ Δ :=
  let g := p.thin.coprod k.thinΓ
  ⟨_, g.2.1, _, k.thinΔ, .perform op p.term g.2.2 k.term⟩

/-- A skipped head excludes the handler and its inputs in constant time. -/
def join : TCmd L Γ (A :: Δ) → TCons L A Γ Δ → TCmd L Γ Δ
  | ⟨_, g, _, .skip t, d⟩, _ => ⟨_, g, _, t, d⟩
  | ⟨_, g, _, .keep t, d⟩, k =>
    let e := t.coprod k.thinΔ
    let u := g.coprod k.thinΓ
    ⟨_, u.2.1, _, e.2.1, .join d u.2.2 e.2.2 k.term⟩

/-- A body with no back-edge executes once as a cut. -/
def loop (p : TProd L A Γ) : TCons L A Γ (A :: Δ) → TCmd L Γ Δ
  | ⟨_, g, _, .skip t, k⟩ => cut p ⟨_, g, _, t, k⟩
  | ⟨_, g, _, .keep t, k⟩ => cut p ⟨_, g, _, t, .loop k⟩

def returnVal (p : TProd L A Γ) : TCmd L Γ (A :: Δ) := cut p (covar .here)

/-- Closing the inputs keeps the exact exits, including an empty return
support for a dispatcher that always aborts. -/
def TCmd.closed : TCmd L [] Δ → ScopedCmd L [] Δ
  | ⟨_, .nil, _, e, d⟩ => ⟨_, e, d⟩

/-- Extend the environment just for the continuation. The support of its
result determines whether the bound value needs a slot. -/
def Scope.letBind (scope : Scope L.Base Γ) (name : String) (p : TProd L A Γ)
    (body : Scope L.Base (A :: Γ) → Except ScopeError (TCmd L (A :: Γ) Δ)) :
    Except ScopeError (TCmd L Γ Δ) :=
  match body (scope.push name A) with
  | .error e => .error e
  | .ok d => .ok (Frontend.letBind p d)

/-- Reassignment requires a binding of the same type. Lookup of the right
side uses the old scope, lookup in the continuation sees the new version. -/
def Scope.setVar [DecidableEq L.Base] (scope : Scope L.Base Γ) (name : String) (p : TProd L A Γ)
    (body : Scope L.Base (A :: Γ) → Except ScopeError (TCmd L (A :: Γ) Δ)) :
    Except ScopeError (TCmd L Γ Δ) :=
  match scope.lookup name A with
  | .error e => .error e
  | .ok _ => scope.letBind name p body

/-- Boolean conditions use the right injection for true. -/
def branch (test : TProd L (.sum .one .one) Γ) (yes no : TCmd L Γ Δ) : TCmd L Γ Δ :=
  cut test (caseSum (drop no) (drop yes))

/-- Both arms can send their updated local frame to one continuation,
or leave by an outer exit. The frame can be a heterogeneous product. -/
def ifThenElse (test : TProd L (.sum .one .one) Γ) (yes no : TCmd L Γ (A :: Δ))
    (next : TCons L A Γ Δ) : TCmd L Γ Δ :=
  join (branch test yes no) next

/-- Only the changing frame travels around the back-edge. Read-only locals
remain in Γ and become captures exactly where the test or body uses them.
Exit zero continues and exit one resumes the shared continuation. -/
def whileLoop (init : TProd L A Γ) (test : TProd L (.sum .one .one) (A :: Γ))
    (body : TCmd L (A :: Γ) (A :: A :: Δ)) (next : TCons L A Γ Δ) : TCmd L Γ Δ :=
  join (loop init (bind (branch test body (cut (var .here) (covar (.there .here)))))) next

/-- A false guard invokes the chosen dialect's abort operation. -/
def require (abort : L.Eff .one .zero) (test : TProd L (.sum .one .one) Γ)
    (next : TCmd L Γ Δ) : TCmd L Γ Δ :=
  branch test next (perform abort unit absurd)

/-- Bind the result of a call in a continuation. The operation may be
injected into any composite dialect. -/
def call (op : L.Eff A B) (p : TProd L A Γ) (body : TCmd L (B :: Γ) Δ) : TCmd L Γ Δ :=
  perform op p (bind body)

end Sonatina.Frontend
