import Sonatina.Binding
import Sonatina.Core.Hole
import Sonatina.Resources.IteratedSeparation

/-!
# Pure producers, Cartesian supports and additive return interfaces

Cartesian supports follow Conor McBride, *Everybody’s Got To Be Somewhere*
(MSFP 2018), §§5–6. The judgment predicates follow A. J. Rouvoet, *Correct by Construction Language
Implementations* (TU Delft, 2021), §§4.2 and 4.5. The three judgments adapt
Schuster et al., *Compiling Classical Sequent Calculus to Stock Hardware*
(OOPSLA 2025, extended report, §2.1). See docs/architecture/sequents.md.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v s p e c w x a b i j

namespace Sonatina.Sequent
open Prelude Sonatina.Binding

inductive Ty (Base : Type s) where
  | base (a : Base)
  | one
  | zero
  | tensor : Ty Base → Ty Base → Ty Base
  | sum : Ty Base → Ty Base → Ty Base

deriving instance DecidableEq for Ty

/-- Operation symbols carry only syntax. A model supplies their interpretation. -/
structure Sig.{s₀,p₀,e₀} where
  Base : Type s₀
  Pure : Ty Base → Ty Base → Type p₀
  Eff : Ty Base → Ty Base → Type e₀

/-- The structural fragment has no operation symbols or base names. -/
abbrev Structural : Sig.{0,0,0} := ⟨Empty, fun _ _ => Empty, fun _ _ => Empty⟩

abbrev Ctx (Base : Type s) := List (Ty Base)
abbrev Pred (X : Type u) := X → Type w

scoped instance {Base : Type s} : PRSA (Ctx Base) := Cover.overlapping
local infixr:65 " ∗ " => PRSA.Star

/-- Values use only the data part of the signature. -/
inductive Producer (L : Sig.{s,p,e}) : Ty L.Base → Pred.{_, max s p} (Ctx L.Base) where
  | var {A} : Producer L A [A]
  | unit : Producer L .one []
  | inl {A B Γ} : Producer L A Γ → Producer L (.sum A B) Γ
  | inr {A B Γ} : Producer L B Γ → Producer L (.sum A B) Γ
  | pair {A B Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ → Producer L B Δ →
      Producer L (.tensor A B) Θ
  | prim {A B Γ} : L.Pure A B → Producer L A Γ → Producer L B Γ

mutual
  inductive Consumer (L : Sig.{s,p,e}) : Ty L.Base → Ctx L.Base → Pred.{_, max s p e} (Ctx L.Base) where
    | absurd {D} : Consumer L .zero D []
    | covar {A D} : Elem A D → Consumer L A D []
    | muTilde {A D Γ} : Command L D (A :: Γ) → Consumer L A D Γ
    | drop {A D Γ} : Command L D Γ → Consumer L A D Γ
    | caseSum {A B D Γ₁ Γ₂ Γ} : Consumer L A D Γ₁ → Cover Γ₁ Γ₂ Γ → Consumer L B D Γ₂ →
        Consumer L (.sum A B) D Γ
    | split {A B D Γ} : Command L D (A :: B :: Γ) → Consumer L (.tensor A B) D Γ

  inductive Command (L : Sig.{s,p,e}) : Ctx L.Base → Pred.{_, max s p e} (Ctx L.Base) where
    /-- The head exit transfers a fresh state. Every iteration sees the
    same captured inputs, which may overlap the initializer's support. -/
    | loop {A D Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ → Consumer L A (A :: D) Δ → Command L D Θ
    | cut {A D Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ → Consumer L A D Δ → Command L D Θ
    | join {A D Γ Δ Θ} : Command L (A :: D) Γ → Cover Γ Δ Θ →
        Consumer L A D Δ → Command L D Θ
    | perform {A B D Γ Δ Θ} : L.Eff A B → Producer L A Γ → Cover Γ Δ Θ →
        Consumer L B D Δ → Command L D Θ
end

variable {L : Sig.{s,p,e}} {A B R : Ty L.Base} {Γ Δ Θ Ω D : Ctx L.Base}

def pair (s : (Producer L A ∗ Producer L B) Γ) : Producer L (.tensor A B) Γ :=
  .pair s.px s.sep s.qx

def cut (s : (Producer L A ∗ Consumer L A D) Γ) : Command L D Γ :=
  .cut s.px s.sep s.qx

/-- One producer per free input, with a joint support. -/
abbrev Sub (L : Sig) := Stars (Producer L)

/-- Cross a value binder by routing the fresh occurrence to itself. -/
def Sub.lift (A : Ty L.Base) (s : Sub L Γ Δ) : Sub L (A :: Γ) (A :: Δ) :=
  ⟨.var, Cover.left (Cover.allRight Δ), s⟩

def Sub.identity : (Γ : Ctx L.Base) → Sub L Γ Γ
  | [] => ⟨⟨⟨rfl⟩⟩⟩
  | x :: Γ => lift x (identity Γ)

/-- Distribute a simultaneous substitution along the node’s cover. -/
def Sub.divide : {Γ Δ Θ : Ctx L.Base} → Cover Γ Δ Θ →
    {Ω : Ctx L.Base} → Sub L Θ Ω → (Sub L Γ ∗ Sub L Δ) Ω
  | _, _, _, .nil, Ω, s => ⟨identity [], Cover.allRight Ω, s⟩
  | _, _, _, .left w, _, s =>
    PRSA.Star.assocLeft (PRSA.Star.map (fun t => t) (fun r => divide w r) s)
  | _, _, _, .right w, _, s =>
    (PRSA.Star.assocLeft (PRSA.Star.map (fun t => t) (fun r => (divide w r).comm) s)).comm
  | _, _, _, .both w, _, s =>
    -- Both occurrences refer to one replacement. Its free inputs must
    -- also reach both children, including overlaps with the remaining tail.
    let r := divide w s.qx
    let u := Cover.distribute s.sep r.sep
    ⟨⟨s.px, u.2.2.1, r.px⟩, u.2.2.2.2, ⟨s.px, u.2.2.2.1, r.qx⟩⟩

def Sub.single {x : Ty L.Base} (s : Sub L [x] Γ) : Producer L x Γ :=
  PRSA.Star.elimEmpRight (A := Ctx L.Base)
    (fun h t => Eq.rec (motive := fun Λ _ => Producer L x Λ) t h.down.down)
    ⟨s.px, s.sep, s.qx.down⟩

def Producer.const (op : L.Pure .one A) : Producer L A [] := .prim op .unit

def Producer.isVal : {A : Ty L.Base} → {Γ : Ctx L.Base} → Producer L A Γ → Bool
  | _, _, .var | _, _, .unit => true
  | _, _, .inl p | _, _, .inr p => p.isVal
  | _, _, .pair p _ q => p.isVal && q.isVal
  | _, _, .prim _ _ => false

/-- Sethi–Ullman number for unary nodes and binary trees with free choice
of evaluation order. Each subtree result occupies one abstract slot. -/
def Producer.stackDepth : {A : Ty L.Base} → {Γ : Ctx L.Base} → Producer L A Γ → Nat
  | _, _, .var | _, _, .unit => 1
  | _, _, .inl p | _, _, .inr p | _, _, .prim _ p => p.stackDepth
  | _, _, .pair p _ q =>
    let n := p.stackDepth
    let m := q.stackDepth
    if n == m then n + 1 else max n m

def Producer.primCount : {A : Ty L.Base} → {Γ : Ctx L.Base} → Producer L A Γ → Nat
  | _, _, .var | _, _, .unit => 0
  | _, _, .inl p | _, _, .inr p => p.primCount
  | _, _, .prim _ p => p.primCount + 1
  | _, _, .pair p _ q => p.primCount + q.primCount

def Sub.swapTop (A B : Ty L.Base) (Γ : Ctx L.Base) : Sub L (A :: B :: Γ) (B :: A :: Γ) :=
  ⟨.var, Cover.right (.left (Cover.allRight Γ)), Sub.identity _⟩

def Producer.subst : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → Producer L A Γ → Sub L Γ Δ → Producer L A Δ
  | _, _, _, .var, s => s.single
  | _, _, _, .prim op p, s => .prim op (p.subst s)
  | _, _, _, .unit, ⟨⟨⟨rfl⟩⟩⟩ => .unit
  | _, _, _, .inl p, s => .inl (p.subst s)
  | _, _, _, .inr q, s => .inr (q.subst s)
  | _, _, _, .pair p w q, s =>
    let r := Sub.divide w s
    Sonatina.Sequent.pair ⟨p.subst r.px, r.sep, q.subst r.qx⟩

mutual
  def Consumer.subst : {A : Ty L.Base} → {D Γ Δ : Ctx L.Base} →
      Consumer L A D Γ → Sub L Γ Δ → Consumer L A D Δ
    | _, _, _, _, .absurd, ⟨⟨⟨rfl⟩⟩⟩ => .absurd
    | _, _, _, _, .covar i, ⟨⟨⟨rfl⟩⟩⟩ => .covar i
    | _, _, _, _, .muTilde body, s => .muTilde (body.subst (s.lift _))
    | _, _, _, _, .drop d, s => .drop (d.subst s)
    | _, _, _, _, .caseSum l w r, s =>
      let t := Sub.divide w s
      .caseSum (l.subst t.px) t.sep (r.subst t.qx)
    | _, _, _, _, .split body, s => .split (body.subst ((s.lift _).lift _))

  def Command.subst : {D Γ Δ : Ctx L.Base} →
      Command L D Γ → Sub L Γ Δ → Command L D Δ
    | _, _, _, .loop p w k, s =>
      let r := Sub.divide w s
      .loop (p.subst r.px) r.sep (k.subst r.qx)
    | _, _, _, .cut p w c, s =>
      let r := Sub.divide w s
      .cut (p.subst r.px) r.sep (c.subst r.qx)
    | _, _, _, .join d w c, s =>
      let r := Sub.divide w s
      .join (d.subst r.px) r.sep (c.subst r.qx)
    | _, _, _, .perform op p w c, s =>
      let r := Sub.divide w s
      .perform op (p.subst r.px) r.sep (c.subst r.qx)
end

/-! ## Data and computations -/

def Val {Base : Type s} (V : Base → Type v) : Ty Base → Type v
  | .base a => V a
  | .zero => PEmpty.{v + 1}
  | .one => PUnit.{v + 1}
  | .tensor A B => Val V A × Val V B
  | .sum A B => Sum (Val V A) (Val V B)

abbrev Env {Base : Type s} (V : Base → Type v) := All (Val V)

def ExitVal {Base : Type s} (V : Base → Type v) : Ctx Base → Type v
  | [] => PEmpty.{v + 1}
  | A :: D => Sum (Val V A) (ExitVal V D)

def ExitVal.inject {Base : Type s} {V : Base → Type v} {A : Ty Base} :
    {D : Ctx Base} → Elem A D → Val V A → ExitVal V D
  | _, .here, a => .inl a
  | _, .there i, a => .inr (inject i a)

def ExitVal.get {Base : Type s} {V : Base → Type v} {A : Ty Base}
    (z : ExitVal V [A]) : Val V A := Sum.elim id PEmpty.elim z

abbrev PureOp (L : Sig) (V : L.Base → Type v) :=
  {A B : Ty L.Base} → L.Pure A B → Val V A → Val V B

abbrev NoEff (L : Sig) := {A B : Ty L.Base} → L.Eff A B → False

structure Model.{s₀,p₀,e₀,v₀,c₀} (L : Sig.{s₀,p₀,e₀}) where
  ValBase : L.Base → Type v₀
  pureOp : PureOp L ValBase
  Comp : Type v₀ → Type c₀
  ret : {X : Type v₀} → X → Comp X
  bind : {X Y : Type v₀} → Comp X → (X → Comp Y) → Comp Y
  effOp : {A B : Ty L.Base} → {X : Type v₀} → L.Eff A B → Val ValBase A →
    (Val ValBase B → Comp X) → Comp X

/-- Equations need only hold at the model's chosen equivalence. Algebraicity
lets a surrounding continuation move inside each operation. -/
structure LawfulModel.{s₀,p₀,e₀,v₀,c₀} (L : Sig.{s₀,p₀,e₀}) extends Model.{s₀,p₀,e₀,v₀,c₀} L where
  Rel : {X : Type v₀} → Comp X → Comp X → Prop
  refl : ∀ {X} (x : Comp X), Rel x x
  symm : ∀ {X} {x y : Comp X}, Rel x y → Rel y x
  trans : ∀ {X} {x y z : Comp X}, Rel x y → Rel y z → Rel x z
  bindCongr : ∀ {X Y} {x y : Comp X} {f g : X → Comp Y}, Rel x y →
    (∀ a, Rel (f a) (g a)) → Rel (bind x f) (bind y g)
  retBind : ∀ {X Y} (x : X) (k : X → Comp Y), Rel (bind (ret x) k) (k x)
  bindRet : ∀ {X} (x : Comp X), Rel (bind x ret) x
  bindAssoc : ∀ {X Y Z} (x : Comp X) (f : X → Comp Y) (g : Y → Comp Z),
    Rel (bind (bind x f) g) (bind x (fun a => bind (f a) g))
  effOpCongr : ∀ {A B X} (op : L.Eff A B) (a : Val ValBase A) {k l : Val ValBase B → Comp X},
    (∀ y, Rel (k y) (l y)) → Rel (effOp op a k) (effOp op a l)
  effOpBind : ∀ {A B X Y} (op : L.Eff A B) (a : Val ValBase A)
    (k : Val ValBase B → Comp X) (f : X → Comp Y),
    Rel (bind (effOp op a k) f) (effOp op a (fun b => bind (k b) f))

theorem LawfulModel.ofEq (M : LawfulModel L) {X} {x y : M.Comp X} (h : x = y) :
    M.Rel x y := h ▸ M.refl x

def LawfulModel.pure (L : Sig) (V : L.Base → Type v) (ops : PureOp L V) (h : NoEff L) :
    LawfulModel L where
  ValBase := V
  pureOp := ops
  Comp X := X
  ret x := x
  bind x k := k x
  effOp op _ _ := (h op).elim
  Rel := Eq
  refl := Eq.refl
  symm := Eq.symm
  trans := Eq.trans
  bindCongr e k := by cases e; exact k _
  retBind _ _ := rfl
  bindRet _ := rfl
  bindAssoc _ _ _ := rfl
  effOpCongr := fun op _ => fun _ => (h op).elim
  effOpBind op _ _ _ := (h op).elim

abbrev Structural.valBase : Empty → Type := fun _ => Empty
def Structural.pureOp : PureOp Structural valBase := fun op => nomatch op
theorem Structural.noEff : NoEff Structural := fun op => nomatch op
abbrev Structural.model : LawfulModel Structural :=
  LawfulModel.pure Structural valBase pureOp noEff

structure Request (L : Sig) (V : L.Base → Type v) where
  {input output : Ty L.Base}
  op : L.Eff input output
  arg : Val V input

abbrev Eff (L : Sig) (V : L.Base → Type v) : Container where
  Shape := Request L V
  Pos q := Val V q.output

@[reducible] def Model.free (L : Sig) (V : L.Base → Type v) (ops : PureOp L V) :
    Model L where
  ValBase := V
  pureOp := ops
  Comp := Container.Free (Eff L V)
  ret := .pure
  bind := Container.Free.bind
  effOp op a k := Container.Free.request (C := Eff L V) ⟨op, a⟩ k

def LawfulModel.free (L : Sig) (V : L.Base → Type v) (ops : PureOp L V) :
    LawfulModel L where
  toModel := Model.free L V ops
  Rel := Container.Free.Agreement
  refl := Container.Free.Agreement.refl
  symm := Container.Free.Agreement.symm
  trans := Container.Free.Agreement.trans
  bindCongr := Container.Free.Agreement.bind
  retBind x k := .refl (k x)
  bindRet := Container.Free.bindPure
  bindAssoc x f g := Container.Free.bindAssoc f g x
  effOpCongr := fun op a => fun h => Container.Free.Agreement.request (C := Eff L V) ⟨op, a⟩ h
  effOpBind _ _ _ _ := .refl _

def Producer.evalVal (V : L.Base → Type v) (ops : PureOp L V) :
    {A : Ty L.Base} → {Γ : Ctx L.Base} → Producer L A Γ → Env V Γ → Val V A
  | _, _, .var, ρ => ρ.1
  | _, _, .unit, _ => ⟨⟩
  | _, _, .inl p, ρ => .inl (p.evalVal V ops ρ)
  | _, _, .inr q, ρ => .inr (q.evalVal V ops ρ)
  | _, _, .prim op p, ρ => ops op (p.evalVal V ops ρ)
  | _, _, .pair p w q, ρ =>
    let r := w.split ρ
    (p.evalVal V ops r.1, q.evalVal V ops r.2)

@[inline] abbrev Producer.eval (M : Model L) (p : Producer L A Γ) :=
  p.evalVal M.ValBase M.pureOp

def resume (M : Model L) (x : M.Comp (ExitVal M.ValBase (A :: D)))
    (k : Val M.ValBase A → M.Comp (ExitVal M.ValBase D)) : M.Comp (ExitVal M.ValBase D) :=
  M.bind x (Sum.elim k M.ret)

/-- A step returns the next state on the left and the final result on the right. -/
structure ElgotModel.{s₀,p₀,e₀,v₀,c₀} (L : Sig.{s₀,p₀,e₀}) extends Model.{s₀,p₀,e₀,v₀,c₀} L where
  iter : {X Y : Type v₀} → (X → Comp (X ⊕ Y)) → X → Comp Y

/-- Iteration respects the chosen observation, including changes of state by pure maps. -/
structure LawfulElgotModel.{s₀,p₀,e₀,v₀,c₀} (L : Sig.{s₀,p₀,e₀})
    extends LawfulModel.{s₀,p₀,e₀,v₀,c₀} L, ElgotModel.{s₀,p₀,e₀,v₀,c₀} L where
  iterCongr : ∀ {X Y} {f g : X → Comp (X ⊕ Y)}, (∀ a, Rel (f a) (g a)) →
    ∀ a, Rel (iter f a) (iter g a)
  iterFix : ∀ {X Y} (f : X → Comp (X ⊕ Y)) a,
    Rel (iter f a) (bind (f a) (Sum.elim (iter f) ret))
  iterNatural : ∀ {X Y Z} (f : X → Comp (X ⊕ Y)) (k : Y → Comp Z) a,
    Rel (bind (iter f a) k) (iter (fun x => bind (f x)
      (Sum.elim (fun x => ret (.inl x)) (fun y => bind (k y) (fun z => ret (.inr z))))) a)
  iterCodiag : ∀ {X Y} (f : X → Comp (X ⊕ (X ⊕ Y))) a,
    Rel (iter (iter f) a) (iter (fun x => bind (f x) (fun z => ret (Sum.elim Sum.inl id z))) a)
  iterUniform : ∀ {X Y Z} (f : X → Comp (X ⊕ Y)) (g : Z → Comp (Z ⊕ Y)) (h : Z → X),
    (∀ z, Rel (f (h z)) (bind (g z) (fun t => ret (Sum.map h id t)))) →
      ∀ z, Rel (iter f (h z)) (iter g z)

mutual
  def Consumer.eval (M : ElgotModel L) : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      Consumer L A D Γ → Env M.ValBase Γ → Val M.ValBase A → M.Comp (ExitVal M.ValBase D)
    | _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, .covar i, _, x => M.ret (ExitVal.inject i x)
    | _, _, _, .muTilde d, ρ, x => d.eval M ⟨x, ρ⟩
    | _, _, _, .drop d, ρ, _ => d.eval M ρ
    | _, _, _, .caseSum l w r, ρ, x => Sum.elim (l.eval M (w.split ρ).1) (r.eval M (w.split ρ).2) x
    | _, _, _, .split d, ρ, x => d.eval M ⟨x.1, x.2, ρ⟩

  def Command.eval (M : ElgotModel L) : {D Γ : Ctx L.Base} →
      Command L D Γ → Env M.ValBase Γ → M.Comp (ExitVal M.ValBase D)
    | _, _, .loop p w k, ρ =>
      let r := w.split ρ
      M.iter (k.eval M r.2) (p.eval M.toModel r.1)
    | _, _, .cut p w k, ρ =>
      let r := w.split ρ
      k.eval M r.2 (p.eval M.toModel r.1)
    | _, _, .join d w k, ρ =>
      let r := w.split ρ
      resume M.toModel (d.eval M r.1) (k.eval M r.2)
    | _, _, .perform op p w k, ρ =>
      let r := w.split ρ
      M.effOp op (p.eval M.toModel r.1) (k.eval M r.2)
end

/-! ## Pure fragments of a mixed signature -/

-- One traversal, with independent tests for requests and back edges.
-- The conjunction keeps the proof shape of cases and joins for runPure.
mutual
  def Consumer.permits (effects loops : Bool) : {A : Ty L.Base} → {D Γ : Ctx L.Base} → Consumer L A D Γ → Prop
    | _, _, _, .absurd | _, _, _, .covar _ => True
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split d => d.permits effects loops
    | _, _, _, .caseSum l _ r => l.permits effects loops ∧ r.permits effects loops

  def Command.permits (effects loops : Bool) : {D Γ : Ctx L.Base} → Command L D Γ → Prop
    | _, _, .loop _ _ k => (match loops with | false => False | true => k.permits effects loops)
    | _, _, .cut _ _ k => k.permits effects loops
    | _, _, .join d _ k => d.permits effects loops ∧ k.permits effects loops
    | _, _, .perform _ _ _ k => (match effects with | false => False | true => k.permits effects loops)
end

mutual
  def Consumer.decidePermits (effects loops : Bool) : {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      Decidable (k.permits effects loops)
    | _, _, _, .absurd | _, _, _, .covar _ => .isTrue True.intro
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split d => d.decidePermits effects loops
    | _, _, _, .caseSum l _ r =>
      match l.decidePermits effects loops with
      | .isFalse h => .isFalse fun e => h e.1
      | .isTrue hl =>
        match r.decidePermits effects loops with
        | .isFalse h => .isFalse fun e => h e.2
        | .isTrue hr => .isTrue ⟨hl, hr⟩

  def Command.decidePermits (effects loops : Bool) : {D Γ : Ctx L.Base} → (d : Command L D Γ) → Decidable (d.permits effects loops)
    | _, _, .loop _ _ k => by
      cases loops
      · exact .isFalse id
      · exact k.decidePermits effects true
    | _, _, .cut _ _ k => k.decidePermits effects loops
    | _, _, .join d _ k =>
      match d.decidePermits effects loops with
      | .isFalse h => .isFalse fun e => h e.1
      | .isTrue hd =>
        match k.decidePermits effects loops with
        | .isFalse h => .isFalse fun e => h e.2
        | .isTrue hk => .isTrue ⟨hd, hk⟩
    | _, _, .perform _ _ _ k => by
      cases effects
      · exact .isFalse id
      · exact k.decidePermits true loops
end

abbrev Consumer.isPure (k : Consumer L A D Γ) : Prop := k.permits false true
abbrev Consumer.isAcyclic (k : Consumer L A D Γ) : Prop := k.permits true false
abbrev Consumer.isStraight (k : Consumer L A D Γ) : Prop := k.permits false false

abbrev Command.isPure (d : Command L D Γ) : Prop := d.permits false true
def Command.decidePure (d : Command L D Γ) : Decidable d.isPure := d.decidePermits false true
abbrev Command.isAcyclic (d : Command L D Γ) : Prop := d.permits true false
def Command.decideAcyclic (d : Command L D Γ) : Decidable d.isAcyclic := d.decidePermits true false
/-- No effects and no back edges. The command may still branch. -/
abbrev Command.isStraight (d : Command L D Γ) : Prop := d.permits false false

abbrev Acyclic (L : Sig) (D Γ : Ctx L.Base) := {d : Command L D Γ // d.isAcyclic}

mutual
  theorem Consumer.pureOf (no : NoEff L) : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      (k : Consumer L A D Γ) → k.isPure
    | _, _, _, .absurd | _, _, _, .covar _ => True.intro
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split d => d.pureOf no
    | _, _, _, .caseSum l _ r => ⟨l.pureOf no, r.pureOf no⟩

  theorem Command.pureOf (no : NoEff L) : {D Γ : Ctx L.Base} → (d : Command L D Γ) → d.isPure
    | _, _, .loop _ _ k | _, _, .cut _ _ k => k.pureOf no
    | _, _, .join d _ k => ⟨d.pureOf no, k.pureOf no⟩
    | _, _, .perform op _ _ _ => no op
end

mutual
  theorem Consumer.acyclicOfStraight : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      (k : Consumer L A D Γ) → k.isStraight → k.isAcyclic
    | _, _, _, .absurd, _ | _, _, _, .covar _, _ => True.intro
    | _, _, _, .muTilde d, h | _, _, _, .drop d, h | _, _, _, .split d, h => d.acyclicOfStraight h
    | _, _, _, .caseSum l _ r, h => ⟨l.acyclicOfStraight h.1, r.acyclicOfStraight h.2⟩

  theorem Command.acyclicOfStraight : {D Γ : Ctx L.Base} → (d : Command L D Γ) → d.isStraight → d.isAcyclic
    | _, _, .cut _ _ k, h => k.acyclicOfStraight h
    | _, _, .join d _ k, h => ⟨d.acyclicOfStraight h.1, k.acyclicOfStraight h.2⟩
    | _, _, .perform _ _ _ _, h => False.elim (h)
    | _, _, .loop _ _ _, h => False.elim h
end

mutual
  theorem Consumer.straight : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      (k : Consumer L A D Γ) → k.isPure → k.isAcyclic → k.isStraight
    | _, _, _, .absurd, _, _ | _, _, _, .covar _, _, _ => True.intro
    | _, _, _, .muTilde d, h, a | _, _, _, .drop d, h, a | _, _, _, .split d, h, a => d.straight h a
    | _, _, _, .caseSum l _ r, h, a => ⟨l.straight h.1 a.1, r.straight h.2 a.2⟩

  theorem Command.straight : {D Γ : Ctx L.Base} → (d : Command L D Γ) →
      d.isPure → d.isAcyclic → d.isStraight
    | _, _, .cut _ _ k, h, a => k.straight h a
    | _, _, .join d _ k, h, a => ⟨d.straight h.1 a.1, k.straight h.2 a.2⟩
    | _, _, .perform _ _ _ _, h, _ => False.elim h
    | _, _, .loop _ _ _, _, h => False.elim h
end

theorem Consumer.straightOf (no : NoEff L) (k : Consumer L A D Γ) (ha : k.isAcyclic) :
    k.isStraight := k.straight (k.pureOf no) ha

theorem Command.straightOf (no : NoEff L) (d : Command L D Γ) (ha : d.isAcyclic) :
    d.isStraight := d.straight (d.pureOf no) ha

mutual
  def Consumer.evalAcyclic (M : Model L) : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      (k : Consumer L A D Γ) → k.isAcyclic → Env M.ValBase Γ → Val M.ValBase A → M.Comp (ExitVal M.ValBase D)
    | _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, .covar i, _, _, x => M.ret (ExitVal.inject i x)
    | _, _, _, .muTilde d, h, ρ, x => d.evalAcyclic M h ⟨x, ρ⟩
    | _, _, _, .drop d, h, ρ, _ => d.evalAcyclic M h ρ
    | _, _, _, .caseSum l w r, h, ρ, x =>
      Sum.elim (l.evalAcyclic M h.1 (w.split ρ).1) (r.evalAcyclic M h.2 (w.split ρ).2) x
    | _, _, _, .split d, h, ρ, x => d.evalAcyclic M h ⟨x.1, x.2, ρ⟩

  def Command.evalAcyclic (M : Model L) : {D Γ : Ctx L.Base} →
      (d : Command L D Γ) → d.isAcyclic → Env M.ValBase Γ → M.Comp (ExitVal M.ValBase D)
    | _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, .cut p w k, h, ρ =>
      let r := w.split ρ
      k.evalAcyclic M h r.2 (p.eval M r.1)
    | _, _, .join d w k, h, ρ =>
      let r := w.split ρ
      resume M (d.evalAcyclic M h.1 r.1) (k.evalAcyclic M h.2 r.2)
    | _, _, .perform op p w k, h, ρ =>
      let r := w.split ρ
      M.effOp op (p.eval M r.1) (k.evalAcyclic M h r.2)
end

abbrev Command.evalFree (V : L.Base → Type v) (ops : PureOp L V) (d : Command L D Γ) :=
  d.evalAcyclic (Model.free L V ops)

abbrev Consumer.evalFree (V : L.Base → Type v) (ops : PureOp L V) (k : Consumer L A D Γ) :=
  k.evalAcyclic (Model.free L V ops)

mutual
  def Consumer.runPure (V : L.Base → Type v) (ops : PureOp L V) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      k.isStraight → Env V Γ → Val V A → ExitVal V D
    | _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, .covar i, _, _, x => ExitVal.inject i x
    | _, _, _, .muTilde d, h, ρ, x => d.runPure V ops h ⟨x, ρ⟩
    | _, _, _, .drop d, h, ρ, _ => d.runPure V ops h ρ
    | _, _, _, .caseSum l w r, h, ρ, x =>
      Sum.elim (l.runPure V ops h.1 (w.split ρ).1) (r.runPure V ops h.2 (w.split ρ).2) x
    | _, _, _, .split d, h, ρ, x => d.runPure V ops h ⟨x.1, x.2, ρ⟩

  def Command.runPure (V : L.Base → Type v) (ops : PureOp L V) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → d.isStraight → Env V Γ → ExitVal V D
    | _, _, .cut p w k, h, ρ =>
      let r := w.split ρ
      k.runPure V ops h r.2 (p.evalVal V ops r.1)
    | _, _, .join d w k, h, ρ =>
      let r := w.split ρ
      Sum.elim (k.runPure V ops h.2 r.2) id (d.runPure V ops h.1 r.1)
    | _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, .perform _ _ _ _, h, _ => False.elim h
end

def Structural.run {R : Ty Empty} {Γ : Ctx Empty} (d : Command Structural [R] Γ)
    (ha : d.isAcyclic) (ρ : Env valBase Γ) : Val valBase R :=
  ExitVal.get (d.runPure valBase pureOp (d.straightOf noEff ha) ρ)

private theorem resumeCongr (M : LawfulModel L) {x y : M.Comp (ExitVal M.ValBase (A :: D))}
    {k l : Val M.ValBase A → M.Comp (ExitVal M.ValBase D)}
    (h : M.Rel x y) (g : ∀ a, M.Rel (k a) (l a)) :
    M.Rel (resume M.toModel x k) (resume M.toModel y l) :=
  M.bindCongr h fun z => by cases z with
    | inl a => exact g a
    | inr _ => exact M.refl _

mutual
  theorem Consumer.evalRunPure (M : LawfulModel L) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      (h : k.isStraight) → (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.evalAcyclic M.toModel (k.acyclicOfStraight h) ρ x) (M.ret (k.runPure M.ValBase M.pureOp h ρ x))
    | _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, .covar _, _, _, _ => M.refl _
    | _, _, _, .muTilde d, h, ρ, x => d.evalRunPure M h ⟨x, ρ⟩
    | _, _, _, .drop d, h, ρ, _ => d.evalRunPure M h ρ
    | _, _, _, .caseSum l w r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalRunPure M h.1 (w.split ρ).1 a
      | inr b => exact r.evalRunPure M h.2 (w.split ρ).2 b
    | _, _, _, .split d, h, ρ, x => d.evalRunPure M h ⟨x.1, x.2, ρ⟩

  theorem Command.evalRunPure (M : LawfulModel L) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (h : d.isStraight) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.evalAcyclic M.toModel (d.acyclicOfStraight h) ρ) (M.ret (d.runPure M.ValBase M.pureOp h ρ))
    | _, _, .cut p w k, h, ρ => k.evalRunPure M h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, .join d w k, h, ρ => by
      let r := w.split ρ
      dsimp only [Command.evalAcyclic, Command.runPure, resume]
      refine M.trans (M.bindCongr (d.evalRunPure M h.1 r.1) (fun _ => M.refl _))
        (M.trans (M.retBind _ _) ?_)
      cases d.runPure M.ValBase M.pureOp h.1 (w.split ρ).1 with
      | inl x => exact k.evalRunPure M h.2 r.2 x
      | inr _ => exact M.refl _
    | _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, .perform _ _ _ _, h, _ => False.elim h
end

mutual
  theorem Consumer.evalOfAcyclic (M : LawfulElgotModel L) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      (h : k.isAcyclic) → (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.eval M.toElgotModel ρ x) (k.evalAcyclic M.toModel h ρ x)
    | _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, .covar _, _, _, _ => M.refl _
    | _, _, _, .muTilde d, h, ρ, x => d.evalOfAcyclic M h ⟨x, ρ⟩
    | _, _, _, .drop d, h, ρ, _ => d.evalOfAcyclic M h ρ
    | _, _, _, .caseSum l w r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalOfAcyclic M h.1 (w.split ρ).1 a
      | inr b => exact r.evalOfAcyclic M h.2 (w.split ρ).2 b
    | _, _, _, .split d, h, ρ, x => d.evalOfAcyclic M h ⟨x.1, x.2, ρ⟩

  theorem Command.evalOfAcyclic (M : LawfulElgotModel L) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (h : d.isAcyclic) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.eval M.toElgotModel ρ) (d.evalAcyclic M.toModel h ρ)
    | _, _, .cut p w k, h, ρ => k.evalOfAcyclic M h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, .join d w k, h, ρ =>
      resumeCongr M.toLawfulModel (d.evalOfAcyclic M h.1 (w.split ρ).1)
        (k.evalOfAcyclic M h.2 (w.split ρ).2)
    | _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, .perform op p w k, h, ρ =>
      M.effOpCongr op (p.eval M.toModel (w.split ρ).1) (k.evalOfAcyclic M h (w.split ρ).2)
end

theorem Command.evalStraight (M : LawfulElgotModel L) (d : Command L D Γ)
    (h : d.isStraight) (ρ : Env M.ValBase Γ) :
    M.Rel (d.eval M.toElgotModel ρ) (M.ret (d.runPure M.ValBase M.pureOp h ρ)) :=
  M.trans (d.evalOfAcyclic M (d.acyclicOfStraight h) ρ) (d.evalRunPure M.toLawfulModel h ρ)

/-! ## Interpreting free request trees -/

def Model.fold (M : Model L) {X} : Container.Free (Eff L M.ValBase) X → M.Comp X
  | .pure x => M.ret x
  | .request q k => M.effOp q.op q.arg (fun b => M.fold (k b))

private theorem foldBind (M : LawfulModel.{s,p,e,v,c} L) {X Y : Type v}
    (x : Container.Free (Eff L M.ValBase) X)
    (k : X → Container.Free (Eff L M.ValBase) Y) (l : X → M.Comp Y)
    (h : ∀ a, M.Rel (M.fold (k a)) (l a)) :
    M.Rel (M.fold (x.bind k)) (M.bind (M.fold x) l) := by
  induction x with
  | pure a => exact M.trans (h a) (M.symm (M.retBind a l))
  | request q _ ih =>
    exact M.trans (M.effOpCongr q.op q.arg ih) (M.symm (M.effOpBind q.op q.arg _ _))

mutual
  theorem Consumer.evalFold (M : LawfulModel L) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) → (h : k.isAcyclic) →
      (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (M.fold (k.evalFree M.ValBase M.pureOp h ρ x)) (k.evalAcyclic M.toModel h ρ x)
    | _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, .covar _, _, _, _ => M.refl _
    | _, _, _, .muTilde d, h, ρ, x => d.evalFold M h ⟨x, ρ⟩
    | _, _, _, .drop d, h, ρ, _ => d.evalFold M h ρ
    | _, _, _, .caseSum l w r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalFold M h.1 (w.split ρ).1 a
      | inr b => exact r.evalFold M h.2 (w.split ρ).2 b
    | _, _, _, .split d, h, ρ, x => d.evalFold M h ⟨x.1, x.2, ρ⟩

  theorem Command.evalFold (M : LawfulModel L) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (h : d.isAcyclic) → (ρ : Env M.ValBase Γ) →
      M.Rel (M.fold (d.evalFree M.ValBase M.pureOp h ρ)) (d.evalAcyclic M.toModel h ρ)
    | _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, .cut p w k, h, ρ => k.evalFold M h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, .perform op p w k, h, ρ =>
      M.effOpCongr op (p.eval M.toModel (w.split ρ).1) (k.evalFold M h (w.split ρ).2)
    | _, _, .join d w k, h, ρ => by
      let r := w.split ρ
      let free := Model.free L M.ValBase M.pureOp
      refine M.trans (foldBind M (d.evalAcyclic free h.1 r.1) (Sum.elim (k.evalAcyclic free h.2 r.2) free.ret)
        (Sum.elim (k.evalAcyclic M.toModel h.2 r.2) M.ret) ?_) (M.bindCongr (d.evalFold M h.1 r.1) (fun _ => M.refl _))
      intro z
      cases z with
      | inl a => exact k.evalFold M h.2 r.2 a
      | inr _ => exact M.refl _
end

/-! ## Interpreting simultaneous substitutions -/

/-- Read the replacements for Γ using the environment on their joint support Δ. -/
def Sub.env (M : Model L) : {Γ Δ : Ctx L.Base} → Sub L Γ Δ → Env M.ValBase Δ → Env M.ValBase Γ
  | [], _, _, _ => ⟨⟩
  | _ :: _, _, s, ρ =>
    let r := Cover.split s.sep ρ
    ⟨Producer.eval M s.px r.1, Sub.env M s.qx r.2⟩

namespace Sub

private theorem envLift (M : Model L) (x : Ty L.Base) (s : Sub L Γ Δ) (a : Val M.ValBase x) (ρ : Env M.ValBase Δ) :
    env M (lift x s) ⟨a, ρ⟩ = (a, env M s ρ) :=
  congrArg (fun r : _ × _ => (a, env M s r.2)) (Cover.splitAllRight ρ)

theorem envIdentity (M : Model L) : {Γ : Ctx L.Base} → (ρ : Env M.ValBase Γ) → env M (identity Γ) ρ = ρ
  | [], _ => rfl
  | x :: Γ, ρ => (envLift M x (identity Γ) ρ.1 ρ.2).trans
    (congrArg (fun τ => (ρ.1, τ)) (envIdentity M ρ.2))

private theorem runTransport (M : Model L) {x : Ty L.Base} (t : Producer L x Γ) (e : Γ = Δ)
    (ρ : Env M.ValBase Γ) :
    Producer.eval M (Eq.rec (motive := fun Λ _ => Producer L x Λ) t e)
      (Eq.rec (motive := fun Λ _ => Env M.ValBase Λ) ρ e) = t.eval M ρ := by
  cases e
  rfl

private theorem envSingle (M : Model L) {x : Ty L.Base} (s : Sub L [x] Γ) (ρ : Env M.ValBase Γ) :
    s.single.eval M ρ = (env M s ρ).1 := by
  cases s with
  | @mk a b t w e =>
    obtain ⟨⟨⟨e⟩⟩⟩ := e
    change b = [] at e
    cases e
    exact (congrArg (Producer.eval M (Eq.rec (motive := fun Λ _ => Producer L x Λ) t
      (Cover.emptyRightInv w))) (Cover.splitEmptyRight w ρ).symm).trans
      (runTransport M (x := x) t _ _)

private def both (M : Model L) (r : (Sub L Γ ∗ Sub L Δ) Ω) (ρ : Env M.ValBase Ω) : Env M.ValBase Γ × Env M.ValBase Δ :=
  let z := Cover.split r.sep ρ
  (env M r.px z.1, env M r.qx z.2)

private theorem bothComm (M : Model L) (r : (Sub L Γ ∗ Sub L Δ) Ω) (ρ : Env M.ValBase Ω) :
    both M r.comm ρ = (both M r ρ).swap :=
  congrArg (fun z : _ × _ => (env M r.qx z.1, env M r.px z.2)) (Cover.splitFlip r.sep ρ)

private theorem bothCons (M : Model L) {x : Ty L.Base} {Ξ : Ctx L.Base} (p : Producer L x Ξ) (w : Cover Ξ Θ Ω)
    (r : (Sub L Γ ∗ Sub L Δ) Θ) (ρ : Env M.ValBase Ω) :
    let a := w.split ρ
    let b := both M r a.2
    ((p.eval M a.1, b.1), b.2) =
      both M (Γ := x :: Γ) (PRSA.Star.assocLeft (P := Producer L x) ⟨p, w, r⟩) ρ :=
  congrArg (fun z : Env M.ValBase Ξ × Env M.ValBase r.left × Env M.ValBase r.right =>
    ((p.eval M z.1, env M r.px z.2.1), env M r.qx z.2.2))
    (Cover.splitAssocLeft w r.sep ρ)

/-- Dividing a substitution gives each child the same environment as splitting
the values of the replacements at the original cover. -/
private theorem envDivide (M : Model L) : {Γ Δ Θ : Ctx L.Base} → (w : Cover Γ Δ Θ) →
    {Ω : Ctx L.Base} → (s : Sub L Θ Ω) → (ρ : Env M.ValBase Ω) →
    w.split (env M s ρ) = both M (divide w s) ρ
  | _, _, _, .nil, _, s, ρ =>
    congrArg (fun z : _ × _ => (All.nil (P := Val M.ValBase), env M s z.2))
      (Cover.splitAllRight ρ).symm
  | _, _, _, .left (x := x) w, _, s, ρ =>
    let a := Cover.split s.sep ρ
    let v := Producer.eval M s.px a.1
    (congrArg (fun z : _ × _ => ((v, z.1), z.2)) (envDivide M w s.qx a.2)).trans
      (bothCons M (x := x) s.px s.sep (divide w s.qx) ρ)
  | Γ, _ :: Δ, _, .right (x := x) w, _, s, ρ =>
    let a := Cover.split s.sep ρ
    let v := Producer.eval M s.px a.1
    let r := divide w s.qx
    let ih := (congrArg Prod.swap (envDivide M w s.qx a.2)).trans
      (bothComm M r a.2).symm
    let step := (congrArg (fun z : _ × _ => ((v, z.1), z.2)) ih).trans
      (bothCons M (x := x) s.px s.sep r.comm ρ)
    (congrArg Prod.swap step).trans
      (bothComm M (Γ := x :: Δ) (Δ := Γ) (PRSA.Star.assocLeft (P := Producer L x)
        ⟨s.px, s.sep, r.comm⟩) ρ).symm
  | _, _, _, .both (x := x) w, _, s, ρ =>
    let a := Cover.split s.sep ρ
    let v := Producer.eval M s.px a.1
    let r := divide w s.qx
    let read := fun z : (Env M.ValBase s.left × Env M.ValBase r.left) ×
        (Env M.ValBase s.left × Env M.ValBase r.right) =>
      ((Producer.eval M s.px z.1.1, env M r.px z.1.2),
       (Producer.eval M s.px z.2.1, env M r.qx z.2.2))
    (congrArg (fun t : _ × _ => ((v, t.1), (v, t.2))) (envDivide M w s.qx a.2)).trans
      (congrArg read (Cover.splitDistribute s.sep r.sep ρ))

end Sub

/-- The two fresh inputs of a split remain in their binding order. -/
private theorem Sub.envPair (M : Model L) (s : Sub L Γ Δ) (x : Val M.ValBase A) (y : Val M.ValBase B) (ρ : Env M.ValBase Δ) :
    Sub.env M ((s.lift B).lift A) ⟨x, y, ρ⟩ = (x, y, Sub.env M s ρ) :=
  (Sub.envLift M A (s.lift B) x ⟨y, ρ⟩).trans
    (congrArg (fun τ => (x, τ)) (Sub.envLift M B s y ρ))

theorem Sub.envSwapTop (M : Model L) (A B : Ty L.Base) (Γ : Ctx L.Base)
    (a : Val M.ValBase A) (b : Val M.ValBase B) (ρ : Env M.ValBase Γ) :
    Sub.env M (Sub.swapTop A B Γ) ⟨b, a, ρ⟩ = (a, b, ρ) := by
  dsimp only [Sub.swapTop, Sub.env, Cover.split, Producer.eval, Producer.evalVal]
  rw [Cover.splitAllRight]
  exact congrArg (fun σ => (a, σ)) (Sub.envIdentity M (Γ := B :: Γ) ⟨b, ρ⟩)

/-! ## Semantic substitution -/

theorem Producer.substSound (M : Model L) : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → (p : Producer L A Γ) →
    (s : Sub L Γ Δ) → (ρ : Env M.ValBase Δ) → p.eval M (s.env M ρ) = (p.subst s).eval M ρ
  | _, _, _, .var, s, ρ => (Sub.envSingle M s ρ).symm
  | _, _, _, .prim op p, s, ρ => congrArg (M.pureOp op) (p.substSound M s ρ)
  | _, _, _, .unit, ⟨⟨⟨rfl⟩⟩⟩, _ => rfl
  | _, _, _, .inl p, s, ρ => congrArg Sum.inl (p.substSound M s ρ)
  | _, _, _, .inr q, s, ρ => congrArg Sum.inr (q.substSound M s ρ)
  | _, _, _, .pair p w q, s, ρ =>
    let r := Sub.divide w s
    let a := Cover.split r.sep ρ
    (congrArg (fun z : _ × _ => (p.eval M z.1, q.eval M z.2)) (Sub.envDivide M w s ρ)).trans
      (Prod.ext (p.substSound M r.px a.1) (q.substSound M r.qx a.2))

mutual
  theorem Consumer.evalSubst (M : LawfulElgotModel L) : {A : Ty L.Base} → {D Γ Δ : Ctx L.Base} →
      (c : Consumer L A D Γ) → (s : Sub L Γ Δ) → (ρ : Env M.ValBase Δ) → (x : Val M.ValBase A) →
      M.Rel (c.eval M.toElgotModel (s.env M.toModel ρ) x) ((c.subst s).eval M.toElgotModel ρ x)
    | _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, .covar _, ⟨⟨⟨rfl⟩⟩⟩, _, _ => M.refl _
    | A, _, _, _, .muTilde body, s, ρ, x => by
      change M.Rel (body.eval M.toElgotModel ⟨x, s.env M.toModel ρ⟩) _
      rw [← Sub.envLift]
      exact body.evalSubst M (s.lift A) ⟨x, ρ⟩
    | _, _, _, _, .drop d, s, ρ, _ => d.evalSubst M s ρ
    | _, _, _, _, .caseSum l w r, s, ρ, x => by
      let u := Sub.divide w s
      let a := Cover.split u.sep ρ
      dsimp only [Consumer.eval]
      rw [Sub.envDivide]
      cases x with
      | inl x => exact l.evalSubst M u.px a.1 x
      | inr y => exact r.evalSubst M u.qx a.2 y
    | .tensor A B, _, _, _, .split body, s, ρ, x => by
      change M.Rel (body.eval M.toElgotModel ⟨x.1, x.2, s.env M.toModel ρ⟩) _
      erw [← Sub.envPair M.toModel (A := A) (B := B) s x.1 x.2 ρ]
      exact body.evalSubst M ((s.lift B).lift A) ⟨x.1, x.2, ρ⟩

  theorem Command.evalSubst (M : LawfulElgotModel L) : {D Γ Δ : Ctx L.Base} →
      (d : Command L D Γ) → (s : Sub L Γ Δ) → (ρ : Env M.ValBase Δ) →
      M.Rel (d.eval M.toElgotModel (s.env M.toModel ρ)) ((d.subst s).eval M.toElgotModel ρ)
    | _, _, _, .loop p w k, s, ρ => by
      let r := Sub.divide w s
      let a := Cover.split r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      dsimp only [Sub.both]
      rw [Producer.substSound]
      exact M.iterCongr (k.evalSubst M r.qx a.2) _
    | _, _, _, .cut p w c, s, ρ => by
      let r := Sub.divide w s
      let a := Cover.split r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      dsimp only [Sub.both]
      rw [Producer.substSound]
      exact c.evalSubst M r.qx a.2 _
    | _, _, _, .join d w c, s, ρ => by
      let r := Sub.divide w s
      let a := Cover.split r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      exact resumeCongr M.toLawfulModel (d.evalSubst M r.px a.1) (c.evalSubst M r.qx a.2)
    | _, _, _, .perform op p w c, s, ρ => by
      let r := Sub.divide w s
      let a := Cover.split r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      dsimp only [Sub.both]
      rw [Producer.substSound]
      exact M.effOpCongr op _ (c.evalSubst M r.qx a.2)
end

/-- Reify the first substitution as a cut, keeping the producer shared. -/
theorem Command.anfPeel (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (body : Command L D (A :: Δ)) (ρ : Env M.ValBase Θ) :
    M.Rel ((body.subst ⟨p, w, Sub.identity Δ⟩).eval M.toElgotModel ρ)
      ((Command.cut p w (.muTilde body)).eval M.toElgotModel ρ) := by
  apply M.symm
  have h := body.evalSubst M ⟨p, w, Sub.identity Δ⟩ ρ
  change M.Rel (body.eval M.toElgotModel
    ⟨p.eval M.toModel (w.split ρ).1, Sub.env M.toModel (Sub.identity Δ) (w.split ρ).2⟩) _ at h
  rw [Sub.envIdentity] at h
  exact h

/-! ## Primitive occurrences under substitution -/

def Sub.primCount : {Γ Δ : Ctx L.Base} → Sub L Γ Δ → Nat
  | [], _, _ => 0
  | _ :: _, _, s => s.px.primCount + primCount s.qx

private theorem Sub.countSingle (s : Sub L [A] Γ) : s.single.primCount = s.primCount := by
  cases s with
  | @mk a b t w e =>
    obtain ⟨⟨⟨e⟩⟩⟩ := e
    change b = [] at e
    cases e
    change (Eq.rec (motive := fun Λ _ => Producer L A Λ) t (Cover.emptyRightInv w)).primCount =
      t.primCount + 0
    generalize Cover.emptyRightInv w = h
    cases h
    rfl

/-- Count the cost of each replacement at every use. The two operands
of a pair can receive the same producer through an overlapping cover. -/
def Producer.substCost : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
    Producer L A Γ → Sub L Γ Δ → Nat
  | _, _, _, .var, s => s.primCount
  | _, _, _, .unit, _ => 0
  | _, _, _, .inl p, s | _, _, _, .inr p, s | _, _, _, .prim _ p, s => p.substCost s
  | _, _, _, .pair p w q, s =>
    let r := Sub.divide w s
    p.substCost r.px + q.substCost r.qx

theorem Producer.primCountSubst : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
    (p : Producer L A Γ) → (s : Sub L Γ Δ) →
    (p.subst s).primCount = p.primCount + p.substCost s
  | _, _, _, .var, s => s.countSingle.trans (Nat.zero_add _).symm
  | _, _, _, .unit, ⟨⟨⟨rfl⟩⟩⟩ => rfl
  | _, _, _, .inl p, s | _, _, _, .inr p, s => p.primCountSubst s
  | _, _, _, .prim _ p, s =>
    (congrArg (· + 1) (p.primCountSubst s)).trans (Nat.add_right_comm _ _ _)
  | _, _, _, .pair p w q, s => by
    let r := Sub.divide w s
    change (p.subst r.px).primCount + (q.subst r.qx).primCount =
      p.primCount + q.primCount + (p.substCost r.px + q.substCost r.qx)
    rw [p.primCountSubst, q.primCountSubst, Nat.add_assoc,
      Nat.add_left_comm (p.substCost r.px), ← Nat.add_assoc]

/-! ## Reducing a principal cut without copying primitive trees -/

private def letCut (p : Producer L A Γ) (w : Cover Γ Δ Θ) (body : Command L D (A :: Δ)) :
    Command L D Θ :=
  match p.isVal with
  | true => body.subst ⟨p, w, Sub.identity Δ⟩
  | false => .cut p w (.muTilde body)

private def splitCut (p : Producer L A Γ) (v : Cover Γ Δ Θ) (q : Producer L B Δ)
    {Ξ : Ctx L.Base} (w : Cover Θ Ξ Ω) (body : Command L D (A :: B :: Ξ)) : Command L D Ω :=
  match p.isVal && q.isVal with
  | true =>
    let parts : ((Producer L A ∗ Producer L B) ∗ Sub L Ξ) Ω :=
      ⟨⟨p, v, q⟩, w, Sub.identity Ξ⟩
    body.subst parts.assoc
  | false => .cut (.pair p v q) w (.split body)

/-- A known injection retains the payload and just the inputs of its arm.
Overlaps with the payload remain live through the new cover. -/
private def selectArm {Ξ : Ctx L.Base} (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (i : Thin Ξ Δ) (k : Consumer L A D Ξ) : Thinned (Command L D) Θ :=
  let u := w.thinR i
  ⟨u.1, u.2.1, .cut p u.2.2 k⟩

set_option backward.match.sparseCases false in
/-- A principal reduction can release occurrences. The thinning records
where the remaining inputs came from, including at asymmetric cases. -/
def Command.reduce (d : Command L D Γ) : Thinned (Command L D) Γ :=
  match d with
  | .loop _ _ _ => .full d
  | .join _ _ _ => .full d
  | .perform _ _ _ _ => .full d
  | .cut p w k =>
    match k with
    | .absurd => .full d
    | .covar _ => .full d
    | .muTilde body => .full (letCut p w body)
    | .drop body => ⟨_, w.thinRight, body⟩
    | .caseSum l v r =>
      match p with
      | .var => .full d
      | .inl x => selectArm x w v.thinLeft l
      | .inr y => selectArm y w v.thinRight r
      | .prim _ _ => .full d
    | .split body =>
      match p with
      | .var => .full d
      | .pair x v y => .full (splitCut x v y w body)
      | .prim _ _ => .full d

private theorem letSound (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (body : Command L D (A :: Δ)) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut p w (.muTilde body)).eval M.toElgotModel ρ)
      ((letCut p w body).eval M.toElgotModel ρ) := by
  unfold letCut
  cases p.isVal
  · exact M.refl _
  · exact M.symm (Command.anfPeel M p w body ρ)

private theorem tensorSound (M : LawfulElgotModel L) {Ξ : Ctx L.Base} (p : Producer L A Γ)
    (w : Cover Γ Δ Θ) (q : Producer L B Δ) (z : Cover Θ Ξ Ω)
    (body : Command L D (A :: B :: Ξ)) (ρ : Env M.ValBase Ω) :
    M.Rel ((Command.cut (.pair p w q) z (.split body)).eval M.toElgotModel ρ)
      ((splitCut p w q z body).eval M.toElgotModel ρ) := by
  unfold splitCut
  cases p.isVal && q.isVal with
  | false => exact M.refl _
  | true =>
    let parts : ((Producer L A ∗ Producer L B) ∗ Sub L Ξ) Ω := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
    let a := z.split ρ
    let b := w.split a.1
    let applyBody := fun r : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
      body.eval M.toElgotModel ⟨p.eval M.toModel r.1, q.eval M.toModel r.2.1,
        Sub.env M.toModel (Sub.identity Ξ) r.2.2⟩
    refine M.trans (M.ofEq ?_) (body.evalSubst M parts.assoc ρ)
    calc
      _ = applyBody (b.1, b.2, a.2) :=
        congrArg (fun τ => body.eval M.toElgotModel ⟨p.eval M.toModel b.1, q.eval M.toModel b.2, τ⟩)
          (Sub.envIdentity M.toModel a.2).symm
      _ = _ := congrArg applyBody (Cover.splitAssoc w z ρ)

/-- Dropping the result releases precisely the producer-only inputs. -/
theorem Command.cutDrop (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (d : Command L D Δ) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut p w (.drop d)).eval M.toElgotModel ρ)
      (d.eval M.toElgotModel (w.thinRight.select ρ)) := by
  rw [w.selectRight]
  exact M.refl _

private theorem selectEval {Ξ : Ctx L.Base} (M : ElgotModel L)
    (p : Producer L A Γ) (w : Cover Γ Δ Θ) (i : Thin Ξ Δ) (k : Consumer L A D Ξ)
    (ρ : Env M.ValBase Θ) :
    let u := selectArm p w i k
    u.term.eval M (u.thin.select ρ) =
      k.eval M (i.select (w.split ρ).2) (p.eval M.toModel (w.split ρ).1) :=
  congrArg (fun r : Env M.ValBase Γ × Env M.ValBase Ξ => k.eval M r.2 (p.eval M.toModel r.1))
    (w.selectThinR i ρ)

theorem Command.reduceSound (M : LawfulElgotModel L) (d : Command L D Γ) (ρ : Env M.ValBase Γ) :
    M.Rel (d.eval M.toElgotModel ρ) (d.reduce.term.eval M.toElgotModel (d.reduce.thin.select ρ)) := by
  cases d with
  | loop | join | perform =>
    dsimp only [reduce, Thinned.full]
    rw [Thin.selectId]
    exact M.refl _
  | cut p w k =>
    cases k with
    | drop d => exact Command.cutDrop M p w d ρ
    | muTilde d =>
      dsimp only [reduce, Thinned.full]
      rw [Thin.selectId]
      exact letSound M p w d ρ
    | absurd | covar =>
      dsimp only [reduce, Thinned.full]
      rw [Thin.selectId]
      exact M.refl _
    | split d =>
      cases p with
      | var | prim =>
        dsimp only [reduce, Thinned.full]
        rw [Thin.selectId]
        exact M.refl _
      | pair x v y =>
        change M.Rel _ ((splitCut x v y w d).eval M.toElgotModel ((Thin.id Γ).select ρ))
        rw [Thin.selectId]
        exact tensorSound M x v y w d ρ
    | caseSum l v r =>
      cases p with
      | var | prim =>
        dsimp only [reduce, Thinned.full]
        rw [Thin.selectId]
        exact M.refl _
      | inl x =>
        have e := selectEval M.toElgotModel x w v.thinLeft l ρ
        rw [Cover.selectLeft] at e
        exact M.ofEq e.symm
      | inr y =>
        have e := selectEval M.toElgotModel y w v.thinRight r ρ
        rw [Cover.selectRight] at e
        exact M.ofEq e.symm

/-! ## Verification at a pure cut -/

abbrev valueInteraction {Base : Type s} (V : Base → Type v) (A : Ty Base)
    (Γ : Ctx Base) : Container where
  Shape := Env V Γ
  Pos _ := Val V A

abbrev interaction {Base : Type s} (V : Base → Type v) (D Γ : Ctx Base) : Container where
  Shape := Env V Γ
  Pos _ := ExitVal V D

section
variable (V : L.Base → Type v) (ops : PureOp L V)

/-- Reuse dependent evidence at the same admission when both fillings
return the very same exit and payload. Reconstruction supplies purity and
acyclicity of the original filling. Other fillings are unrestricted. -/
def Command.refill {X : Type x} {K : X → Command L D Γ} {d : Command L D Γ}
    (hd : d.isStraight)
    (S : Container.DepPoly.{_, _, a, b} (interaction V D Γ))
    (f : Hole.Factor K d) (replacement : X) (hr : (K replacement).isStraight)
    (same : ∀ ρ : Env V Γ, S.Pre ρ → (K f.original).runPure V ops (f.rebuild.symm ▸ hd) ρ =
      (K replacement).runPure V ops hr ρ)
    (good : Container.Evidence S (d.runPure V ops hd)) :
    Container.Evidence S ((K replacement).runPure V ops hr) := by
  obtain ⟨original, rfl⟩ := f
  exact fun ρ h => Eq.rec (motive := fun z _ => S.Post ρ h z) (good ρ h) (same ρ h)

def Consumer.lens (k : Consumer L A D Δ) (hk : k.isStraight) (w : Cover Γ Δ Θ) :
    Container.Hom (interaction V D Θ) (valueInteraction V A Γ) where
  shape ρ := (w.split ρ).1
  position ρ := k.runPure V ops hk (w.split ρ).2

theorem Consumer.runCut (k : Consumer L A D Δ) (hk : k.isStraight) (w : Cover Γ Δ Θ)
    (p : Producer L A Γ) :
    (k.lens V ops hk w).run (p.evalVal V ops) =
      (Command.cut p w k).runPure V ops hk := rfl

abbrev Consumer.Accepts (k : Consumer L A D Δ) (hk : k.isStraight) (w : Cover Γ Δ Θ)
    (P : Container.DepPoly.{_, _, i, j} (valueInteraction V A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction V D Θ)) :=
  (k.lens V ops hk w).Lift S P

/-- Each extension supplies the same cover to the verification and the cut.
The admission can depend on the ambient inputs but not on a future reply. -/
def Producer.verifyCut (p : Producer L A Γ) :
    PRSA.DWand (fun Θ (s : (Producer L A ∗ (fun Δ => Consumer L A D Δ)) Θ) =>
      (hk : s.qx.isStraight) →
      {P : Container.DepPoly.{_, _, i, j} (valueInteraction V A s.left)} →
      {S : Container.DepPoly.{_, _, a, b} (interaction V D Θ)} →
      Container.Evidence P (s.px.evalVal V ops) →
      s.qx.Accepts V ops hk s.sep P S →
      Container.Evidence S ((cut s).runPure V ops hk)) p :=
  fun {_ _} _ _ _ {_ _} good accept ρ h => (accept ρ h).eval good

end

variable {E : Ctx L.Base}

/-! ## Routing exits -/

/-- Each exit occurrence supplies a pure payload adapter and its new destination. -/
abbrev Route (L : Sig) (D E : Ctx L.Base) :=
  (A : Ty L.Base) → Elem A D → (B : Ty L.Base) × Producer L B [A] × Elem B E

/-- A join binds the head and routes only the outer exits. -/
def Route.lift (r : Route L D E) (A : Ty L.Base) : Route L (A :: D) (A :: E) :=
  fun _ i => i.consCases
    (motive := fun B _ => (C : Ty L.Base) × Producer L C [B] × Elem C (A :: E))
    ⟨A, .var, .here⟩
    (fun B j => let z := r B j; ⟨z.1, z.2.1, .there z.2.2⟩)

def Route.head (A : Ty L.Base) (D : Ctx L.Base) : Route L [A] (A :: D)
  | _, .here => ⟨_, .var, .here⟩

def Route.send (M : Model L) : {D E : Ctx L.Base} → Route L D E →
    ExitVal M.ValBase D → ExitVal M.ValBase E
  | [], _, _, z => PEmpty.elim z
  | A :: _, _, r, .inl x =>
    let a := r A .here
    ExitVal.inject a.2.2 (a.2.1.eval M ⟨x, ⟨⟩⟩)
  | _ :: _, _, r, .inr z => send M (fun B i => r B (.there i)) z

theorem Route.sendInject (M : Model L) (r : Route L D E) (i : Elem A D) (x : Val M.ValBase A) :
    r.send M (ExitVal.inject i x) =
      ExitVal.inject (r A i).2.2 ((r A i).2.1.eval M ⟨x, ⟨⟩⟩) := by
  induction i with
  | here => rfl
  | there _ ih => exact ih (fun B i => r B (.there i))

private theorem sendThere (M : Model L) (r : Route L D E) (A : Ty L.Base)
    (z : ExitVal M.ValBase D) :
    (r.lift A).send M (.inr z) = Sum.inr (r.send M z) := by
  induction D with
  | nil => exact PEmpty.elim z
  | cons B D ih =>
    cases z with
    | inl x => rfl
    | inr z => exact ih (fun C i => r C (.there i)) z

/-- Insert a fresh local exit before the existing ones. -/
def Route.weaken (A : Ty L.Base) (D : Ctx L.Base) : Route L D (A :: D) :=
  fun T i => ⟨T, .var, .there i⟩

theorem Route.sendWeaken (N : Model L) (A : Ty L.Base) (z : ExitVal N.ValBase D) :
    (Route.weaken A D).send N z = Sum.inr z := by
  induction D generalizing A with
  | nil => exact PEmpty.elim z
  | cons B D ih =>
    cases z with
    | inl => rfl
    | inr z => exact (sendThere N (Route.weaken B D) A z).trans (congrArg Sum.inr (ih B z))

mutual
  def Consumer.route : {A : Ty L.Base} → {D Γ E : Ctx L.Base} →
      Consumer L A D Γ → Route L D E → Consumer L A E Γ
    | _, _, _, _, .absurd, _ => .absurd
    | A, _, _, _, .covar i, r =>
      let a := r A i
      .muTilde (.cut a.2.1 (.left .nil) (.covar a.2.2))
    | _, _, _, _, .muTilde d, r => .muTilde (d.route r)
    | _, _, _, _, .drop d, r => .drop (d.route r)
    | _, _, _, _, .caseSum l w h, r => .caseSum (l.route r) w (h.route r)
    | _, _, _, _, .split d, r => .split (d.route r)

  def Command.route : {D Γ E : Ctx L.Base} →
      Command L D Γ → Route L D E → Command L E Γ
    | _, _, _, .loop p w k, r => .loop p w (k.route (r.lift _))
    | _, _, _, .cut p w c, r => .cut p w (c.route r)
    | _, _, _, .join d w c, r => .join (d.route (r.lift _)) w (c.route r)
    | _, _, _, .perform op p w c, r => .perform op p w (c.route r)
end

private theorem resumeRoute (M : LawfulElgotModel L) (r : Route L D E)
    {x : M.Comp (ExitVal M.ValBase (A :: D))} {y : M.Comp (ExitVal M.ValBase (A :: E))}
    {k : Val M.ValBase A → M.Comp (ExitVal M.ValBase D)}
    {l : Val M.ValBase A → M.Comp (ExitVal M.ValBase E)}
    (h : M.Rel y (M.bind x (fun z => M.ret ((r.lift A).send M.toModel z))))
    (next : ∀ v, M.Rel (l v) (M.bind (k v) (fun z => M.ret (r.send M.toModel z)))) :
    M.Rel (resume M.toModel y l)
      (M.bind (resume M.toModel x k) (fun z => M.ret (r.send M.toModel z))) := by
  unfold resume
  refine M.trans (M.bindCongr h (fun _ => M.refl _)) (M.trans (M.bindAssoc _ _ _)
    (M.trans ?_ (M.symm (M.bindAssoc _ _ _))))
  apply M.bindCongr (M.refl _)
  intro z
  refine M.trans (M.retBind _ _) ?_
  cases z with
  | inl a => exact next a
  | inr z =>
    rw [sendThere]
    exact M.symm (M.retBind _ _)

mutual
  theorem Consumer.evalRoute (M : LawfulElgotModel L) : {A : Ty L.Base} → {D Γ E : Ctx L.Base} →
      (k : Consumer L A D Γ) → (r : Route L D E) → (ρ : Env M.ValBase Γ) →
      (x : Val M.ValBase A) → M.Rel ((k.route r).eval M.toElgotModel ρ x)
        (M.bind (k.eval M.toElgotModel ρ x) (fun z => M.ret (r.send M.toModel z)))
    | _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, .covar i, r, ρ, x => by
      refine M.symm (M.trans (M.retBind (ExitVal.inject i x) _) ?_)
      rw [Route.sendInject]
      exact M.refl _
    | _, _, _, _, .muTilde d, r, ρ, x => d.evalRoute M r ⟨x, ρ⟩
    | _, _, _, _, .drop d, r, ρ, _ => d.evalRoute M r ρ
    | _, _, _, _, .caseSum l w h, r, ρ, x => by
      cases x with
      | inl a => exact l.evalRoute M r (w.split ρ).1 a
      | inr b => exact h.evalRoute M r (w.split ρ).2 b
    | _, _, _, _, .split d, r, ρ, x => d.evalRoute M r ⟨x.1, x.2, ρ⟩

  theorem Command.evalRoute (M : LawfulElgotModel L) : {D Γ E : Ctx L.Base} →
      (d : Command L D Γ) → (r : Route L D E) → (ρ : Env M.ValBase Γ) →
      M.Rel ((d.route r).eval M.toElgotModel ρ)
        (M.bind (d.eval M.toElgotModel ρ) (fun z => M.ret (r.send M.toModel z)))
    | _, _, _, .loop p w k, r, ρ => by
      refine M.trans (M.iterCongr ?_ _) (M.symm (M.iterNatural (k.eval M.toElgotModel (w.split ρ).2) _ _))
      intro a
      refine M.trans (k.evalRoute M (r.lift _) (w.split ρ).2 a) (M.bindCongr (M.refl _) ?_)
      intro z
      cases z with
      | inl _ => exact M.refl _
      | inr x =>
        rw [sendThere]
        exact M.symm (M.retBind _ _)
    | _, _, _, .cut p w k, r, ρ =>
      let e := w.split ρ
      k.evalRoute M r e.2 (p.eval M.toModel e.1)
    | _, _, _, .join d w k, r, ρ =>
      let e := w.split ρ
      resumeRoute M r (d.evalRoute M (r.lift _) e.1) (k.evalRoute M r e.2)
    | _, _, _, .perform op p w k, r, ρ =>
      let e := w.split ρ
      M.trans (M.effOpCongr op (p.eval M.toModel e.1) (k.evalRoute M r e.2))
        (M.symm (M.effOpBind op _ _ _))
end

/-! ## Binding and sharing local exits -/

variable {Ξ : Ctx L.Base}

/-- Remove a cut's empty consumer support from the following cover. -/
def splice {Base : Type s} {X Y Z W : Ctx Base} (w : Cover X [] Y) (z : Cover Y Z W) :
    Cover X Z W :=
  Eq.rec (motive := fun Γ _ => Cover Γ Z W) z (Cover.emptyRightInv w).symm

private theorem splicePartition (M : LawfulElgotModel L) (w : Cover Γ [] Θ) (z : Cover Θ Δ Ω) (ρ : Env M.ValBase Ω) :
    ((w.split (z.split ρ).1).1, (z.split ρ).2) = (splice w z).split ρ := by
  have h := Cover.splitEmptyRight w (z.split ρ).1
  unfold splice
  generalize Cover.emptyRightInv w = e at *
  cases e
  exact congrArg (fun v => (v, (z.split ρ).2)) h

/-- Resuming at the bound exit feeds the producer directly to the handler. -/
theorem Command.joinBeta (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ [] Θ) (z : Cover Θ Δ Ω)
    (k : Consumer L A D Δ) (ρ : Env M.ValBase Ω) :
    M.Rel ((Command.join (.cut p w (.covar .here)) z k).eval M.toElgotModel ρ)
      ((Command.cut p (splice w z) k).eval M.toElgotModel ρ) := by
  let applyK := fun r : Env M.ValBase Γ × Env M.ValBase Δ => k.eval M.toElgotModel r.2 (p.eval M.toModel r.1)
  have h := congrArg applyK (splicePartition M w z ρ)
  exact M.trans (M.retBind _ _) (M.ofEq h)

/-- An outer exit skips the handler and all its private inputs. -/
theorem Command.joinBypass (M : LawfulElgotModel L) (p : Producer L B Γ) (i : Elem B D)
    (w : Cover Γ [] Θ) (z : Cover Θ Δ Ω) (k : Consumer L A D Δ)
    (ρ : Env M.ValBase Ω) :
    M.Rel ((Command.join (.cut p w (.covar (.there i))) z k).eval M.toElgotModel ρ)
      ((Command.cut p w (.covar i)).eval M.toElgotModel (z.thinLeft.select ρ)) := by
  rw [z.selectLeft]
  exact M.retBind _ _

/-- Bind the head exit of a consumer, retaining the inputs of both handlers. -/
def Consumer.follow (k : Consumer L A (B :: D) Γ) (w : Cover Γ Δ Θ)
    (h : Consumer L B D Δ) : Consumer L A D Θ :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Γ)) k) (.left w) h)

theorem Consumer.evalFollow (M : ElgotModel L) (k : Consumer L A (B :: D) Γ) (w : Cover Γ Δ Θ)
    (h : Consumer L B D Δ) (ρ : Env M.ValBase Θ) (a : Val M.ValBase A) :
    (k.follow w h).eval M ρ a =
      resume M.toModel (k.eval M (w.split ρ).1 a) (h.eval M (w.split ρ).2) := by
  dsimp only [follow, Consumer.eval, Command.eval, Cover.split]
  rw [Cover.splitAllRight]
  rfl

/-- Distribute the same handler into both arms, sharing its inputs with
each arm's actual support. The arms can use different inputs. -/
theorem Command.joinCase (M : LawfulElgotModel L) {U W : Ctx L.Base}
    (p : Producer L (.sum A B) Γ) (w : Cover Γ Δ Θ)
    (l : Consumer L A (R :: D) U) (v : Cover U W Δ) (r : Consumer L B (R :: D) W)
    (z : Cover Θ Ξ Ω) (k : Consumer L R D Ξ) (ρ : Env M.ValBase Ω) :
    let a := w.assoc z
    let b := a.2.2.flip.distribute v
    M.Rel ((Command.join (.cut p w (.caseSum l v r)) z k).eval M.toElgotModel ρ)
      ((Command.cut p a.2.1 (.caseSum (l.follow b.2.2.1.flip k) b.2.2.2.2
        (r.follow b.2.2.2.1.flip k))).eval M.toElgotModel ρ) := by
  let a := w.assoc z
  let t := a.2.1.split ρ
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel ((l.caseSum v r).eval M.toElgotModel x.2.1 (p.eval M.toModel x.1)) (k.eval M.toElgotModel x.2.2)
  apply M.ofEq
  refine Eq.trans (congrArg execute (w.splitAssoc z ρ)) ?_
  have e := a.2.2.flip.splitDistribute v t.2
  rw [Cover.splitFlip] at e
  dsimp only [execute, Consumer.eval, Command.eval]
  cases p.eval M.toModel (a.2.1.split ρ).1 with
  | inl x =>
    dsimp only [Sum.elim]
    rw [Consumer.evalFollow, Cover.splitFlip]
    exact congrArg (fun pair : Env M.ValBase Ξ × Env M.ValBase U =>
      resume M.toModel (l.eval M.toElgotModel pair.2 x) (k.eval M.toElgotModel pair.1)) (congrArg Prod.fst e)
  | inr y =>
    dsimp only [Sum.elim]
    rw [Consumer.evalFollow, Cover.splitFlip]
    exact congrArg (fun pair : Env M.ValBase Ξ × Env M.ValBase W =>
      resume M.toModel (r.eval M.toElgotModel pair.2 y) (k.eval M.toElgotModel pair.1)) (congrArg Prod.snd e)

/-- Tag the two exits handled by successive joins. Later exits stay distinct. -/
def Route.pack : Route L (A :: B :: D) (.sum A B :: D)
  | _, .here => ⟨_, .inl .var, .here⟩
  | _, .there .here => ⟨_, .inr .var, .here⟩
  | _, .there (.there i) => ⟨_, .var, .there i⟩

/-- Dispatch both local exits. A direct jump to the second one must reach h
even when k never executes. -/
def Consumer.cascade (k : Consumer L A (B :: D) Γ) (w : Cover Γ Δ Θ)
    (h : Consumer L B D Δ) : Consumer L (.sum A B) D Θ :=
  .caseSum (k.follow w h) w.thinRight.cover h

private theorem sendPack (M : Model L) (z : ExitVal M.ValBase D) :
    Route.send M (Route.pack (A := A) (B := B)) (.inr (.inr z)) = Sum.inr z :=
  Route.sendWeaken M (.sum A B) z

private theorem cascadeRun (M : LawfulElgotModel L) (k : Consumer L A (B :: D) Γ)
    (w : Cover Γ Δ Θ) (h : Consumer L B D Δ) (ρ : Env M.ValBase Θ)
    (x : M.Comp (ExitVal M.ValBase (A :: B :: D)))
    {y : M.Comp (ExitVal M.ValBase (.sum A B :: D))}
    (e : M.Rel y (M.bind x (fun z => M.ret (Route.pack.send M.toModel z)))) :
    M.Rel (resume M.toModel (resume M.toModel x (k.eval M.toElgotModel (w.split ρ).1))
        (h.eval M.toElgotModel (w.split ρ).2))
      (resume M.toModel y ((k.cascade w h).eval M.toElgotModel ρ)) := by
  dsimp only [Consumer.cascade, Consumer.eval]
  rw [Thin.splitCover, Cover.selectRight]
  unfold resume
  refine M.trans (M.bindAssoc _ _ _) (M.symm (M.trans (M.bindCongr e (fun _ => M.refl _))
    (M.trans (M.bindAssoc _ _ _) ?_)))
  apply M.bindCongr (M.refl _)
  intro z
  refine M.trans (M.retBind _ _) ?_
  cases z with
  | inl a => exact M.ofEq (Consumer.evalFollow M.toElgotModel k w h ρ a)
  | inr z =>
    refine M.trans ?_ (M.symm (M.retBind _ _))
    cases z with
    | inl b => exact M.refl _
    | inr z =>
      rw [sendPack]
      exact M.refl _

/-- Reassociate two joins by moving the second inside the first handler.
The tagged bypass arm accounts for direct jumps from d to the second handler. -/
theorem Command.joinAssoc (M : LawfulElgotModel L) (d : Command L (A :: B :: D) Γ) (w : Cover Γ Δ Θ)
    (k : Consumer L A (B :: D) Δ) (z : Cover Θ Ξ Ω) (h : Consumer L B D Ξ) (ρ : Env M.ValBase Ω) :
    let a := Cover.overlapping.assoc w z
    M.Rel ((Command.join (.join d w k) z h).eval M.toElgotModel ρ)
      ((Command.join (d.route Route.pack) a.2.1 (k.cascade a.2.2 h)).eval M.toElgotModel ρ) := by
  let a := Cover.overlapping.assoc w z
  let b := a.2.1.split ρ
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel (resume M.toModel (d.eval M.toElgotModel x.1) (k.eval M.toElgotModel x.2.1)) (h.eval M.toElgotModel x.2.2)
  change M.Rel (execute ((w.split (z.split ρ).1).1, (w.split (z.split ρ).1).2,
      (z.split ρ).2)) _
  rw [Cover.splitAssoc w z ρ]
  exact cascadeRun M k a.2.2 h b.2 (d.eval M.toElgotModel b.1) (d.evalRoute M Route.pack b.1)

/-! ## Moving and sharing pure computations -/

section Rewrites

variable {L : Sig.{s,p,e}} {A B C E T : Ty L.Base} {Γ Δ Θ Ω Ξ D : Ctx L.Base}
  (M : LawfulElgotModel.{s,p,e,v,c} L)

/-- Expose the outer primitive and its consumer as a join handler. The
producer to its left can now be replaced by a branch with several callers. -/
theorem Command.tailPeel (f : L.Pure A B) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (k : Consumer L B D Δ) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut (.prim f p) w k).eval M.toElgotModel ρ)
      ((Command.join (.cut p (Cover.allRight Γ).flip (.covar .here)) w
        (.muTilde (.cut (.prim f .var) (.left (Cover.allRight Δ)) k))).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval, Consumer.eval, Cover.split]
  rw [Cover.splitFlip, Cover.splitAllRight]
  apply M.symm
  apply M.trans (M.retBind _ _)
  dsimp only [Sum.elim]
  rw [Cover.splitAllRight]
  exact M.refl _

/-- Exchange the offered value with the first retained input. Routing at
the boundary leaves the body of the consumer untouched. -/
def Consumer.turn (k : Consumer L A D (B :: Γ)) : Consumer L B D (A :: Γ) :=
  .muTilde (.cut .var (.right (.left (Cover.allRight Γ))) k)

private theorem Consumer.evalTurn (N : ElgotModel L) (k : Consumer L A D (B :: Γ))
    (ρ : Env N.ValBase Γ) (a : Val N.ValBase A) (b : Val N.ValBase B) :
    k.turn.eval N ⟨a, ρ⟩ b = k.eval N ⟨b, ρ⟩ a := by
  dsimp only [turn, Consumer.eval, Command.eval, Cover.split]
  rw [Cover.splitAllRight]
  rfl

/-- Compute the first retained input inside the selected alternative. -/
def Consumer.sinkPure (k : Consumer L A D (T :: Ξ)) (p : Producer L T Γ)
    (w : Cover Γ Ξ Θ) : Consumer L A D Θ :=
  .muTilde (.cut p (.right w) k.turn)

/-- A cut before a branch shares one pure computation between the arms.
Sinking duplicates syntax, so the optimizer chooses the direction. -/
theorem Command.cutCase (p : Producer L T Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum A B) Δ) (z : Cover Δ Ξ Θ)
    (l : Consumer L A D (T :: Ξ)) (r : Consumer L B D (T :: Ξ)) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l (.diag _) r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum (l.sinkPure p a.2.2) (.diag _) (r.sinkPure p a.2.2))).eval
        M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    (l.caseSum (.diag _) r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  change run ((w.split ρ).1, (z.split (w.split ρ).2).1,
    (z.split (w.split ρ).2).2) =
    ((l.sinkPure p a.2.2).caseSum (.diag _) (r.sinkPure p a.2.2)).eval M.toElgotModel b.2 (q.eval M.toModel b.1)
  rw [Cover.splitSwapOuter w z ρ]
  dsimp only [run, Consumer.eval]
  rw [Cover.splitDiag, Cover.splitDiag]
  cases q.eval M.toModel b.1 <;> exact (Consumer.evalTurn _ _ _ _ _).symm

/-- Exchange two independent discriminants. Each of the four consumers
still receives its branch payloads in the original order. -/
theorem Command.caseComm (p : Producer L (.sum A B) Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum C E) Δ) (z : Cover Δ Ξ Θ)
    (ll : Consumer L C D (A :: Ξ)) (lr : Consumer L E D (A :: Ξ))
    (rl : Consumer L C D (B :: Ξ)) (rr : Consumer L E D (B :: Ξ)) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    M.Rel ((Command.cut p w (.caseSum
      (.muTilde (.cut q (.right z) (.caseSum ll (.diag _) lr)))
      (.diag _) (.muTilde (.cut q (.right z) (.caseSum rl (.diag _) rr))))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum
        (.muTilde (.cut p (.right a.2.2) (.caseSum ll.turn (.diag _) rl.turn)))
        (.diag _) (.muTilde (.cut p (.right a.2.2) (.caseSum lr.turn (.diag _) rr.turn))))).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let c := a.2.2.split b.2
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    Sum.elim
      (fun u => (ll.caseSum (.diag _) lr).eval M.toElgotModel ⟨u, x.2.2⟩ (q.eval M.toModel x.2.1))
      (fun u => (rl.caseSum (.diag _) rr).eval M.toElgotModel ⟨u, x.2.2⟩ (q.eval M.toModel x.2.1))
      (p.eval M.toModel x.1)
  apply M.ofEq
  refine Eq.trans ?_ (Eq.trans (congrArg run (Cover.splitSwapOuter w z ρ)) ?_)
  · dsimp only [run, Command.eval, Consumer.eval]
    rw [Cover.splitDiag]
    cases p.eval M.toModel (w.split ρ).1 <;> rfl
  · dsimp only [run, Command.eval, Consumer.eval, Cover.split]
    rw [Cover.splitDiag]
    cases q.eval M.toModel b.1 <;> cases p.eval M.toModel c.1 <;>
      dsimp only [Sum.elim] <;> rw [Cover.splitDiag, Cover.splitDiag] <;>
      exact (Consumer.evalTurn _ _ _ _ _).symm

/-- Starting with the covers in the distributed term, reconstruct one
shared handler and its cover from the whole branching computation. -/
theorem Command.factorJoin (p : Producer L (.sum A B) Γ) (w : Cover Γ Θ Ω)
    (l : Consumer L A (T :: D) Δ) (r : Consumer L B (T :: D) Δ)
    (z : Cover Δ Ξ Θ) (k : Consumer L T D Ξ) (ρ : Env M.ValBase Ω) :
    let u := Cover.overlapping.assocLeftOuter (fun _ => w) (fun _ => z)
    let t := Cover.overlapping.assocLeftInner (fun _ => w) (fun _ => z)
    M.Rel ((Command.cut p w (.caseSum (l.follow z k) (.diag _) (r.follow z k))).eval M.toElgotModel ρ)
      ((Command.join (.cut p u (.caseSum l (.diag _) r)) t k).eval M.toElgotModel ρ) := by
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel ((l.caseSum (.diag _) r).eval M.toElgotModel x.2.1 (p.eval M.toModel x.1))
      (k.eval M.toElgotModel x.2.2)
  apply M.ofEq
  refine Eq.trans ?_ (congrArg run (Cover.splitAssocLeft w z ρ))
  dsimp only [run, Command.eval, Consumer.eval]
  rw [Cover.splitDiag, Cover.splitDiag]
  cases p.eval M.toModel (w.split ρ).1 <;> exact Consumer.evalFollow _ _ _ _ _ _

/-! ## Independence of two effectful steps -/

/-- The particular operands commute when *every* continuation receiving
the two results in logical order relates the two schedules. -/
def LawfulModel.Commutes (M : LawfulModel.{s,p,e,v,c} L) (op₁ : L.Eff A B) (a₁ : Val M.ValBase A)
    (op₂ : L.Eff C E) (a₂ : Val M.ValBase C) : Prop :=
  ∀ {X : Type v} (k : Val M.ValBase B → Val M.ValBase E → M.Comp X),
    M.Rel (M.effOp op₁ a₁ fun b => M.effOp op₂ a₂ (k b))
      (M.effOp op₂ a₂ fun e => M.effOp op₁ a₁ fun b => k b e)

/-- Neither operand depends on the other reply. Both may read one input.
Reordering effects
also requires the model's commutation law at the two actual arguments. -/
theorem Command.performComm (op₁ : L.Eff A B) (p : Producer L A Γ) (w : Cover Γ Θ Ω)
    (op₂ : L.Eff C E) (q : Producer L C Δ) (z : Cover Δ Ξ Θ)
    (body : Command L D (E :: B :: Ξ)) (ρ : Env M.ValBase Ω)
    (comm : M.Commutes op₁ (p.eval M.toModel (w.split ρ).1)
      op₂ (q.eval M.toModel (z.split (w.split ρ).2).1)) :
    let a := w.swapOuter z
    M.Rel ((Command.perform op₁ p w (.muTilde
      (.perform op₂ q (.right z) (.muTilde body)))).eval M.toElgotModel ρ)
      ((Command.perform op₂ q a.2.1 (.muTilde
        (.perform op₁ p (.right a.2.2) (.muTilde (body.subst (Sub.swapTop E B Ξ)))))).eval
          M.toElgotModel ρ) := by
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    M.effOp op₂ (q.eval M.toModel x.2.1) fun e =>
      M.effOp op₁ (p.eval M.toModel x.1) fun b =>
        (body.subst (Sub.swapTop E B Ξ)).eval M.toElgotModel ⟨b, e, x.2.2⟩
  refine M.trans (comm (fun b e => body.eval M.toElgotModel ⟨e, b, (z.split (w.split ρ).2).2⟩)) ?_
  refine M.trans ?_ (M.ofEq (congrArg run (Cover.splitSwapOuter w z ρ)))
  refine M.effOpCongr _ _ fun e => M.effOpCongr _ _ fun b => ?_
  have h := body.evalSubst M (Sub.swapTop E B Ξ) ⟨b, e, (z.split (w.split ρ).2).2⟩
  rw [Sub.envSwapTop] at h
  exact h

end Rewrites

section Iteration
variable {L : Sig.{s,p,e}} {A B T : Ty L.Base} {Γ Δ Θ Ξ Ω Ψ D : Ctx L.Base}
  (M : LawfulElgotModel.{s,p,e,v,c} L)

/-- One step. A break bypasses the residual loop, which reads the same inputs. -/
theorem Command.loopUnfold (p : Producer L A Γ) (w : Cover Γ Δ Θ) (k : Consumer L A (A :: D) Δ)
    (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.loop p w k).eval M.toElgotModel ρ)
      ((Command.join (.cut p w k) w.thinRight.cover
        (.muTilde (.loop .var (.left (Cover.allRight Δ)) k))).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval, Consumer.eval, Cover.split]
  rw [Thin.splitCover, Cover.selectRight, Cover.splitAllRight]
  exact M.iterFix _ _

/-- The second copy is entered only at the back edge of the first. Both read the same inputs. -/
def Consumer.twice (k : Consumer L A (A :: D) Δ) : Consumer L A (A :: D) Δ :=
  (k.route ((Route.weaken A D).lift A)).follow (Cover.diag Δ) k

-- Alternate the two copies using a phase bit. Uniformity forgets the bit
-- and codiagonal groups each pair of steps into one outer iteration.
private theorem iterDouble {X Y : Type v} (f : X → M.Comp (X ⊕ Y)) (x : X) :
    M.Rel (M.iter f x) (M.iter (fun a => M.bind (f a) (Sum.elim f (fun y => M.ret (.inr y)))) x) := by
  let phase : Bool × X → M.Comp ((Bool × X) ⊕ ((Bool × X) ⊕ Y)) := fun t =>
    M.bind (f t.2) (Sum.elim
      (fun a => M.ret (match t.1 with
        | false => .inl (true, a)
        | true => .inr (.inl (false, a))))
      (fun y => M.ret (.inr (.inr y))))
  let flat := fun t => M.bind (phase t) (fun z => M.ret (Sum.elim Sum.inl id z))
  have erase : ∀ t, M.Rel (f t.2) (M.bind (flat t) (fun z => M.ret (Sum.map Prod.snd id z))) := by
    rintro ⟨b,a⟩
    refine M.trans (M.symm (M.bindRet _)) (M.symm ?_)
    refine M.trans (M.bindAssoc _ _ _) (M.trans (M.bindAssoc _ _ _) ?_)
    apply M.bindCongr (M.refl _)
    intro z
    cases z <;> cases b <;> exact M.trans (M.retBind _ _) (M.retBind _ _)
  refine M.trans (M.iterUniform f flat Prod.snd erase (false,x))
    (M.trans (M.symm (M.iterCodiag phase (false,x))) ?_)
  apply M.iterUniform (M.iter phase) _ (fun a => (false, a)) _ x
  intro a
  refine M.trans (M.iterFix _ _) (M.trans (M.bindAssoc _ _ _) ?_)
  refine M.trans ?_ (M.symm (M.bindAssoc _ _ _))
  apply M.bindCongr (M.refl _)
  intro z
  cases z with
  | inr => exact M.trans (M.retBind _ _) (M.symm (M.retBind _ _))
  | inl b =>
    refine M.trans (M.retBind _ _) ?_
    refine M.trans (M.iterFix phase (true,b)) (M.trans (M.bindAssoc _ _ _) ?_)
    apply M.bindCongr (M.refl _)
    intro u
    cases u <;> exact M.retBind _ _

theorem Command.loopUnroll2 (p : Producer L A Γ) (w : Cover Γ Δ Θ) (k : Consumer L A (A :: D) Δ)
    (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.loop p w k).eval M.toElgotModel ρ)
      ((Command.loop p w k.twice).eval M.toElgotModel ρ) := by
  refine M.trans (iterDouble M (k.eval M.toElgotModel (w.split ρ).2) (p.eval M.toModel (w.split ρ).1))
    (M.iterCongr ?_ _)
  intro x
  apply M.symm
  unfold Consumer.twice
  rw [Consumer.evalFollow, Cover.splitDiag]
  unfold resume
  refine M.trans (M.bindCongr (k.evalRoute M _ _ _) (fun _ => M.refl _))
    (M.trans (M.bindAssoc _ _ _) (M.bindCongr (M.refl _) ?_))
  intro z
  refine M.trans (M.retBind _ _) ?_
  cases z with
  | inl => exact M.refl _
  | inr z =>
    rw [sendThere, Route.sendWeaken]
    exact M.refl _

/-- A pure state map commutes with each step, including its break exit. -/
theorem Command.loopUniform (p : Producer L B Γ) (q : Producer L A Γ) (w : Cover Γ Δ Θ)
    (k : Consumer L A (A :: D) Δ) (l : Consumer L B (B :: D) Δ)
    (h : Val M.ValBase B → Val M.ValBase A) (ρ : Env M.ValBase Θ)
    (init : q.eval M.toModel (w.split ρ).1 = h (p.eval M.toModel (w.split ρ).1))
    (step : ∀ x, M.Rel (k.eval M.toElgotModel (w.split ρ).2 (h x))
      (M.bind (l.eval M.toElgotModel (w.split ρ).2 x) (fun z => M.ret (Sum.map h id z)))) :
    M.Rel ((Command.loop q w k).eval M.toElgotModel ρ)
      ((Command.loop p w l).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval]
  rw [init]
  exact M.iterUniform _ _ h step _

/-- Hoisting and sinking of a pure computation on loop inputs is substitution:
the left side recomputes `q` wherever the body reads it, the right side computes it once. -/
theorem Command.loopHoist (q : Producer L T Ξ) (z : Cover Ξ Θ Ω)
    (p : Producer L A Γ) (w : Cover Γ Δ (T :: Θ)) (k : Consumer L A (A :: D) Δ)
    (ρ : Env M.ValBase Ω) :
    M.Rel (((Command.loop p w k).subst ⟨q, z, Sub.identity Θ⟩).eval M.toElgotModel ρ)
      ((Command.cut q z (.muTilde (.loop p w k))).eval M.toElgotModel ρ) :=
  Command.anfPeel M q z (.loop p w k) ρ

/-- Swap the loop's back edge with the exit to be handled. -/
def Route.swapHead (A B : Ty L.Base) (D : Ctx L.Base) : Route L (A :: B :: D) (B :: A :: D)
  | _, .here => ⟨_, .var, .there .here⟩
  | _, .there .here => ⟨_, .var, .here⟩
  | _, .there (.there i) => ⟨_, .var, .there (.there i)⟩

/-- The handler sees the first break exit. It cannot jump back to the loop.
Its inputs join those of the body. -/
def Consumer.onBreak (k : Consumer L A (A :: B :: D) Δ) (v : Cover Δ Ξ Ω) (h : Consumer L B D Ξ) :
    Consumer L A (A :: D) Ω :=
  (k.route (Route.swapHead A B D)).follow v (h.route (Route.weaken A D))

theorem Command.loopJoin (p : Producer L A Γ) (w : Cover Γ Δ Θ) (k : Consumer L A (A :: B :: D) Δ)
    (z : Cover Θ Ξ Ψ) (h : Consumer L B D Ξ) (ρ : Env M.ValBase Ψ) :
    M.Rel ((Command.join (.loop p w k) z h).eval M.toElgotModel ρ)
      ((Command.loop p (w.assoc z).2.1 (k.onBreak (w.assoc z).2.2 h)).eval M.toElgotModel ρ) := by
  let lhs := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel (M.iter (k.eval M.toElgotModel x.2.1) (p.eval M.toModel x.1))
      (h.eval M.toElgotModel x.2.2)
  have e := w.splitAssoc z ρ
  change M.Rel (lhs ((w.split (z.split ρ).1).1, (w.split (z.split ρ).1).2, (z.split ρ).2)) _
  dsimp only at e
  rw [e]
  dsimp only [lhs, Command.eval, resume]
  refine M.trans (M.iterNatural _ _ _) (M.iterCongr ?_ _)
  intro x
  apply M.symm
  unfold Consumer.onBreak
  rw [Consumer.evalFollow]
  unfold resume
  refine M.trans (M.bindCongr (k.evalRoute M _ _ _) (fun _ => M.refl _))
    (M.trans (M.bindAssoc _ _ _) (M.bindCongr (M.refl _) ?_))
  intro u
  refine M.trans (M.retBind _ _) ?_
  cases u with
  | inl => exact M.refl _
  | inr u =>
    cases u with
    | inl b =>
      refine M.trans (h.evalRoute M (Route.weaken A D) _ b) (M.bindCongr (M.refl _) ?_)
      intro t
      rw [Route.sendWeaken]
      exact M.refl _
    | inr u =>
      have eq : (Route.swapHead A B D).send M.toModel (.inr (.inr u)) = Sum.inr (.inr u) :=
        (sendThere M.toModel (Route.weaken A D) B u).trans (congrArg Sum.inr (Route.sendWeaken _ _ _))
      rw [eq]
      exact M.symm (M.retBind _ _)

/-- An operation with empty response cannot resume, even through a join. -/
theorem Command.performAbortJoin (op : L.Eff A .zero) (p : Producer L A Γ)
    (w : Cover Γ Δ Θ) (k : Consumer L B D Δ) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.join (.perform op p (Cover.allRight Γ).flip .absurd) w k).eval M.toElgotModel ρ)
      ((Command.perform (D := D) op p (Cover.allRight Γ).flip .absurd).eval
        M.toElgotModel (w.thinLeft.select ρ)) := by
  rw [w.selectLeft]
  refine M.trans (M.effOpBind _ _ _ _) (M.effOpCongr _ _ ?_)
  intro x
  exact PEmpty.elim x

end Iteration
end Sonatina.Sequent
