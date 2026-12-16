import Sonatina.Binding
import Sonatina.Core.Hole
import Sonatina.Resources.IteratedSeparation

/-!
# Pure producers, linear inputs and additive return interfaces

The co-de Bruijn rules follow A. J. Rouvoet, *Correct by Construction Language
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
  | tensor : Ty Base → Ty Base → Ty Base
  | sum : Ty Base → Ty Base → Ty Base

/-- Operation symbols carry only syntax. A model supplies their interpretation. -/
structure Sig.{s₀,p₀,e₀} where
  Base : Type s₀
  Pure : Ty Base → Ty Base → Type p₀
  Eff : Ty Base → Ty Base → Type e₀

/-- The structural fragment has only unit, sums and tensors. -/
abbrev Structural : Sig.{0,0,0} := ⟨Empty, fun _ _ => Empty, fun _ _ => Empty⟩

abbrev Ctx (Base : Type s) := List (Ty Base)
abbrev Pred (X : Type u) := X → Type w

scoped instance {Base : Type s} : PRSA (Ctx Base) := Split.disjoint
local infixr:65 " ∗ " => PRSA.Star

/-- Values use only the data part of the signature. -/
inductive Producer (L : Sig.{s,p,e}) : Ty L.Base → Pred.{_, max s p} (Ctx L.Base) where
  | var {A} : Producer L A [A]
  | unit : Producer L .one []
  | inl {A B Γ} : Producer L A Γ → Producer L (.sum A B) Γ
  | inr {A B Γ} : Producer L B Γ → Producer L (.sum A B) Γ
  | pair {A B Γ Δ Θ} : Producer L A Γ → Split Γ Δ Θ → Producer L B Δ →
      Producer L (.tensor A B) Θ
  | prim {A B Γ} : L.Pure A B → Producer L A Γ → Producer L B Γ

mutual
  inductive Consumer (L : Sig.{s,p,e}) : Ty L.Base → Ctx L.Base → Pred.{_, max s p e} (Ctx L.Base) where
    | covar {A D} : Elem A D → Consumer L A D []
    | muTilde {A D Γ} : Command L D (A :: Γ) → Consumer L A D Γ
    | dup {A D Γ} : Command L D (A :: A :: Γ) → Consumer L A D Γ
    | drop {A D Γ} : Command L D Γ → Consumer L A D Γ
    | caseSum {A B D Γ} : Consumer L A D Γ → Consumer L B D Γ →
        Consumer L (.sum A B) D Γ
    | split {A B D Γ} : Command L D (A :: B :: Γ) → Consumer L (.tensor A B) D Γ

  inductive Command (L : Sig.{s,p,e}) : Ctx L.Base → Pred.{_, max s p e} (Ctx L.Base) where
    | cut {A D Γ Δ Θ} : Producer L A Γ → Split Γ Δ Θ → Consumer L A D Δ → Command L D Θ
    | join {A D Γ Δ Θ} : Command L (A :: D) Γ → Split Γ Δ Θ →
        Consumer L A D Δ → Command L D Θ
    | perform {A B D Γ Δ Θ} : L.Eff A B → Producer L A Γ → Split Γ Δ Θ →
        Consumer L B D Δ → Command L D Θ
end

variable {L : Sig.{s,p,e}} {A B R : Ty L.Base} {Γ Δ Θ Ω D : Ctx L.Base}

def pair (s : (Producer L A ∗ Producer L B) Γ) : Producer L (.tensor A B) Γ :=
  .pair s.px s.sep s.qx

def cut (s : (Producer L A ∗ Consumer L A D) Γ) : Command L D Γ :=
  .cut s.px s.sep s.qx

/-- One producer per free input, with disjoint supports. -/
abbrev Sub (L : Sig) := Stars (Producer L)

/-- Cross a value binder by routing the fresh occurrence to itself. -/
def Sub.lift (A : Ty L.Base) (s : Sub L Γ Δ) : Sub L (A :: Γ) (A :: Δ) :=
  ⟨.var, Split.left (Split.allRight Δ), s⟩

def Sub.identity : (Γ : Ctx L.Base) → Sub L Γ Γ
  | [] => ⟨⟨⟨rfl⟩⟩⟩
  | x :: Γ => lift x (identity Γ)

/-- Distribute a simultaneous substitution using exactly the split at this node. -/
def Sub.divide : {Γ Δ Θ : Ctx L.Base} → Split Γ Δ Θ →
    {Ω : Ctx L.Base} → Sub L Θ Ω → (Sub L Γ ∗ Sub L Δ) Ω
  | _, _, _, .nil, Ω, s => ⟨identity [], Split.allRight Ω, s⟩
  | _, _, _, .left w, _, s =>
    PRSA.Star.assocLeft (PRSA.Star.map (fun t => t) (fun r => divide w r) s)
  | _, _, _, .right w, _, s =>
    (PRSA.Star.assocLeft (PRSA.Star.map (fun t => t) (fun r => (divide w r).comm) s)).comm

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
  ⟨.var, Split.right (.left (Split.allRight Γ)), Sub.identity _⟩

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
    | _, _, _, _, .covar i, ⟨⟨⟨rfl⟩⟩⟩ => .covar i
    | _, _, _, _, .muTilde body, s => .muTilde (body.subst (s.lift _))
    | _, _, _, _, .dup d, s => .dup (d.subst ((s.lift _).lift _))
    | _, _, _, _, .drop d, s => .drop (d.subst s)
    | _, _, _, _, .caseSum l r, s => .caseSum (l.subst s) (r.subst s)
    | _, _, _, _, .split body, s => .split (body.subst ((s.lift _).lift _))

  def Command.subst : {D Γ Δ : Ctx L.Base} →
      Command L D Γ → Sub L Γ Δ → Command L D Δ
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
    let r := w.partition ρ
    (p.evalVal V ops r.1, q.evalVal V ops r.2)

@[inline] abbrev Producer.eval (M : Model L) (p : Producer L A Γ) :=
  p.evalVal M.ValBase M.pureOp

def resume (M : Model L) (x : M.Comp (ExitVal M.ValBase (A :: D)))
    (k : Val M.ValBase A → M.Comp (ExitVal M.ValBase D)) : M.Comp (ExitVal M.ValBase D) :=
  M.bind x (Sum.elim k M.ret)

mutual
  def Consumer.eval (M : Model L) : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      Consumer L A D Γ → Env M.ValBase Γ → Val M.ValBase A → M.Comp (ExitVal M.ValBase D)
    | _, _, _, .covar i, _, x => M.ret (ExitVal.inject i x)
    | _, _, _, .muTilde d, ρ, x => d.eval M ⟨x, ρ⟩
    | _, _, _, .dup d, ρ, x => d.eval M ⟨x, x, ρ⟩
    | _, _, _, .drop d, ρ, _ => d.eval M ρ
    | _, _, _, .caseSum l r, ρ, x => Sum.elim (l.eval M ρ) (r.eval M ρ) x
    | _, _, _, .split d, ρ, x => d.eval M ⟨x.1, x.2, ρ⟩

  def Command.eval (M : Model L) : {D Γ : Ctx L.Base} →
      Command L D Γ → Env M.ValBase Γ → M.Comp (ExitVal M.ValBase D)
    | _, _, .cut p w k, ρ =>
      let r := w.partition ρ
      k.eval M r.2 (p.eval M r.1)
    | _, _, .join d w k, ρ =>
      let r := w.partition ρ
      resume M (d.eval M r.1) (k.eval M r.2)
    | _, _, .perform op p w k, ρ =>
      let r := w.partition ρ
      M.effOp op (p.eval M r.1) (k.eval M r.2)
end

/-! ## Pure fragments of a mixed signature -/

mutual
  def Consumer.isPure : {A : Ty L.Base} → {D Γ : Ctx L.Base} → Consumer L A D Γ → Prop
    | _, _, _, .covar _ => True
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .dup d | _, _, _, .split d => d.isPure
    | _, _, _, .caseSum l r => l.isPure ∧ r.isPure

  def Command.isPure : {D Γ : Ctx L.Base} → Command L D Γ → Prop
    | _, _, .cut _ _ k => k.isPure
    | _, _, .join d _ k => d.isPure ∧ k.isPure
    | _, _, .perform _ _ _ _ => False
end

mutual
  def Consumer.decidePure : {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      Decidable k.isPure
    | _, _, _, .covar _ => .isTrue True.intro
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .dup d | _, _, _, .split d => d.decidePure
    | _, _, _, .caseSum l r =>
      match l.decidePure with
      | .isFalse h => .isFalse fun e => h e.1
      | .isTrue hl =>
        match r.decidePure with
        | .isFalse h => .isFalse fun e => h e.2
        | .isTrue hr => .isTrue ⟨hl, hr⟩

  def Command.decidePure : {D Γ : Ctx L.Base} → (d : Command L D Γ) → Decidable d.isPure
    | _, _, .cut _ _ k => k.decidePure
    | _, _, .join d _ k =>
      match d.decidePure with
      | .isFalse h => .isFalse fun e => h e.1
      | .isTrue hd =>
        match k.decidePure with
        | .isFalse h => .isFalse fun e => h e.2
        | .isTrue hk => .isTrue ⟨hd, hk⟩
    | _, _, .perform _ _ _ _ => .isFalse id
end

mutual
  theorem Consumer.pureOf (no : NoEff L) : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      (k : Consumer L A D Γ) → k.isPure
    | _, _, _, .covar _ => True.intro
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .dup d | _, _, _, .split d => d.pureOf no
    | _, _, _, .caseSum l r => ⟨l.pureOf no, r.pureOf no⟩

  theorem Command.pureOf (no : NoEff L) : {D Γ : Ctx L.Base} → (d : Command L D Γ) → d.isPure
    | _, _, .cut _ _ k => k.pureOf no
    | _, _, .join d _ k => ⟨d.pureOf no, k.pureOf no⟩
    | _, _, .perform op _ _ _ => no op
end

mutual
  def Consumer.runPure (V : L.Base → Type v) (ops : PureOp L V) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      k.isPure → Env V Γ → Val V A → ExitVal V D
    | _, _, _, .covar i, _, _, x => ExitVal.inject i x
    | _, _, _, .muTilde d, h, ρ, x => d.runPure V ops h ⟨x, ρ⟩
    | _, _, _, .dup d, h, ρ, x => d.runPure V ops h ⟨x, x, ρ⟩
    | _, _, _, .drop d, h, ρ, _ => d.runPure V ops h ρ
    | _, _, _, .caseSum l r, h, ρ, x =>
      Sum.elim (l.runPure V ops h.1 ρ) (r.runPure V ops h.2 ρ) x
    | _, _, _, .split d, h, ρ, x => d.runPure V ops h ⟨x.1, x.2, ρ⟩

  def Command.runPure (V : L.Base → Type v) (ops : PureOp L V) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → d.isPure → Env V Γ → ExitVal V D
    | _, _, .cut p w k, h, ρ =>
      let r := w.partition ρ
      k.runPure V ops h r.2 (p.evalVal V ops r.1)
    | _, _, .join d w k, h, ρ =>
      let r := w.partition ρ
      Sum.elim (k.runPure V ops h.2 r.2) id (d.runPure V ops h.1 r.1)
    | _, _, .perform _ _ _ _, h, _ => False.elim h
end

def Structural.run {R : Ty Empty} {Γ : Ctx Empty} (d : Command Structural [R] Γ)
    (ρ : Env valBase Γ) : Val valBase R :=
  ExitVal.get (d.runPure valBase pureOp (d.pureOf noEff) ρ)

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
      (h : k.isPure) → (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.eval M.toModel ρ x) (M.ret (k.runPure M.ValBase M.pureOp h ρ x))
    | _, _, _, .covar _, _, _, _ => M.refl _
    | _, _, _, .muTilde d, h, ρ, x => d.evalRunPure M h ⟨x, ρ⟩
    | _, _, _, .dup d, h, ρ, x => d.evalRunPure M h ⟨x, x, ρ⟩
    | _, _, _, .drop d, h, ρ, _ => d.evalRunPure M h ρ
    | _, _, _, .caseSum l r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalRunPure M h.1 ρ a
      | inr b => exact r.evalRunPure M h.2 ρ b
    | _, _, _, .split d, h, ρ, x => d.evalRunPure M h ⟨x.1, x.2, ρ⟩

  theorem Command.evalRunPure (M : LawfulModel L) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (h : d.isPure) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.eval M.toModel ρ) (M.ret (d.runPure M.ValBase M.pureOp h ρ))
    | _, _, .cut p w k, h, ρ => k.evalRunPure M h (w.partition ρ).2 (p.eval M.toModel (w.partition ρ).1)
    | _, _, .join d w k, h, ρ => by
      let r := w.partition ρ
      dsimp only [Command.eval, Command.runPure, resume]
      refine M.trans (M.bindCongr (d.evalRunPure M h.1 r.1) (fun _ => M.refl _))
        (M.trans (M.retBind _ _) ?_)
      cases d.runPure M.ValBase M.pureOp h.1 (w.partition ρ).1 with
      | inl x => exact k.evalRunPure M h.2 r.2 x
      | inr _ => exact M.refl _
    | _, _, .perform _ _ _ _, h, _ => False.elim h
end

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
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (M.fold (k.eval (Model.free L M.ValBase M.pureOp) ρ x)) (k.eval M.toModel ρ x)
    | _, _, _, .covar _, _, _ => M.refl _
    | _, _, _, .muTilde d, ρ, x => d.evalFold M ⟨x, ρ⟩
    | _, _, _, .dup d, ρ, x => d.evalFold M ⟨x, x, ρ⟩
    | _, _, _, .drop d, ρ, _ => d.evalFold M ρ
    | _, _, _, .caseSum l r, ρ, x => by
      cases x with
      | inl a => exact l.evalFold M ρ a
      | inr b => exact r.evalFold M ρ b
    | _, _, _, .split d, ρ, x => d.evalFold M ⟨x.1, x.2, ρ⟩

  theorem Command.evalFold (M : LawfulModel L) :
      {D Γ : Ctx L.Base} → (d : Command L D Γ) → (ρ : Env M.ValBase Γ) →
      M.Rel (M.fold (d.eval (Model.free L M.ValBase M.pureOp) ρ)) (d.eval M.toModel ρ)
    | _, _, .cut p w k, ρ => k.evalFold M (w.partition ρ).2 (p.eval M.toModel (w.partition ρ).1)
    | _, _, .perform op p w k, ρ =>
      M.effOpCongr op (p.eval M.toModel (w.partition ρ).1) (k.evalFold M (w.partition ρ).2)
    | _, _, .join d w k, ρ => by
      let r := w.partition ρ
      let free := Model.free L M.ValBase M.pureOp
      refine M.trans (foldBind M (d.eval free r.1) (Sum.elim (k.eval free r.2) free.ret)
        (Sum.elim (k.eval M.toModel r.2) M.ret) ?_) (M.bindCongr (d.evalFold M r.1) (fun _ => M.refl _))
      intro z
      cases z with
      | inl a => exact k.evalFold M r.2 a
      | inr _ => exact M.refl _
end

/-! ## Interpreting simultaneous substitutions -/

/-- Read the replacements for Γ using the environment on their joint support Δ. -/
def Sub.env (M : Model L) : {Γ Δ : Ctx L.Base} → Sub L Γ Δ → Env M.ValBase Δ → Env M.ValBase Γ
  | [], _, _, _ => ⟨⟩
  | _ :: _, _, s, ρ =>
    let r := Split.partition s.sep ρ
    ⟨Producer.eval M s.px r.1, Sub.env M s.qx r.2⟩

namespace Sub

private theorem envLift (M : Model L) (x : Ty L.Base) (s : Sub L Γ Δ) (a : Val M.ValBase x) (ρ : Env M.ValBase Δ) :
    env M (lift x s) ⟨a, ρ⟩ = (a, env M s ρ) :=
  congrArg (fun r : _ × _ => (a, env M s r.2)) (Split.partitionAllRight ρ)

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
      (Split.emptyRightInv w))) (Split.partitionEmptyRight w ρ).symm).trans
      (runTransport M (x := x) t _ _)

private def both (M : Model L) (r : (Sub L Γ ∗ Sub L Δ) Ω) (ρ : Env M.ValBase Ω) : Env M.ValBase Γ × Env M.ValBase Δ :=
  let z := Split.partition r.sep ρ
  (env M r.px z.1, env M r.qx z.2)

private theorem bothComm (M : Model L) (r : (Sub L Γ ∗ Sub L Δ) Ω) (ρ : Env M.ValBase Ω) :
    both M r.comm ρ = (both M r ρ).swap :=
  congrArg (fun z : _ × _ => (env M r.qx z.1, env M r.px z.2)) (Split.partitionFlip r.sep ρ)

private theorem bothCons (M : Model L) {x : Ty L.Base} {Ξ : Ctx L.Base} (p : Producer L x Ξ) (w : Split Ξ Θ Ω)
    (r : (Sub L Γ ∗ Sub L Δ) Θ) (ρ : Env M.ValBase Ω) :
    let a := w.partition ρ
    let b := both M r a.2
    ((p.eval M a.1, b.1), b.2) =
      both M (Γ := x :: Γ) (PRSA.Star.assocLeft (P := Producer L x) ⟨p, w, r⟩) ρ :=
  congrArg (fun z : Env M.ValBase Ξ × Env M.ValBase r.left × Env M.ValBase r.right =>
    ((p.eval M z.1, env M r.px z.2.1), env M r.qx z.2.2))
    (Split.partitionAssocLeft w r.sep ρ)

/-- Dividing a substitution gives each child the same environment as partitioning
the values of the replacements at the original split. -/
private theorem envDivide (M : Model L) : {Γ Δ Θ : Ctx L.Base} → (w : Split Γ Δ Θ) →
    {Ω : Ctx L.Base} → (s : Sub L Θ Ω) → (ρ : Env M.ValBase Ω) →
    w.partition (env M s ρ) = both M (divide w s) ρ
  | _, _, _, .nil, _, s, ρ =>
    congrArg (fun z : _ × _ => (All.nil (P := Val M.ValBase), env M s z.2))
      (Split.partitionAllRight ρ).symm
  | _, _, _, .left (x := x) w, _, s, ρ =>
    let a := Split.partition s.sep ρ
    let v := Producer.eval M s.px a.1
    (congrArg (fun z : _ × _ => ((v, z.1), z.2)) (envDivide M w s.qx a.2)).trans
      (bothCons M (x := x) s.px s.sep (divide w s.qx) ρ)
  | Γ, _ :: Δ, _, .right (x := x) w, _, s, ρ =>
    let a := Split.partition s.sep ρ
    let v := Producer.eval M s.px a.1
    let r := divide w s.qx
    let ih := (congrArg Prod.swap (envDivide M w s.qx a.2)).trans
      (bothComm M r a.2).symm
    let step := (congrArg (fun z : _ × _ => ((v, z.1), z.2)) ih).trans
      (bothCons M (x := x) s.px s.sep r.comm ρ)
    (congrArg Prod.swap step).trans
      (bothComm M (Γ := x :: Δ) (Δ := Γ) (PRSA.Star.assocLeft (P := Producer L x)
        ⟨s.px, s.sep, r.comm⟩) ρ).symm

end Sub

/-- The two fresh inputs of a split remain in their binding order. -/
private theorem Sub.envPair (M : Model L) (s : Sub L Γ Δ) (x : Val M.ValBase A) (y : Val M.ValBase B) (ρ : Env M.ValBase Δ) :
    Sub.env M ((s.lift B).lift A) ⟨x, y, ρ⟩ = (x, y, Sub.env M s ρ) :=
  (Sub.envLift M A (s.lift B) x ⟨y, ρ⟩).trans
    (congrArg (fun τ => (x, τ)) (Sub.envLift M B s y ρ))

theorem Sub.envSwapTop (M : Model L) (A B : Ty L.Base) (Γ : Ctx L.Base)
    (a : Val M.ValBase A) (b : Val M.ValBase B) (ρ : Env M.ValBase Γ) :
    Sub.env M (Sub.swapTop A B Γ) ⟨b, a, ρ⟩ = (a, b, ρ) := by
  dsimp only [Sub.swapTop, Sub.env, Split.partition, Producer.eval, Producer.evalVal]
  rw [Split.partitionAllRight]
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
    let a := Split.partition r.sep ρ
    (congrArg (fun z : _ × _ => (p.eval M z.1, q.eval M z.2)) (Sub.envDivide M w s ρ)).trans
      (Prod.ext (p.substSound M r.px a.1) (q.substSound M r.qx a.2))

mutual
  theorem Consumer.evalSubst (M : LawfulModel L) : {A : Ty L.Base} → {D Γ Δ : Ctx L.Base} →
      (c : Consumer L A D Γ) → (s : Sub L Γ Δ) → (ρ : Env M.ValBase Δ) → (x : Val M.ValBase A) →
      M.Rel (c.eval M.toModel (s.env M.toModel ρ) x) ((c.subst s).eval M.toModel ρ x)
    | _, _, _, _, .covar _, ⟨⟨⟨rfl⟩⟩⟩, _, _ => M.refl _
    | A, _, _, _, .muTilde body, s, ρ, x => by
      change M.Rel (body.eval M.toModel ⟨x, s.env M.toModel ρ⟩) _
      rw [← Sub.envLift]
      exact body.evalSubst M (s.lift A) ⟨x, ρ⟩
    | A, _, _, _, .dup d, s, ρ, x => by
      change M.Rel (d.eval M.toModel ⟨x, x, s.env M.toModel ρ⟩) _
      erw [← Sub.envPair M.toModel (A := A) (B := A) s x x ρ]
      exact d.evalSubst M ((s.lift A).lift A) ⟨x, x, ρ⟩
    | _, _, _, _, .drop d, s, ρ, _ => d.evalSubst M s ρ
    | _, _, _, _, .caseSum l r, s, ρ, x =>
      match x with
      | .inl a => l.evalSubst M s ρ a
      | .inr b => r.evalSubst M s ρ b
    | .tensor A B, _, _, _, .split body, s, ρ, x => by
      change M.Rel (body.eval M.toModel ⟨x.1, x.2, s.env M.toModel ρ⟩) _
      erw [← Sub.envPair M.toModel (A := A) (B := B) s x.1 x.2 ρ]
      exact body.evalSubst M ((s.lift B).lift A) ⟨x.1, x.2, ρ⟩

  theorem Command.evalSubst (M : LawfulModel L) : {D Γ Δ : Ctx L.Base} →
      (d : Command L D Γ) → (s : Sub L Γ Δ) → (ρ : Env M.ValBase Δ) →
      M.Rel (d.eval M.toModel (s.env M.toModel ρ)) ((d.subst s).eval M.toModel ρ)
    | _, _, _, .cut p w c, s, ρ => by
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      dsimp only [Sub.both]
      rw [Producer.substSound]
      exact c.evalSubst M r.qx a.2 _
    | _, _, _, .join d w c, s, ρ => by
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      exact resumeCongr M (d.evalSubst M r.px a.1) (c.evalSubst M r.qx a.2)
    | _, _, _, .perform op p w c, s, ρ => by
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      dsimp only [Sub.both]
      rw [Producer.substSound]
      exact M.effOpCongr op _ (c.evalSubst M r.qx a.2)
end

/-- Reify the first substitution as a cut, keeping the producer shared. -/
theorem Command.anfPeel (M : LawfulModel L) (p : Producer L A Γ) (w : Split Γ Δ Θ)
    (body : Command L D (A :: Δ)) (ρ : Env M.ValBase Θ) :
    M.Rel ((body.subst ⟨p, w, Sub.identity Δ⟩).eval M.toModel ρ)
      ((Command.cut p w (.muTilde body)).eval M.toModel ρ) := by
  apply M.symm
  have h := body.evalSubst M ⟨p, w, Sub.identity Δ⟩ ρ
  change M.Rel (body.eval M.toModel
    ⟨p.eval M.toModel (w.partition ρ).1, Sub.env M.toModel (Sub.identity Δ) (w.partition ρ).2⟩) _ at h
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
    change (Eq.rec (motive := fun Λ _ => Producer L A Λ) t (Split.emptyRightInv w)).primCount =
      t.primCount + 0
    generalize Split.emptyRightInv w = h
    cases h
    rfl

private theorem Sub.countDivide : {Γ Δ Θ : Ctx L.Base} → (w : Split Γ Δ Θ) →
    {Ω : Ctx L.Base} → (s : Sub L Θ Ω) →
    (divide w s).px.primCount + (divide w s).qx.primCount = s.primCount
  | _, _, _, .nil, _, s => Nat.zero_add s.primCount
  | _, _, _, .left w, _, s =>
    let r := divide w s.qx
    (Nat.add_assoc s.px.primCount r.px.primCount r.qx.primCount).trans
      (congrArg (s.px.primCount + ·) (countDivide w s.qx))
  | _, _, _, .right w, _, s =>
    let r := divide w s.qx
    (Nat.add_left_comm r.px.primCount s.px.primCount r.qx.primCount).trans
      (congrArg (s.px.primCount + ·) (countDivide w s.qx))

/-- A producer uses each replacement once. Alternative command arms
can duplicate syntax, so this count law is specific to producers. -/
theorem Producer.primCountSubst : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
    (p : Producer L A Γ) → (s : Sub L Γ Δ) →
    (p.subst s).primCount = p.primCount + s.primCount
  | _, _, _, .var, s => s.countSingle.trans (Nat.zero_add _).symm
  | _, _, _, .unit, ⟨⟨⟨rfl⟩⟩⟩ => rfl
  | _, _, _, .inl p, s | _, _, _, .inr p, s => p.primCountSubst s
  | _, _, _, .prim _ p, s =>
    (congrArg (· + 1) (p.primCountSubst s)).trans (Nat.add_right_comm _ _ _)
  | _, _, _, .pair p w q, s => by
    let r := Sub.divide w s
    change (p.subst r.px).primCount + (q.subst r.qx).primCount =
      p.primCount + q.primCount + s.primCount
    rw [p.primCountSubst, q.primCountSubst, Nat.add_assoc, Nat.add_left_comm r.px.primCount,
      ← Nat.add_assoc, Sub.countDivide]

/-! ## Reducing a principal cut without copying primitive trees -/

private def letCut (p : Producer L A Γ) (w : Split Γ Δ Θ) (body : Command L D (A :: Δ)) :
    Command L D Θ :=
  match p.isVal with
  | true => body.subst ⟨p, w, Sub.identity Δ⟩
  | false => .cut p w (.muTilde body)

private def splitCut (p : Producer L A Γ) (v : Split Γ Δ Θ) (q : Producer L B Δ)
    {Ξ : Ctx L.Base} (w : Split Θ Ξ Ω) (body : Command L D (A :: B :: Ξ)) : Command L D Ω :=
  match p.isVal && q.isVal with
  | true =>
    let parts : ((Producer L A ∗ Producer L B) ∗ Sub L Ξ) Ω :=
      ⟨⟨p, v, q⟩, w, Sub.identity Ξ⟩
    body.subst parts.assoc
  | false => .cut (.pair p v q) w (.split body)

set_option backward.match.sparseCases false in
def Command.reduce (d : Command L D Γ) : Command L D Γ :=
  match d with
  | .join _ _ _ => d
  | .perform _ _ _ _ => d
  | .cut p w k =>
    match p with
    | .var =>
      match k with
      | .covar _ => d
      | .muTilde d => letCut .var w d
      | .dup _ => d
      | .drop _ => d
      | .caseSum _ _ => d
      | .split _ => d
    | .unit =>
      match k with
      | .covar _ => d
      | .muTilde d => letCut .unit w d
      | .dup _ => d
      | .drop d => Eq.rec (motive := fun Γ _ => Command L D Γ) d (Split.emptyLeftInv w)
    | .inl p =>
      match k with
      | .covar _ => d
      | .muTilde d => letCut (.inl p) w d
      | .dup _ => d
      | .drop _ => d
      | .caseSum l _ => .cut p w l
    | .inr q =>
      match k with
      | .covar _ => d
      | .muTilde d => letCut (.inr q) w d
      | .dup _ => d
      | .drop _ => d
      | .caseSum _ r => .cut q w r
    | .pair p v q =>
      match k with
      | .covar _ => d
      | .muTilde d => letCut (.pair p v q) w d
      | .dup _ => d
      | .drop _ => d
      | .split d => splitCut p v q w d
    | .prim _ _ => d

private theorem letSound (M : LawfulModel L) (p : Producer L A Γ) (w : Split Γ Δ Θ)
    (body : Command L D (A :: Δ)) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut p w (.muTilde body)).eval M.toModel ρ)
      ((letCut p w body).eval M.toModel ρ) := by
  unfold letCut
  cases p.isVal
  · exact M.refl _
  · exact M.symm (Command.anfPeel M p w body ρ)

private theorem unitSound (M : Model L) (d : Command L D Γ) (e : Γ = Δ)
    (ρ : Env M.ValBase Γ) (σ : Env M.ValBase Δ)
    (h : Eq.rec (motive := fun Λ _ => Env M.ValBase Λ) ρ e = σ) :
    d.eval M ρ = (Eq.rec (motive := fun Γ _ => Command L D Γ) d e).eval M σ := by
  cases e
  cases h
  rfl

private theorem tensorSound (M : LawfulModel L) {Ξ : Ctx L.Base} (p : Producer L A Γ)
    (w : Split Γ Δ Θ) (q : Producer L B Δ) (z : Split Θ Ξ Ω)
    (body : Command L D (A :: B :: Ξ)) (ρ : Env M.ValBase Ω) :
    M.Rel ((Command.cut (.pair p w q) z (.split body)).eval M.toModel ρ)
      ((splitCut p w q z body).eval M.toModel ρ) := by
  unfold splitCut
  cases p.isVal && q.isVal with
  | false => exact M.refl _
  | true =>
    let parts : ((Producer L A ∗ Producer L B) ∗ Sub L Ξ) Ω := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
    let a := z.partition ρ
    let b := w.partition a.1
    let applyBody := fun r : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
      body.eval M.toModel ⟨p.eval M.toModel r.1, q.eval M.toModel r.2.1,
        Sub.env M.toModel (Sub.identity Ξ) r.2.2⟩
    refine M.trans (M.ofEq ?_) (body.evalSubst M parts.assoc ρ)
    calc
      _ = applyBody (b.1, b.2, a.2) :=
        congrArg (fun τ => body.eval M.toModel ⟨p.eval M.toModel b.1, q.eval M.toModel b.2, τ⟩)
          (Sub.envIdentity M.toModel a.2).symm
      _ = _ := congrArg applyBody (Split.partitionAssoc w z ρ)

theorem Command.reduceSound (M : LawfulModel L) (d : Command L D Γ) (ρ : Env M.ValBase Γ) :
    M.Rel (d.eval M.toModel ρ) (d.reduce.eval M.toModel ρ) := by
  cases d with
  | join | perform => exact M.refl _
  | cut p w k =>
    cases p with
    | prim => exact M.refl _
    | unit =>
      cases k with
      | drop d => exact M.ofEq (unitSound M.toModel d _ _ ρ (Split.partitionEmptyLeft w ρ))
      | muTilde d => exact letSound M .unit w d ρ
      | covar | dup => exact M.refl _
    | pair p v q =>
      cases k with
      | split d => exact tensorSound M p v q w d ρ
      | muTilde d => exact letSound M (.pair p v q) w d ρ
      | covar | dup | drop => exact M.refl _
    | var | inl | inr =>
      cases k with
      | muTilde d => exact letSound M _ w d ρ
      | _ => exact M.refl _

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

/-- Restrict the general rewrite to pure endpoints. The free model records
the actual exit, so the postcondition can distinguish repeated payload types. -/
def Command.reduceVerified (d : Command L D Γ) (h : d.isPure) (hr : d.reduce.isPure)
    {S : Container.DepPoly.{_, _, a, b} (interaction V D Γ)}
    (good : Container.Evidence S (d.runPure V ops h)) :
    Container.Evidence S (d.reduce.runPure V ops hr) :=
  let M := LawfulModel.free L V ops
  Container.Evidence.reindex (fun ρ => Container.Free.Agreement.pureEq (C := Eff L V)
    (M.trans (M.symm (d.evalRunPure M h ρ))
      (M.trans (d.reduceSound M ρ) (d.reduce.evalRunPure M hr ρ)))) good

/-- Reuse dependent evidence at the same admission when both fillings
return the very same exit and payload. Reconstruction supplies purity
of the original filling. Other possible fillings may have effects. -/
def Command.refill {X : Type x} {K : X → Command L D Γ} {d : Command L D Γ}
    (hd : d.isPure)
    (S : Container.DepPoly.{_, _, a, b} (interaction V D Γ))
    (f : Hole.Factor K d) (replacement : X) (hr : (K replacement).isPure)
    (same : ∀ ρ : Env V Γ, S.Pre ρ → (K f.original).runPure V ops (f.rebuild.symm ▸ hd) ρ =
      (K replacement).runPure V ops hr ρ)
    (good : Container.Evidence S (d.runPure V ops hd)) :
    Container.Evidence S ((K replacement).runPure V ops hr) := by
  obtain ⟨original, rfl⟩ := f
  exact fun ρ h => Eq.rec (motive := fun z _ => S.Post ρ h z) (good ρ h) (same ρ h)

def Consumer.lens (k : Consumer L A D Δ) (hk : k.isPure) (w : Split Γ Δ Θ) :
    Container.Hom (interaction V D Θ) (valueInteraction V A Γ) where
  shape ρ := (w.partition ρ).1
  position ρ := k.runPure V ops hk (w.partition ρ).2

theorem Consumer.runCut (k : Consumer L A D Δ) (hk : k.isPure) (w : Split Γ Δ Θ)
    (p : Producer L A Γ) :
    (k.lens V ops hk w).run (p.evalVal V ops) =
      (Command.cut p w k).runPure V ops hk := rfl

abbrev Consumer.Accepts (k : Consumer L A D Δ) (hk : k.isPure) (w : Split Γ Δ Θ)
    (P : Container.DepPoly.{_, _, i, j} (valueInteraction V A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction V D Θ)) :=
  (k.lens V ops hk w).Lift S P

/-- Each extension supplies the same split to the verification and the cut.
The admission can depend on the ambient inputs but not on a future reply. -/
def Producer.verifyCut (p : Producer L A Γ) :
    PRSA.DWand (fun Θ (s : (Producer L A ∗ (fun Δ => Consumer L A D Δ)) Θ) =>
      (hk : s.qx.isPure) →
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

mutual
  def Consumer.route : {A : Ty L.Base} → {D Γ E : Ctx L.Base} →
      Consumer L A D Γ → Route L D E → Consumer L A E Γ
    | A, _, _, _, .covar i, r =>
      let a := r A i
      .muTilde (.cut a.2.1 (.left .nil) (.covar a.2.2))
    | _, _, _, _, .muTilde d, r => .muTilde (d.route r)
    | _, _, _, _, .dup d, r => .dup (d.route r)
    | _, _, _, _, .drop d, r => .drop (d.route r)
    | _, _, _, _, .caseSum l h, r => .caseSum (l.route r) (h.route r)
    | _, _, _, _, .split d, r => .split (d.route r)

  def Command.route : {D Γ E : Ctx L.Base} →
      Command L D Γ → Route L D E → Command L E Γ
    | _, _, _, .cut p w c, r => .cut p w (c.route r)
    | _, _, _, .join d w c, r => .join (d.route (r.lift _)) w (c.route r)
    | _, _, _, .perform op p w c, r => .perform op p w (c.route r)
end

private theorem resumeRoute (M : LawfulModel L) (r : Route L D E)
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
  theorem Consumer.evalRoute (M : LawfulModel L) : {A : Ty L.Base} → {D Γ E : Ctx L.Base} →
      (k : Consumer L A D Γ) → (r : Route L D E) → (ρ : Env M.ValBase Γ) →
      (x : Val M.ValBase A) → M.Rel ((k.route r).eval M.toModel ρ x)
        (M.bind (k.eval M.toModel ρ x) (fun z => M.ret (r.send M.toModel z)))
    | _, _, _, _, .covar i, r, ρ, x => by
      refine M.symm (M.trans (M.retBind (ExitVal.inject i x) _) ?_)
      rw [Route.sendInject]
      exact M.refl _
    | _, _, _, _, .muTilde d, r, ρ, x => d.evalRoute M r ⟨x, ρ⟩
    | _, _, _, _, .dup d, r, ρ, x => d.evalRoute M r ⟨x, x, ρ⟩
    | _, _, _, _, .drop d, r, ρ, _ => d.evalRoute M r ρ
    | _, _, _, _, .caseSum l h, r, ρ, x => by
      cases x with
      | inl a => exact l.evalRoute M r ρ a
      | inr b => exact h.evalRoute M r ρ b
    | _, _, _, _, .split d, r, ρ, x => d.evalRoute M r ⟨x.1, x.2, ρ⟩

  theorem Command.evalRoute (M : LawfulModel L) : {D Γ E : Ctx L.Base} →
      (d : Command L D Γ) → (r : Route L D E) → (ρ : Env M.ValBase Γ) →
      M.Rel ((d.route r).eval M.toModel ρ)
        (M.bind (d.eval M.toModel ρ) (fun z => M.ret (r.send M.toModel z)))
    | _, _, _, .cut p w k, r, ρ =>
      let e := w.partition ρ
      k.evalRoute M r e.2 (p.eval M.toModel e.1)
    | _, _, _, .join d w k, r, ρ =>
      let e := w.partition ρ
      resumeRoute M r (d.evalRoute M (r.lift _) e.1) (k.evalRoute M r e.2)
    | _, _, _, .perform op p w k, r, ρ =>
      let e := w.partition ρ
      M.trans (M.effOpCongr op (p.eval M.toModel e.1) (k.evalRoute M r e.2))
        (M.symm (M.effOpBind op _ _ _))
end

/-! ## Binding and sharing local exits -/

variable {Ξ : Ctx L.Base}

/-- Remove a cut's empty consumer support from the following split. -/
def splice {Base : Type s} {X Y Z W : Ctx Base} (w : Split X [] Y) (z : Split Y Z W) :
    Split X Z W :=
  Eq.rec (motive := fun Γ _ => Split Γ Z W) z (Split.emptyRightInv w).symm

private theorem splicePartition (M : LawfulModel L) (w : Split Γ [] Θ) (z : Split Θ Δ Ω) (ρ : Env M.ValBase Ω) :
    ((w.partition (z.partition ρ).1).1, (z.partition ρ).2) = (splice w z).partition ρ := by
  have h := Split.partitionEmptyRight w (z.partition ρ).1
  unfold splice
  generalize Split.emptyRightInv w = e at *
  cases e
  exact congrArg (fun v => (v, (z.partition ρ).2)) h

/-- Resuming at the bound exit feeds the producer directly to the handler. -/
theorem Command.joinBeta (M : LawfulModel L) (p : Producer L A Γ) (w : Split Γ [] Θ) (z : Split Θ Δ Ω)
    (k : Consumer L A D Δ) (ρ : Env M.ValBase Ω) :
    M.Rel ((Command.join (.cut p w (.covar .here)) z k).eval M.toModel ρ)
      ((Command.cut p (splice w z) k).eval M.toModel ρ) := by
  let applyK := fun r : Env M.ValBase Γ × Env M.ValBase Δ => k.eval M.toModel r.2 (p.eval M.toModel r.1)
  have h := congrArg applyK (splicePartition M w z ρ)
  exact M.trans (M.retBind _ _) (M.ofEq h)

/-- Drop each unused occurrence before forwarding control. -/
def dispose (L : Sig) {D : Ctx L.Base} : (Γ : Ctx L.Base) → Command L (.one :: D) Γ
  | [] => .cut .unit .nil (.covar .here)
  | _ :: Γ => .cut .var (.left (Split.allRight Γ)) (.drop (dispose L Γ))

private theorem disposeEval (M : Model L) {D : Ctx L.Base} (Γ : Ctx L.Base)
    (ρ : Env M.ValBase Γ) :
    (dispose L (D := D) Γ).eval M ρ = M.ret (.inl ⟨⟩) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact ih _

def disposeRight (z : Split Θ Δ Ω) (d : Command L D Θ) : Command L D Ω :=
  .join (dispose L Δ) z.flip (.drop d)

theorem disposeRightEval (M : LawfulModel L) (z : Split Θ Δ Ω) (d : Command L D Θ)
    (ρ : Env M.ValBase Ω) :
    M.Rel ((disposeRight z d).eval M.toModel ρ) (d.eval M.toModel (z.partition ρ).1) := by
  dsimp only [disposeRight, Command.eval, resume]
  rw [disposeEval, Split.partitionFlip]
  exact M.retBind _ _

theorem Command.joinBypass (M : LawfulModel L) (p : Producer L B Γ) (i : Elem B D)
    (w : Split Γ [] Θ) (z : Split Θ Δ Ω) (k : Consumer L A D Δ)
    (ρ : Env M.ValBase Ω) :
    M.Rel ((Command.join (.cut p w (.covar (.there i))) z k).eval M.toModel ρ)
      ((disposeRight z (.cut p w (.covar i))).eval M.toModel ρ) :=
  M.trans (M.retBind _ _) (M.symm (disposeRightEval M z (.cut p w (.covar i)) ρ))

/-- Bind the head exit of a consumer, retaining the inputs of both handlers. -/
def Consumer.follow (k : Consumer L A (B :: D) Γ) (w : Split Γ Δ Θ)
    (h : Consumer L B D Δ) : Consumer L A D Θ :=
  .muTilde (.join (.cut .var (.left (Split.allRight Γ)) k) (.left w) h)

theorem Consumer.evalFollow (M : Model L) (k : Consumer L A (B :: D) Γ) (w : Split Γ Δ Θ)
    (h : Consumer L B D Δ) (ρ : Env M.ValBase Θ) (a : Val M.ValBase A) :
    (k.follow w h).eval M ρ a =
      resume M (k.eval M (w.partition ρ).1 a) (h.eval M (w.partition ρ).2) := by
  dsimp only [follow, Consumer.eval, Command.eval, Split.partition]
  rw [Split.partitionAllRight]
  rfl

/-- Splitting a shared tail across both alternatives preserves every exit
and request. The split among the three input contexts is reassociated once. -/
theorem Command.joinCase (M : LawfulModel L) (p : Producer L (.sum A B) Γ) (w : Split Γ Δ Θ)
    (l : Consumer L A (R :: D) Δ) (r : Consumer L B (R :: D) Δ)
    (z : Split Θ Ξ Ω) (k : Consumer L R D Ξ) (ρ : Env M.ValBase Ω) :
    let a := Split.disjoint.assoc w z
    M.Rel ((Command.join (.cut p w (.caseSum l r)) z k).eval M.toModel ρ)
      ((Command.cut p a.2.1 (.caseSum (l.follow a.2.2 k) (r.follow a.2.2 k))).eval M.toModel ρ) := by
  let a := Split.disjoint.assoc w z
  let b := a.2.1.partition ρ
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel ((l.caseSum r).eval M.toModel x.2.1 (p.eval M.toModel x.1)) (k.eval M.toModel x.2.2)
  have e : execute ((w.partition (z.partition ρ).1).1, (w.partition (z.partition ρ).1).2,
      (z.partition ρ).2) = execute (b.1, (a.2.2.partition b.2).1, (a.2.2.partition b.2).2) :=
    congrArg execute (Split.partitionAssoc w z ρ)
  change M.Rel (execute ((w.partition (z.partition ρ).1).1, (w.partition (z.partition ρ).1).2,
      (z.partition ρ).2)) ((Consumer.caseSum (l.follow a.2.2 k)
    (r.follow a.2.2 k)).eval M.toModel b.2 (p.eval M.toModel b.1))
  rw [e]
  dsimp only [execute]
  cases p.eval M.toModel b.1 <;> dsimp only [Consumer.eval, Sum.elim] <;> rw [Consumer.evalFollow] <;> exact M.refl _

/-- Tag the two exits handled by successive joins. Later exits stay distinct. -/
def Route.pack : Route L (A :: B :: D) (.sum A B :: D)
  | _, .here => ⟨_, .inl .var, .here⟩
  | _, .there .here => ⟨_, .inr .var, .here⟩
  | _, .there (.there i) => ⟨_, .var, .there i⟩


private def bypass (w : Split Γ Δ Θ) (k : Consumer L B D Δ) : Consumer L B D Θ :=
  .muTilde (.join (dispose L Γ) (.right w)
    (.drop (.cut .var (.left (Split.allRight Δ)) k)))

private theorem bypassEval (M : LawfulModel L) (w : Split Γ Δ Θ) (k : Consumer L B D Δ)
    (ρ : Env M.ValBase Θ) (x : Val M.ValBase B) :
    M.Rel ((bypass w k).eval M.toModel ρ x) (k.eval M.toModel (w.partition ρ).2 x) := by
  dsimp only [bypass, Consumer.eval, Command.eval, Split.partition, resume]
  rw [disposeEval]
  refine M.trans (M.retBind _ _) ?_
  dsimp only [Sum.elim, Consumer.eval, Command.eval, Split.partition]
  rw [Split.partitionAllRight]
  exact M.refl _

/-- Dispatch both local exits. A direct jump to the second one must reach h
even when k never executes. -/
def Consumer.cascade (k : Consumer L A (B :: D) Γ) (w : Split Γ Δ Θ)
    (h : Consumer L B D Δ) : Consumer L (.sum A B) D Θ :=
  .caseSum (k.follow w h) (bypass w h)


private theorem sendPack (M : Model L) (z : ExitVal M.ValBase D) :
    Route.send M (Route.pack (A := A) (B := B)) (.inr (.inr z)) = Sum.inr z := by
  suffices h : ∀ (D : Ctx L.Base) (z : ExitVal M.ValBase D),
      Route.send M (E := .sum A B :: D) (D := D) (fun C i => ⟨C, .var, .there i⟩) z =
        Sum.inr z from h D z
  intro D z
  have identity : ∀ (E : Ctx L.Base) (z : ExitVal M.ValBase E),
      Route.send M (E := E) (D := E) (fun C i => ⟨C, .var, i⟩) z = z := by
    intro E z
    induction E with
    | nil => exact PEmpty.elim z
    | cons C E ih =>
      cases z with
      | inl _ => rfl
      | inr z =>
        exact (sendThere M (fun T i => ⟨T, .var, i⟩) C z).trans (congrArg Sum.inr (ih z))
  exact (sendThere M (fun T i => ⟨T, .var, i⟩) (.sum A B) z).trans
    (congrArg Sum.inr (identity D z))

private theorem cascadeRun (M : LawfulModel L) (k : Consumer L A (B :: D) Γ)
    (w : Split Γ Δ Θ) (h : Consumer L B D Δ) (ρ : Env M.ValBase Θ)
    (x : M.Comp (ExitVal M.ValBase (A :: B :: D)))
    {y : M.Comp (ExitVal M.ValBase (.sum A B :: D))}
    (e : M.Rel y (M.bind x (fun z => M.ret (Route.pack.send M.toModel z)))) :
    M.Rel (resume M.toModel (resume M.toModel x (k.eval M.toModel (w.partition ρ).1))
        (h.eval M.toModel (w.partition ρ).2))
      (resume M.toModel y ((k.cascade w h).eval M.toModel ρ)) := by
  unfold resume
  refine M.trans (M.bindAssoc _ _ _) (M.symm (M.trans (M.bindCongr e (fun _ => M.refl _))
    (M.trans (M.bindAssoc _ _ _) ?_)))
  apply M.bindCongr (M.refl _)
  intro z
  refine M.trans (M.retBind _ _) ?_
  cases z with
  | inl a => exact M.ofEq (Consumer.evalFollow M.toModel k w h ρ a)
  | inr z =>
    refine M.trans ?_ (M.symm (M.retBind _ _))
    cases z with
    | inl b => exact bypassEval M w h ρ b
    | inr z =>
      rw [sendPack]
      exact M.refl _

/-- Reassociate two joins by moving the second inside the first handler.
The tagged bypass arm accounts for direct jumps from d to the second handler. -/
theorem Command.joinAssoc (M : LawfulModel L) (d : Command L (A :: B :: D) Γ) (w : Split Γ Δ Θ)
    (k : Consumer L A (B :: D) Δ) (z : Split Θ Ξ Ω) (h : Consumer L B D Ξ) (ρ : Env M.ValBase Ω) :
    let a := Split.disjoint.assoc w z
    M.Rel ((Command.join (.join d w k) z h).eval M.toModel ρ)
      ((Command.join (d.route Route.pack) a.2.1 (k.cascade a.2.2 h)).eval M.toModel ρ) := by
  let a := Split.disjoint.assoc w z
  let b := a.2.1.partition ρ
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel (resume M.toModel (d.eval M.toModel x.1) (k.eval M.toModel x.2.1)) (h.eval M.toModel x.2.2)
  change M.Rel (execute ((w.partition (z.partition ρ).1).1, (w.partition (z.partition ρ).1).2,
      (z.partition ρ).2)) _
  rw [Split.partitionAssoc w z ρ]
  exact cascadeRun M k a.2.2 h b.2 (d.eval M.toModel b.1) (d.evalRoute M Route.pack b.1)


/-! ## Resource-indexed implementations of effects -/

section Resources
universe r₀ c₀ b₀
variable {R₀ : Type r₀} [PRSA R₀] (P : PRSA.Poly.{r₀,c₀,b₀} R₀)

private theorem resourceBind {X Y : Type v} {t : R₀}
    {m n : P.Free (fun _ => X) t}
    {k l : (u : R₀) → X → P.Free (fun _ => Y) u}
    (h : Container.Free.Agreement m.toFree n.toFree)
    (g : ∀ u a, Container.Free.Agreement (k u a).toFree (l u a).toFree) :
    Container.Free.Agreement (m.bind k).toFree (n.bind l).toFree :=
  (PRSA.Poly.Free.toFreeBind k m).symm.trans
    ((h.bind (fun z => g z.1 z.2)).trans (PRSA.Poly.Free.toFreeBind l n))

/-- A handler supplies the resource splits, including the index at which
each continuation resumes. Compare every initial index and every reply. -/
def LawfulModel.ofPRSA (L : Sig) (V : L.Base → Type v) (ops : PureOp L V)
    (issue : {A B : Ty L.Base} → L.Eff A B → Val V A →
      (t : R₀) → P.Free (fun _ => Val V B) t) : LawfulModel L where
  ValBase := V
  pureOp := ops
  Comp X := (t : R₀) → P.Free (fun _ => X) t
  ret x _ := .pure x
  bind m k t := (m t).bind fun u a => k a u
  effOp op a k t := (issue op a t).bind fun u b => k b u
  Rel m n := ∀ t, Container.Free.Agreement (m t).toFree (n t).toFree
  refl _ _ := .refl _
  symm h t := (h t).symm
  trans h g t := (h t).trans (g t)
  bindCongr h g t := resourceBind P (h t) fun u a => g a u
  retBind _ _ _ := .refl _
  bindRet m t := PRSA.Poly.Free.bindPure (m t)
  bindAssoc m k l t := PRSA.Poly.Free.bindAssoc (fun u x => k x u) (fun u y => l y u) (m t)
  effOpCongr := fun op a => fun h t =>
    resourceBind P (.refl (issue op a t).toFree) fun u b => h b u
  effOpBind op a k l t :=
    PRSA.Poly.Free.bindAssoc (fun u x => k x u) (fun u y => l y u) (issue op a t)
end Resources

/-! ## Moving and sharing pure computations -/

section Rewrites

variable {L : Sig.{s,p,e}} {A B C E T : Ty L.Base} {Γ Δ Θ Ω Ξ D : Ctx L.Base}
  (M : LawfulModel.{s,p,e,v,c} L)

/-- Discarding the output of a pure producer has the same behavior as
discarding its inputs, even if it contains primitive computations. -/
theorem Command.cutDrop (p : Producer L A Γ) (w : Split Γ Δ Θ) (d : Command L D Δ)
    (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut p w (.drop d)).eval M.toModel ρ)
      ((disposeRight w.flip d).eval M.toModel ρ) := by
  have h := disposeRightEval M w.flip d ρ
  rw [Split.partitionFlip] at h
  exact M.symm h

/-- Expose the outer primitive and its consumer as a join handler. The
producer to its left can now be replaced by a branch with several callers. -/
theorem Command.tailPeel (f : L.Pure A B) (p : Producer L A Γ) (w : Split Γ Δ Θ)
    (k : Consumer L B D Δ) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut (.prim f p) w k).eval M.toModel ρ)
      ((Command.join (.cut p (Split.allRight Γ).flip (.covar .here)) w
        (.muTilde (.cut (.prim f .var) (.left (Split.allRight Δ)) k))).eval M.toModel ρ) := by
  dsimp only [Command.eval, Consumer.eval, Split.partition]
  rw [Split.partitionFlip, Split.partitionAllRight]
  apply M.symm
  apply M.trans (M.retBind _ _)
  dsimp only [Sum.elim]
  rw [Split.partitionAllRight]
  exact M.refl _

/-- Exchange the offered value with the first retained input. Routing at
the boundary leaves the body of the consumer untouched. -/
def Consumer.turn (k : Consumer L A D (B :: Γ)) : Consumer L B D (A :: Γ) :=
  .muTilde (.cut .var (.right (.left (Split.allRight Γ))) k)

private theorem Consumer.evalTurn (N : Model L) (k : Consumer L A D (B :: Γ))
    (ρ : Env N.ValBase Γ) (a : Val N.ValBase A) (b : Val N.ValBase B) :
    k.turn.eval N ⟨a, ρ⟩ b = k.eval N ⟨b, ρ⟩ a := by
  dsimp only [turn, Consumer.eval, Command.eval, Split.partition]
  rw [Split.partitionAllRight]
  rfl

/-- Compute the first retained input inside the selected alternative. -/
def Consumer.sinkPure (k : Consumer L A D (T :: Ξ)) (p : Producer L T Γ)
    (w : Split Γ Ξ Θ) : Consumer L A D Θ :=
  .muTilde (.cut p (.right w) k.turn)

/-- A cut before a branch shares one pure computation between the arms.
Sinking duplicates syntax, so the optimizer chooses the direction. -/
theorem Command.cutCase (p : Producer L T Γ) (w : Split Γ Θ Ω)
    (q : Producer L (.sum A B) Δ) (z : Split Δ Ξ Θ)
    (l : Consumer L A D (T :: Ξ)) (r : Consumer L B D (T :: Ξ)) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l r)))).eval M.toModel ρ)
      ((Command.cut q a.2.1 (.caseSum (l.sinkPure p a.2.2) (r.sinkPure p a.2.2))).eval
        M.toModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.partition ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    (l.caseSum r).eval M.toModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  change run ((w.partition ρ).1, (z.partition (w.partition ρ).2).1,
    (z.partition (w.partition ρ).2).2) =
    ((l.sinkPure p a.2.2).caseSum (r.sinkPure p a.2.2)).eval M.toModel b.2 (q.eval M.toModel b.1)
  rw [Split.partitionSwapOuter w z ρ]
  dsimp only [run]
  cases q.eval M.toModel b.1 <;> exact (Consumer.evalTurn _ _ _ _ _).symm

/-- Exchange two independent discriminants. Each of the four consumers
still receives its branch payloads in the original order. -/
theorem Command.caseComm (p : Producer L (.sum A B) Γ) (w : Split Γ Θ Ω)
    (q : Producer L (.sum C E) Δ) (z : Split Δ Ξ Θ)
    (ll : Consumer L C D (A :: Ξ)) (lr : Consumer L E D (A :: Ξ))
    (rl : Consumer L C D (B :: Ξ)) (rr : Consumer L E D (B :: Ξ)) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    M.Rel ((Command.cut p w (.caseSum
      (.muTilde (.cut q (.right z) (.caseSum ll lr)))
      (.muTilde (.cut q (.right z) (.caseSum rl rr))))).eval M.toModel ρ)
      ((Command.cut q a.2.1 (.caseSum
        (.muTilde (.cut p (.right a.2.2) (.caseSum ll.turn rl.turn)))
        (.muTilde (.cut p (.right a.2.2) (.caseSum lr.turn rr.turn))))).eval M.toModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.partition ρ
  let c := a.2.2.partition b.2
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    Sum.elim
      (fun u => (ll.caseSum lr).eval M.toModel ⟨u, x.2.2⟩ (q.eval M.toModel x.2.1))
      (fun u => (rl.caseSum rr).eval M.toModel ⟨u, x.2.2⟩ (q.eval M.toModel x.2.1))
      (p.eval M.toModel x.1)
  apply M.ofEq
  refine Eq.trans ?_ (Eq.trans (congrArg run (Split.partitionSwapOuter w z ρ)) ?_)
  · dsimp only [run, Command.eval, Consumer.eval]
    cases p.eval M.toModel (w.partition ρ).1 <;> rfl
  · dsimp only [run, Command.eval, Consumer.eval, Split.partition]
    cases q.eval M.toModel b.1 <;> cases p.eval M.toModel c.1 <;>
      exact (Consumer.evalTurn _ _ _ _ _).symm

/-- Starting with the splits in the distributed term, reconstruct one
shared handler and its split from the whole branching computation. -/
theorem Command.factorJoin (p : Producer L (.sum A B) Γ) (w : Split Γ Θ Ω)
    (l : Consumer L A (T :: D) Δ) (r : Consumer L B (T :: D) Δ)
    (z : Split Δ Ξ Θ) (k : Consumer L T D Ξ) (ρ : Env M.ValBase Ω) :
    let u := Split.disjoint.assocLeftOuter (fun _ => w) (fun _ => z)
    let t := Split.disjoint.assocLeftInner (fun _ => w) (fun _ => z)
    M.Rel ((Command.cut p w (.caseSum (l.follow z k) (r.follow z k))).eval M.toModel ρ)
      ((Command.join (.cut p u (.caseSum l r)) t k).eval M.toModel ρ) := by
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel ((l.caseSum r).eval M.toModel x.2.1 (p.eval M.toModel x.1))
      (k.eval M.toModel x.2.2)
  apply M.ofEq
  refine Eq.trans ?_ (congrArg run (Split.partitionAssocLeft w z ρ))
  dsimp only [run, Command.eval]
  cases p.eval M.toModel (w.partition ρ).1 <;> exact Consumer.evalFollow _ _ _ _ _ _

/-! ## Independence of two effectful steps -/

/-- The particular operands commute when *every* continuation receiving
the two results in logical order relates the two schedules. -/
def LawfulModel.Commutes (op₁ : L.Eff A B) (a₁ : Val M.ValBase A)
    (op₂ : L.Eff C E) (a₂ : Val M.ValBase C) : Prop :=
  ∀ {X : Type v} (k : Val M.ValBase B → Val M.ValBase E → M.Comp X),
    M.Rel (M.effOp op₁ a₁ fun b => M.effOp op₂ a₂ (k b))
      (M.effOp op₂ a₂ fun e => M.effOp op₁ a₁ fun b => k b e)

/-- The occurrence splits establish data independence. Reordering effects
also requires the model's commutation law at the two actual arguments. -/
theorem Command.performComm (op₁ : L.Eff A B) (p : Producer L A Γ) (w : Split Γ Θ Ω)
    (op₂ : L.Eff C E) (q : Producer L C Δ) (z : Split Δ Ξ Θ)
    (body : Command L D (E :: B :: Ξ)) (ρ : Env M.ValBase Ω)
    (comm : M.Commutes op₁ (p.eval M.toModel (w.partition ρ).1)
      op₂ (q.eval M.toModel (z.partition (w.partition ρ).2).1)) :
    let a := w.swapOuter z
    M.Rel ((Command.perform op₁ p w (.muTilde
      (.perform op₂ q (.right z) (.muTilde body)))).eval M.toModel ρ)
      ((Command.perform op₂ q a.2.1 (.muTilde
        (.perform op₁ p (.right a.2.2) (.muTilde (body.subst (Sub.swapTop E B Ξ)))))).eval
          M.toModel ρ) := by
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    M.effOp op₂ (q.eval M.toModel x.2.1) fun e =>
      M.effOp op₁ (p.eval M.toModel x.1) fun b =>
        (body.subst (Sub.swapTop E B Ξ)).eval M.toModel ⟨b, e, x.2.2⟩
  refine M.trans (comm (fun b e => body.eval M.toModel ⟨e, b, (z.partition (w.partition ρ).2).2⟩)) ?_
  refine M.trans ?_ (M.ofEq (congrArg run (Split.partitionSwapOuter w z ρ)))
  refine M.effOpCongr _ _ fun e => M.effOpCongr _ _ fun b => ?_
  have h := body.evalSubst M (Sub.swapTop E B Ξ) ⟨b, e, (z.partition (w.partition ρ).2).2⟩
  rw [Sub.envSwapTop] at h
  exact h

end Rewrites

end Sonatina.Sequent
