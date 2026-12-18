import Sonatina.Binding.Bag
import Sonatina.Core.Hole

/-!
# Pure producers and exact Cartesian supports for inputs and exits

Cartesian supports follow Conor McBride, *Everybody’s Got To Be Somewhere*
(MSFP 2018), §§5–9. The judgment predicates follow A. J. Rouvoet, *Correct by Construction Language
Implementations* (TU Delft, 2021), §§4.2 and 4.5. The three judgments adapt
Schuster et al., *Compiling Classical Sequent Calculus to Stock Hardware*
(OOPSLA 2025, extended report, §2.1). See docs/architecture/sequents.md.
-/

set_option autoImplicit false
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

/-- The two-sided sequent resource is the pointwise product of covers. -/
abbrev contexts (Base : Type s) : PRSA (Ctx Base × Ctx Base) :=
  @PRSA.prod _ _ Cover.overlapping Cover.overlapping
local infixr:65 " ∗ " => PRSA.Star

/-- Values use only the data part of the signature. -/
inductive Producer (L : Sig.{s,p,e}) : Ty L.Base → Pred.{_, max s p} (Ctx L.Base) where
  | var {A} : Producer L A [A]
  | unit : Producer L .one []
  | inl {A B Γ} : Producer L A Γ → Producer L (.sum A B) Γ
  | inr {A B Γ} : Producer L B Γ → Producer L (.sum A B) Γ
  | pair {A B Γ₁ Γ₂ Γ} : Producer L A Γ₁ → Cover Γ₁ Γ₂ Γ → Producer L B Γ₂ →
      Producer L (.tensor A B) Γ
  | prim {A B Γ} : L.Pure A B → Producer L A Γ → Producer L B Γ

mutual
  inductive Consumer (L : Sig.{s,p,e}) : Ty L.Base → Ctx L.Base → Pred.{_, max s p e} (Ctx L.Base) where
    | absurd : Consumer L .zero [] []
    | covar {A} : Consumer L A [] [A]
    | muTilde {A Γ Δ} : Command L (A :: Γ) Δ → Consumer L A Γ Δ
    | drop {A Γ Δ} : Command L Γ Δ → Consumer L A Γ Δ
    | caseSum {A B Γ₁ Γ₂ Γ Δ₁ Δ₂ Δ} :
        Consumer L A Γ₁ Δ₁ → Cover Γ₁ Γ₂ Γ → Cover Δ₁ Δ₂ Δ → Consumer L B Γ₂ Δ₂ →
        Consumer L (.sum A B) Γ Δ
    | splitBoth {A B Γ Δ} : Command L (A :: B :: Γ) Δ → Consumer L (.tensor A B) Γ Δ
    | splitFst {A B Γ Δ} : Command L (A :: Γ) Δ → Consumer L (.tensor A B) Γ Δ
    | splitSnd {A B Γ Δ} : Command L (B :: Γ) Δ → Consumer L (.tensor A B) Γ Δ
    /-- Exit zero feeds a fresh state to the same captured environment. -/
    | loop {A Γ Δ} : Consumer L A Γ (A :: Δ) → Consumer L A Γ Δ

  inductive Command (L : Sig.{s,p,e}) : Ctx L.Base → Pred.{_, max s p e} (Ctx L.Base) where
    | cut {A Γ₁ Γ₂ Γ Δ} : Producer L A Γ₁ → Cover Γ₁ Γ₂ Γ → Consumer L A Γ₂ Δ → Command L Γ Δ
    | join {A Γ₁ Γ₂ Γ Δ₁ Δ₂ Δ} : Command L Γ₁ (A :: Δ₁) → Cover Γ₁ Γ₂ Γ → Cover Δ₁ Δ₂ Δ →
        Consumer L A Γ₂ Δ₂ → Command L Γ Δ
    | perform {A B Γ₁ Γ₂ Γ Δ} : L.Eff A B → Producer L A Γ₁ → Cover Γ₁ Γ₂ Γ →
        Consumer L B Γ₂ Δ → Command L Γ Δ
end

abbrev Command.onInputs (L : Sig) (Δ : Ctx L.Base) := fun Γ => Command L Γ Δ
abbrev Consumer.onInputs (L : Sig) (A : Ty L.Base) (Δ : Ctx L.Base) := fun Γ => Consumer L A Γ Δ

variable {L : Sig.{s,p,e}} {A B R : Ty L.Base} {Γ Γ₁ Θ Γ₂ Δ : Ctx L.Base}

def pair (s : (Producer L A ∗ Producer L B) Γ) : Producer L (.tensor A B) Γ :=
  .pair s.px s.sep s.qx

def cut (s : (Producer L A ∗ Consumer.onInputs L A Δ) Γ) : Command L Γ Δ :=
  .cut s.px s.sep s.qx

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

/-! ## Substitution on the active support (McBride §9) -/

/-- Passive occurrences are renamed by one thinning. Only active occurrences
carry images, each with its own support inside the target. -/
structure HSub (L : Sig.{s,p,e}) (Γ Γ₁ : Ctx L.Base) where
  pass : Ctx L.Base
  act : Ctx L.Base
  parti : Split pass act Γ
  passTrg : Thin pass Γ₁
  images : All (fun A => Thinned (Producer L A) Γ₁) act

def HSub.restrict (i : Thin Θ Γ) (s : HSub L Γ Γ₁) : HSub L Θ Γ₁ :=
  let r := restrictSplit i s.parti
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1.comp s.passTrg, r.2.2.2.2.select s.images⟩

private def skipAll {F : Ty L.Base → Ctx L.Base → Type (max s p)} (A : Ty L.Base) : {xs : Ctx L.Base} →
    All (fun B => Thinned (F B) Γ₁) xs → All (fun B => Thinned (F B) (A :: Γ₁)) xs
  | [], _ => ⟨⟩
  | _ :: _, ρ => (⟨ρ.1.supp, .skip ρ.1.thin, ρ.1.term⟩, skipAll A ρ.2)

def HSub.lift (A : Ty L.Base) (s : HSub L Γ Γ₁) : HSub L (A :: Γ) (A :: Γ₁) :=
  ⟨A :: s.pass, s.act, .left s.parti, .keep s.passTrg, skipAll A s.images⟩

def HSub.identity (Γ : Ctx L.Base) : HSub L Γ Γ :=
  ⟨Γ, [], (Split.allRight _).flip, .id _, ⟨⟩⟩

/-- A renaming when no input is active. -/
def HSub.passive? : HSub L Γ Γ₁ → Option (Thin Γ Γ₁)
  | ⟨_, [], w, t, _⟩ => some (Eq.rec (motive := fun X _ => Thin X Γ₁) t w.emptyRightInv)
  | ⟨_, _ :: _, _, _, _⟩ => none

/-- Return the term itself under a renaming when no input is active. -/
@[inline] def HSub.guard {P : Ctx L.Base → Type u} (s : HSub L Γ Γ₁) (x : P Γ)
    (k : Unit → Thinned P Γ₁) : Thinned P Γ₁ :=
  match s.passive? with
  | some t => ⟨Γ, t, x⟩
  | none => k ()

def thinEmpty {S : Type u} : (X : List S) → Thin [] X
  | [] => .nil
  | _ :: X => .skip (thinEmpty X)

def HSub.var : HSub L [A] Γ₁ → Thinned (Producer L A) Γ₁
  | ⟨_, _, .left .nil, t, _⟩ => ⟨_, t, .var⟩
  | ⟨_, _, .right .nil, _, i⟩ => i.1

private def HSub.empty : HSub L [] Γ₁ → Thin [] Γ₁
  | ⟨_, _, .nil, i, _⟩ => i

/-- The two child thinnings determine the new parent support and occurrence routing. -/
@[inline] private def together {P : Ctx L.Base → Type u} {Q : Ctx L.Base → Type v}
    {T : Ctx L.Base → Type w}
    (node : ∀ {X Y Z}, P X → Cover X Y Z → Q Y → T Z)
    (a : Thinned P Γ₁) (b : Thinned Q Γ₁) : Thinned T Γ₁ :=
  let c := a.thin.coprod b.thin
  ⟨c.1, c.2.1, node a.term c.2.2 b.term⟩

def hsubP {A : Ty L.Base} {Γ Γ₁ : Ctx L.Base} (p : Producer L A Γ) (s : HSub L Γ Γ₁) : Thinned (Producer L A) Γ₁ :=
  s.guard p fun _ =>
    match p with
    | .var => s.var
    | .unit => ⟨[], s.empty, .unit⟩
    | .inl p =>
      let r := hsubP p s
      ⟨r.supp, r.thin, .inl r.term⟩
    | .inr p =>
      let r := hsubP p s
      ⟨r.supp, r.thin, .inr r.term⟩
    | .prim op p =>
      let r := hsubP p s
      ⟨r.supp, r.thin, .prim op r.term⟩
    | .pair p w q =>
      together Producer.pair (hsubP p (s.restrict w.thinLeft)) (hsubP q (s.restrict w.thinRight))

def bindOne : Thinned (Command.onInputs L Δ) (A :: Γ₁) → Thinned (Consumer.onInputs L A Δ) Γ₁
  | ⟨_, .keep i, d⟩ => ⟨_, i, .muTilde d⟩
  | ⟨_, .skip i, d⟩ => ⟨_, i, .drop d⟩

/-- Bind precisely the tensor fields that survive tightening. -/
def bindPair : Thinned (Command.onInputs L Δ) (A :: B :: Γ) →
    Thinned (Consumer.onInputs L (.tensor A B) Δ) Γ
  | ⟨_, .keep i, d⟩ => left i d
  | ⟨_, .skip i, d⟩ => right i d
where
  left : {Θ : Ctx L.Base} → Thin Θ (B :: Γ) → Command L (A :: Θ) Δ →
      Thinned (Consumer.onInputs L (.tensor A B) Δ) Γ
    | _, .keep i, d => ⟨_, i, .splitBoth d⟩
    | _, .skip i, d => ⟨_, i, .splitFst d⟩
  right : {Θ : Ctx L.Base} → Thin Θ (B :: Γ) → Command L Θ Δ →
      Thinned (Consumer.onInputs L (.tensor A B) Δ) Γ
    | _, .keep i, d => ⟨_, i, .splitSnd d⟩
    | _, .skip i, d => ⟨_, i, .drop d⟩

def bindFst : Thinned (Command.onInputs L Δ) (A :: Γ) →
    Thinned (Consumer.onInputs L (.tensor A B) Δ) Γ
  | ⟨_, .keep i, d⟩ => ⟨_, i, .splitFst d⟩
  | ⟨_, .skip i, d⟩ => ⟨_, i, .drop d⟩

def bindSnd : Thinned (Command.onInputs L Δ) (B :: Γ) →
    Thinned (Consumer.onInputs L (.tensor A B) Δ) Γ
  | ⟨_, .keep i, d⟩ => ⟨_, i, .splitSnd d⟩
  | ⟨_, .skip i, d⟩ => ⟨_, i, .drop d⟩

mutual
  def hsubK {A : Ty L.Base} {Γ Γ₁ Δ : Ctx L.Base} (k : Consumer L A Γ Δ) (s : HSub L Γ Γ₁) : Thinned (Consumer.onInputs L A Δ) Γ₁ :=
    s.guard (P := Consumer.onInputs L A Δ) k fun _ =>
      match k with
      | .absurd => ⟨[], s.empty, .absurd⟩
      | .covar => ⟨[], s.empty, .covar⟩
      | .muTilde d => bindOne (hsubC d (s.lift _))
      | .drop d =>
        let r := hsubC d s
        ⟨r.supp, r.thin, .drop r.term⟩
      | .caseSum l w u r =>
        together (fun x g => Consumer.caseSum x g u) (hsubK l (s.restrict w.thinLeft)) (hsubK r (s.restrict w.thinRight))
      | .splitBoth d => bindPair (hsubC d ((s.lift _).lift _))
      | .splitFst d => bindFst (hsubC d (s.lift _))
      | .splitSnd d => bindSnd (hsubC d (s.lift _))
      | .loop k =>
        let r := hsubK k s
        ⟨_, r.thin, .loop r.term⟩

  def hsubC {Γ Γ₁ Δ : Ctx L.Base} (d : Command L Γ Δ) (s : HSub L Γ Γ₁) : Thinned (Command.onInputs L Δ) Γ₁ :=
    s.guard (P := Command.onInputs L Δ) d fun _ =>
      match d with

      | .cut p w k =>
        together Command.cut (hsubP p (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
      | .join d w u k =>
        together (fun x g => Command.join x g u) (hsubC d (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
      | .perform op p w k =>
        together (Command.perform op) (hsubP p (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
end

/-- The substitution of one let reduction. -/
def HSub.ofCut (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ) : HSub L (A :: Γ₁) Θ :=
  ⟨Γ₁, [A], .right (Split.allRight Γ₁).flip, w.thinRight, (⟨Γ, w.thinLeft, p⟩, ⟨⟩)⟩

private def prependActive {S : Type u} (Γ : List S) : (P : List S) → Split Γ P (P ++ Γ)
  | [] => (Split.allRight Γ).flip
  | _ :: P => .right (prependActive Γ P)

def HSub.ofPair {Ξ P : Ctx L.Base} (p : Producer L A Γ) (v : Cover Γ Γ₁ Θ)
    (q : Producer L B Γ₁) (w : Cover Θ Ξ Γ₂) (mask : Thin P [A, B]) : HSub L (P ++ Ξ) Γ₂ :=
  ⟨Ξ, P, prependActive Ξ P, w.thinRight, mask.select
    ⟨⟨_, v.thinLeft.comp w.thinLeft, p⟩, ⟨_, v.thinRight.comp w.thinLeft, q⟩, ⟨⟩⟩⟩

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
  | A :: Δ => Sum (Val V A) (ExitVal V Δ)

def ExitVal.inject {Base : Type s} {V : Base → Type v} {A : Ty Base} :
    {Δ : Ctx Base} → Elem A Δ → Val V A → ExitVal V Δ
  | _, .here, a => .inl a
  | _, .there i, a => .inr (inject i a)

def ExitVal.get {Base : Type s} {V : Base → Type v} {A : Ty Base}
    (z : ExitVal V [A]) : Val V A := Sum.elim id PEmpty.elim z

end Sonatina.Sequent

namespace Sonatina.Binding.Thin
open Prelude Sequent
variable {Base : Type s} {V : Base → Type v} {A : Ty Base} {Δ E F : Ctx Base}

/-- The covariant action on the exit sum, dual to selection on environments. -/
def injectExit : {Δ E : Ctx Base} → Thin Δ E → ExitVal V Δ → ExitVal V E
  | _, _, .nil, x => x
  | _, _, .keep _, .inl x => .inl x
  | _, _, .keep i, .inr x => .inr (injectExit i x)
  | _, _, .skip i, x => .inr (injectExit i x)

theorem injectExitId (z : ExitVal V Δ) : (id Δ).injectExit z = z := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => cases z with
    | inl => rfl
    | inr z => exact congrArg Sum.inr (ih z)

theorem injectExitComp (i : Thin Δ E) (j : Thin E F) (z : ExitVal V Δ) :
    (i.comp j).injectExit z = j.injectExit (i.injectExit z) := by
  induction j generalizing Δ with
  | nil => cases i; rfl
  | skip _ ih => exact congrArg Sum.inr (ih i z)
  | keep _ ih => cases i with
    | skip i => exact congrArg Sum.inr (ih i z)
    | keep i => cases z with
      | inl => rfl
      | inr z => exact congrArg Sum.inr (ih i z)

theorem injectExit_embed (t : Thin Δ E) (i : Elem A Δ) (x : Val V A) :
    t.injectExit (ExitVal.inject i x) = ExitVal.inject (t.embed i) x := by
  induction t with
  | nil => cases i
  | skip _ ih => exact congrArg Sum.inr (ih i)
  | keep _ ih => cases i with
    | here => rfl
    | there i => exact congrArg Sum.inr (ih i)

theorem injectExit_here (t : Thin [A] Δ) (x : Val V A) :
    t.injectExit (.inl x) = ExitVal.inject (t.embed .here) x :=
  injectExit_embed t .here x

end Sonatina.Binding.Thin

namespace Sonatina.Sequent
open Prelude Sonatina.Binding
variable {L : Sig.{s,p,e}} {A B R : Ty L.Base} {Γ Γ₁ Θ Γ₂ Δ : Ctx L.Base}

local infixr:65 " ∗ " => PRSA.Star

abbrev ScopedCmd (L : Sig) (Γ Δ : Ctx L.Base) := Thinned (fun E => Command L Γ E) Δ
abbrev ScopedCons (L : Sig) (A : Ty L.Base) (Γ Δ : Ctx L.Base) := Thinned (fun E => Consumer L A Γ E) Δ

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

structure Request (Base : Type s) (E : Ty Base → Ty Base → Type e) (V : Base → Type v) where
  {input output : Ty Base}
  op : E input output
  arg : Val V input

abbrev Eff (Base : Type s) (E : Ty Base → Ty Base → Type e) (V : Base → Type v) : Container where
  Shape := Request Base E V
  Pos q := Val V q.output

@[reducible] def Model.free (L : Sig) (V : L.Base → Type v) (ops : PureOp L V) :
    Model L where
  ValBase := V
  pureOp := ops
  Comp := Container.Free (Eff L.Base L.Eff V)
  ret := .pure
  bind := Container.Free.bind
  effOp op a k := Container.Free.request (C := Eff L.Base L.Eff V) ⟨op, a⟩ k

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
  effOpCongr := fun op a => fun h => Container.Free.Agreement.request (C := Eff L.Base L.Eff V) ⟨op, a⟩ h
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

def resume (M : Model L) (x : M.Comp (ExitVal M.ValBase (A :: Δ)))
    (k : Val M.ValBase A → M.Comp (ExitVal M.ValBase Δ)) : M.Comp (ExitVal M.ValBase Δ) :=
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
  def Consumer.evalIn (M : ElgotModel L) : {A : Ty L.Base} → {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) →
      Consumer L A Γ Δ → Env M.ValBase Γ → Val M.ValBase A → M.Comp (ExitVal M.ValBase Z)
    | _, _, _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, _, t, .covar, _, x => M.ret (t.injectExit (.inl x))
    | _, _, _, _, t, .muTilde d, ρ, x => d.evalIn M t ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, ρ, _ => d.evalIn M t ρ
    | _, _, _, _, t, .caseSum l w u r, ρ, x => Sum.elim (l.evalIn M (u.thinLeft.comp t) (w.split ρ).1) (r.evalIn M (u.thinRight.comp t) (w.split ρ).2) x
    | _, _, _, _, t, .splitBoth d, ρ, x => d.evalIn M t (x.1, x.2, ρ)
    | _, _, _, _, t, .splitFst d, ρ, x => d.evalIn M t (x.1, ρ)
    | _, _, _, _, t, .splitSnd d, ρ, x => d.evalIn M t (x.2, ρ)
    | _, _, _, _, t, .loop k, ρ, x => M.iter (k.evalIn M (.keep t) ρ) x

  def Command.evalIn (M : ElgotModel L) : {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) →
      Command L Γ Δ → Env M.ValBase Γ → M.Comp (ExitVal M.ValBase Z)
    | _, _, _, t, .cut p w k, ρ =>
      let r := w.split ρ
      k.evalIn M t r.2 (p.eval M.toModel r.1)
    | _, _, _, t, .join d w u k, ρ =>
      let r := w.split ρ
      resume M.toModel (d.evalIn M (.keep (u.thinLeft.comp t)) r.1) (k.evalIn M (u.thinRight.comp t) r.2)
    | _, _, _, t, .perform op p w k, ρ =>
      let r := w.split ρ
      M.effOp op (p.eval M.toModel r.1) (k.evalIn M t r.2)
end

abbrev Command.eval (M : ElgotModel L) (d : Command L Γ Δ) :=
  d.evalIn M (.id Δ)

abbrev Consumer.eval (M : ElgotModel L) (k : Consumer L A Γ Δ) :=
  k.evalIn M (.id Δ)

abbrev ScopedCmd.eval (M : ElgotModel L) (d : ScopedCmd L Γ Δ) := d.term.evalIn M d.thin
abbrev ScopedCons.eval (M : ElgotModel L) (k : ScopedCons L A Γ Δ) := k.term.evalIn M k.thin

/-! ## Pure fragments of a mixed signature -/

-- One traversal, with independent tests for requests and back edges.
-- The conjunction keeps the proof shape of cases and joins for runPure.
mutual
  def Consumer.permits (effects loops : Bool) : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → Consumer L A Γ Δ → Prop
    | _, _, _, .absurd | _, _, _, .covar => True
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .splitBoth d | _, _, _, .splitFst d | _, _, _, .splitSnd d => d.permits effects loops
    | _, _, _, .loop k => (match loops with | false => False | true => k.permits effects loops)
    | _, _, _, .caseSum l _ _ r => l.permits effects loops ∧ r.permits effects loops

  def Command.permits (effects loops : Bool) : {Γ Δ : Ctx L.Base} → Command L Γ Δ → Prop
    | _, _, .cut _ _ k => k.permits effects loops
    | _, _, .join d _ _ k => d.permits effects loops ∧ k.permits effects loops
    | _, _, .perform _ _ _ k => (match effects with | false => False | true => k.permits effects loops)
end

mutual
  def Consumer.decidePermits (effects loops : Bool) : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → (k : Consumer L A Γ Δ) →
      Decidable (k.permits effects loops)
    | _, _, _, .absurd | _, _, _, .covar => .isTrue True.intro
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .splitBoth d | _, _, _, .splitFst d | _, _, _, .splitSnd d => d.decidePermits effects loops
    | _, _, _, .loop k => by
      cases loops
      · exact .isFalse id
      · exact k.decidePermits effects true
    | _, _, _, .caseSum l _ _ r =>
      match l.decidePermits effects loops with
      | .isFalse h => .isFalse fun e => h e.1
      | .isTrue hl =>
        match r.decidePermits effects loops with
        | .isFalse h => .isFalse fun e => h e.2
        | .isTrue hr => .isTrue ⟨hl, hr⟩

  def Command.decidePermits (effects loops : Bool) : {Γ Δ : Ctx L.Base} → (d : Command L Γ Δ) → Decidable (d.permits effects loops)

    | _, _, .cut _ _ k => k.decidePermits effects loops
    | _, _, .join d _ _ k =>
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

abbrev Consumer.isPure (k : Consumer L A Γ Δ) : Prop := k.permits false true
abbrev Consumer.isAcyclic (k : Consumer L A Γ Δ) : Prop := k.permits true false
abbrev Consumer.isStraight (k : Consumer L A Γ Δ) : Prop := k.permits false false

abbrev Command.isPure (d : Command L Γ Δ) : Prop := d.permits false true
def Command.decidePure (d : Command L Γ Δ) : Decidable d.isPure := d.decidePermits false true
abbrev Command.isAcyclic (d : Command L Γ Δ) : Prop := d.permits true false
def Command.decideAcyclic (d : Command L Γ Δ) : Decidable d.isAcyclic := d.decidePermits true false
/-- No effects and no back edges. The command may still branch. -/
abbrev Command.isStraight (d : Command L Γ Δ) : Prop := d.permits false false

abbrev Acyclic (L : Sig) (Γ Δ : Ctx L.Base) := {d : Command L Γ Δ // d.isAcyclic}
abbrev Acyclic.onInputs (L : Sig) (Δ : Ctx L.Base) := fun Γ => Acyclic L Γ Δ

mutual
  theorem Consumer.pureOf (no : NoEff L) : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
      (k : Consumer L A Γ Δ) → k.isPure
    | _, _, _, .absurd | _, _, _, .covar => True.intro
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .splitBoth d | _, _, _, .splitFst d | _, _, _, .splitSnd d => d.pureOf no
    | _, _, _, .loop k => k.pureOf no
    | _, _, _, .caseSum l _ _ r => ⟨l.pureOf no, r.pureOf no⟩

  theorem Command.pureOf (no : NoEff L) : {Γ Δ : Ctx L.Base} → (d : Command L Γ Δ) → d.isPure
    | _, _, .cut _ _ k => k.pureOf no
    | _, _, .join d _ _ k => ⟨d.pureOf no, k.pureOf no⟩
    | _, _, .perform op _ _ _ => no op
end

mutual
  theorem Consumer.acyclicOfStraight : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
      (k : Consumer L A Γ Δ) → k.isStraight → k.isAcyclic
    | _, _, _, .absurd, _ | _, _, _, .covar, _ => True.intro
    | _, _, _, .muTilde d, h | _, _, _, .drop d, h | _, _, _, .splitBoth d, h | _, _, _, .splitFst d, h | _, _, _, .splitSnd d, h => d.acyclicOfStraight h
    | _, _, _, .loop _, h => False.elim h
    | _, _, _, .caseSum l _ _ r, h => ⟨l.acyclicOfStraight h.1, r.acyclicOfStraight h.2⟩

  theorem Command.acyclicOfStraight : {Γ Δ : Ctx L.Base} → (d : Command L Γ Δ) → d.isStraight → d.isAcyclic
    | _, _, .cut _ _ k, h => k.acyclicOfStraight h
    | _, _, .join d _ _ k, h => ⟨d.acyclicOfStraight h.1, k.acyclicOfStraight h.2⟩
    | _, _, .perform _ _ _ _, h => False.elim (h)

end

mutual
  theorem Consumer.straight : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
      (k : Consumer L A Γ Δ) → k.isPure → k.isAcyclic → k.isStraight
    | _, _, _, .absurd, _, _ | _, _, _, .covar, _, _ => True.intro
    | _, _, _, .muTilde d, h, a | _, _, _, .drop d, h, a | _, _, _, .splitBoth d, h, a | _, _, _, .splitFst d, h, a | _, _, _, .splitSnd d, h, a => d.straight h a
    | _, _, _, .loop _, _, h => False.elim h
    | _, _, _, .caseSum l _ _ r, h, a => ⟨l.straight h.1 a.1, r.straight h.2 a.2⟩

  theorem Command.straight : {Γ Δ : Ctx L.Base} → (d : Command L Γ Δ) →
      d.isPure → d.isAcyclic → d.isStraight
    | _, _, .cut _ _ k, h, a => k.straight h a
    | _, _, .join d _ _ k, h, a => ⟨d.straight h.1 a.1, k.straight h.2 a.2⟩
    | _, _, .perform _ _ _ _, h, _ => False.elim h

end

theorem Consumer.straightOf (no : NoEff L) (k : Consumer L A Γ Δ) (ha : k.isAcyclic) :
    k.isStraight := k.straight (k.pureOf no) ha

theorem Command.straightOf (no : NoEff L) (d : Command L Γ Δ) (ha : d.isAcyclic) :
    d.isStraight := d.straight (d.pureOf no) ha

mutual
  def Consumer.evalAcyclicIn (M : Model L) : {A : Ty L.Base} → {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) →
      (k : Consumer L A Γ Δ) → k.isAcyclic → Env M.ValBase Γ → Val M.ValBase A → M.Comp (ExitVal M.ValBase Z)
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, t, .covar, _, _, x => M.ret (t.injectExit (.inl x))
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.evalAcyclicIn M t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.evalAcyclicIn M t h ρ
    | _, _, _, _, t, .caseSum l w u r, h, ρ, x =>
      Sum.elim (l.evalAcyclicIn M (u.thinLeft.comp t) h.1 (w.split ρ).1) (r.evalAcyclicIn M (u.thinRight.comp t) h.2 (w.split ρ).2) x
    | _, _, _, _, t, .splitBoth d, h, ρ, x => d.evalAcyclicIn M t h (x.1, x.2, ρ)
    | _, _, _, _, t, .splitFst d, h, ρ, x => d.evalAcyclicIn M t h (x.1, ρ)
    | _, _, _, _, t, .splitSnd d, h, ρ, x => d.evalAcyclicIn M t h (x.2, ρ)
    | _, _, _, _, _, .loop _, h, _, _ => False.elim h

  def Command.evalAcyclicIn (M : Model L) : {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) →
      (d : Command L Γ Δ) → d.isAcyclic → Env M.ValBase Γ → M.Comp (ExitVal M.ValBase Z)
    | _, _, _, t, .cut p w k, h, ρ =>
      let r := w.split ρ
      k.evalAcyclicIn M t h r.2 (p.eval M r.1)
    | _, _, _, t, .join d w u k, h, ρ =>
      let r := w.split ρ
      resume M (d.evalAcyclicIn M (.keep (u.thinLeft.comp t)) h.1 r.1) (k.evalAcyclicIn M (u.thinRight.comp t) h.2 r.2)
    | _, _, _, t, .perform op p w k, h, ρ =>
      let r := w.split ρ
      M.effOp op (p.eval M r.1) (k.evalAcyclicIn M t h r.2)
end

abbrev Command.evalAcyclic (M : Model L) (d : Command L Γ Δ) :=
  d.evalAcyclicIn M (.id Δ)

abbrev Consumer.evalAcyclic (M : Model L) (k : Consumer L A Γ Δ) :=
  k.evalAcyclicIn M (.id Δ)

abbrev Command.evalFree (V : L.Base → Type v) (ops : PureOp L V) (d : Command L Γ Δ) :=
  d.evalAcyclic (Model.free L V ops)

abbrev Consumer.evalFree (V : L.Base → Type v) (ops : PureOp L V) (k : Consumer L A Γ Δ) :=
  k.evalAcyclic (Model.free L V ops)

abbrev Command.evalFreeIn (V : L.Base → Type v) (ops : PureOp L V) {Z} (j : Thin Δ Z) (d : Command L Γ Δ) :=
  d.evalAcyclicIn (Model.free L V ops) j
abbrev Consumer.evalFreeIn (V : L.Base → Type v) (ops : PureOp L V) {Z} (j : Thin Δ Z) (k : Consumer L A Γ Δ) :=
  k.evalAcyclicIn (Model.free L V ops) j

mutual
  def Consumer.runPureIn (V : L.Base → Type v) (ops : PureOp L V) :
      {A : Ty L.Base} → {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) → (k : Consumer L A Γ Δ) →
      k.isStraight → Env V Γ → Val V A → ExitVal V Z
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, t, .covar, _, _, x => t.injectExit (.inl x)
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.runPureIn V ops t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.runPureIn V ops t h ρ
    | _, _, _, _, t, .caseSum l w u r, h, ρ, x =>
      Sum.elim (l.runPureIn V ops (u.thinLeft.comp t) h.1 (w.split ρ).1) (r.runPureIn V ops (u.thinRight.comp t) h.2 (w.split ρ).2) x
    | _, _, _, _, t, .splitBoth d, h, ρ, x => d.runPureIn V ops t h (x.1, x.2, ρ)
    | _, _, _, _, t, .splitFst d, h, ρ, x => d.runPureIn V ops t h (x.1, ρ)
    | _, _, _, _, t, .splitSnd d, h, ρ, x => d.runPureIn V ops t h (x.2, ρ)
    | _, _, _, _, _, .loop _, h, _, _ => False.elim h

  def Command.runPureIn (V : L.Base → Type v) (ops : PureOp L V) :
      {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) → (d : Command L Γ Δ) → d.isStraight → Env V Γ → ExitVal V Z
    | _, _, _, t, .cut p w k, h, ρ =>
      let r := w.split ρ
      k.runPureIn V ops t h r.2 (p.evalVal V ops r.1)
    | _, _, _, t, .join d w u k, h, ρ =>
      let r := w.split ρ
      Sum.elim (k.runPureIn V ops (u.thinRight.comp t) h.2 r.2) id (d.runPureIn V ops (.keep (u.thinLeft.comp t)) h.1 r.1)

    | _, _, _, _, .perform _ _ _ _, h, _ => False.elim h
end

abbrev Command.runPure (V : L.Base → Type v) (ops : PureOp L V) (d : Command L Γ Δ) :=
  d.runPureIn V ops (.id Δ)

abbrev Consumer.runPure (V : L.Base → Type v) (ops : PureOp L V) (k : Consumer L A Γ Δ) :=
  k.runPureIn V ops (.id Δ)

def Structural.run {R : Ty Empty} {Γ : Ctx Empty} (d : Command Structural Γ [R])
    (ha : d.isAcyclic) (ρ : Env valBase Γ) : Val valBase R :=
  ExitVal.get (d.runPure valBase pureOp (d.straightOf noEff ha) ρ)

theorem resumeCongr (M : LawfulModel L) {x y : M.Comp (ExitVal M.ValBase (A :: Δ))}
    {k l : Val M.ValBase A → M.Comp (ExitVal M.ValBase Δ)}
    (h : M.Rel x y) (g : ∀ a, M.Rel (k a) (l a)) :
    M.Rel (resume M.toModel x k) (resume M.toModel y l) :=
  M.bindCongr h fun z => by cases z with
    | inl a => exact g a
    | inr _ => exact M.refl _

mutual
  theorem Consumer.evalRunPureIn (M : LawfulModel L) :
      {A : Ty L.Base} → {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) → (k : Consumer L A Γ Δ) →
      (h : k.isStraight) → (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.evalAcyclicIn M.toModel t (k.acyclicOfStraight h) ρ x) (M.ret (k.runPureIn M.ValBase M.pureOp t h ρ x))
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _, _ => M.refl _
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.evalRunPureIn M t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.evalRunPureIn M t h ρ
    | _, _, _, _, t, .caseSum l w u r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalRunPureIn M (u.thinLeft.comp t) h.1 (w.split ρ).1 a
      | inr b => exact r.evalRunPureIn M (u.thinRight.comp t) h.2 (w.split ρ).2 b
    | _, _, _, _, t, .splitBoth d, h, ρ, x => d.evalRunPureIn M t h (x.1, x.2, ρ)
    | _, _, _, _, t, .splitFst d, h, ρ, x => d.evalRunPureIn M t h (x.1, ρ)
    | _, _, _, _, t, .splitSnd d, h, ρ, x => d.evalRunPureIn M t h (x.2, ρ)
    | _, _, _, _, _, .loop _, h, _, _ => False.elim h

  theorem Command.evalRunPureIn (M : LawfulModel L) :
      {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) → (d : Command L Γ Δ) → (h : d.isStraight) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.evalAcyclicIn M.toModel t (d.acyclicOfStraight h) ρ) (M.ret (d.runPureIn M.ValBase M.pureOp t h ρ))
    | _, _, _, t, .cut p w k, h, ρ => k.evalRunPureIn M t h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, _, t, .join d w u k, h, ρ => by
      let r := w.split ρ
      dsimp only [Command.evalAcyclicIn, Command.runPureIn, resume]
      refine M.trans (M.bindCongr (d.evalRunPureIn M (.keep (u.thinLeft.comp t)) h.1 r.1) (fun _ => M.refl _))
        (M.trans (M.retBind _ _) ?_)
      cases d.runPureIn M.ValBase M.pureOp (.keep (u.thinLeft.comp t)) h.1 (w.split ρ).1 with
      | inl x => exact k.evalRunPureIn M (u.thinRight.comp t) h.2 r.2 x
      | inr _ => exact M.refl _

    | _, _, _, _, .perform _ _ _ _, h, _ => False.elim h
end

theorem Command.evalRunPure (M : LawfulModel L) (d : Command L Γ Δ) (h : d.isStraight) (ρ : Env M.ValBase Γ) :
    M.Rel (d.evalAcyclic M.toModel (d.acyclicOfStraight h) ρ) (M.ret (d.runPure M.ValBase M.pureOp h ρ)) :=
  d.evalRunPureIn M (.id _) h ρ

theorem Consumer.evalRunPure (M : LawfulModel L) (k : Consumer L A Γ Δ)
    (h : k.isStraight) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (k.evalAcyclic M.toModel (k.acyclicOfStraight h) ρ x) (M.ret (k.runPure M.ValBase M.pureOp h ρ x)) :=
  k.evalRunPureIn M (.id _) h ρ x

mutual
  theorem Consumer.evalOfAcyclicIn (M : LawfulElgotModel L) :
      {A : Ty L.Base} → {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) → (k : Consumer L A Γ Δ) →
      (h : k.isAcyclic) → (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.evalIn M.toElgotModel t ρ x) (k.evalAcyclicIn M.toModel t h ρ x)
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _, _ => M.refl _
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.evalOfAcyclicIn M t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.evalOfAcyclicIn M t h ρ
    | _, _, _, _, t, .caseSum l w u r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalOfAcyclicIn M (u.thinLeft.comp t) h.1 (w.split ρ).1 a
      | inr b => exact r.evalOfAcyclicIn M (u.thinRight.comp t) h.2 (w.split ρ).2 b
    | _, _, _, _, t, .splitBoth d, h, ρ, x => d.evalOfAcyclicIn M t h (x.1, x.2, ρ)
    | _, _, _, _, t, .splitFst d, h, ρ, x => d.evalOfAcyclicIn M t h (x.1, ρ)
    | _, _, _, _, t, .splitSnd d, h, ρ, x => d.evalOfAcyclicIn M t h (x.2, ρ)
    | _, _, _, _, _, .loop _, h, _, _ => False.elim h

  theorem Command.evalOfAcyclicIn (M : LawfulElgotModel L) :
      {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) → (d : Command L Γ Δ) → (h : d.isAcyclic) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.evalIn M.toElgotModel t ρ) (d.evalAcyclicIn M.toModel t h ρ)
    | _, _, _, t, .cut p w k, h, ρ => k.evalOfAcyclicIn M t h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, _, t, .join d w u k, h, ρ =>
      resumeCongr M.toLawfulModel (d.evalOfAcyclicIn M (.keep (u.thinLeft.comp t)) h.1 (w.split ρ).1)
        (k.evalOfAcyclicIn M (u.thinRight.comp t) h.2 (w.split ρ).2)

    | _, _, _, t, .perform op p w k, h, ρ =>
      M.effOpCongr op (p.eval M.toModel (w.split ρ).1) (k.evalOfAcyclicIn M t h (w.split ρ).2)
end

theorem Command.evalOfAcyclic (M : LawfulElgotModel L) (d : Command L Γ Δ) (h : d.isAcyclic) (ρ : Env M.ValBase Γ) :
    M.Rel (d.eval M.toElgotModel ρ) (d.evalAcyclic M.toModel h ρ) :=
  d.evalOfAcyclicIn M (.id _) h ρ

theorem Consumer.evalOfAcyclic (M : LawfulElgotModel L) (k : Consumer L A Γ Δ)
    (h : k.isAcyclic) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (k.eval M.toElgotModel ρ x) (k.evalAcyclic M.toModel h ρ x) :=
  k.evalOfAcyclicIn M (.id _) h ρ x

theorem Command.evalStraightIn (M : LawfulElgotModel L) {Z} (t : Thin Δ Z) (d : Command L Γ Δ)
    (h : d.isStraight) (ρ : Env M.ValBase Γ) :
    M.Rel (d.evalIn M.toElgotModel t ρ) (M.ret (d.runPureIn M.ValBase M.pureOp t h ρ)) :=
  M.trans (d.evalOfAcyclicIn M t (d.acyclicOfStraight h) ρ) (d.evalRunPureIn M.toLawfulModel t h ρ)

theorem Command.evalStraight (M : LawfulElgotModel L) (d : Command L Γ Δ)
    (h : d.isStraight) (ρ : Env M.ValBase Γ) :
    M.Rel (d.eval M.toElgotModel ρ) (M.ret (d.runPure M.ValBase M.pureOp h ρ)) :=
  M.trans (d.evalOfAcyclic M (d.acyclicOfStraight h) ρ) (d.evalRunPure M.toLawfulModel h ρ)

/-! ## Interpreting free request trees -/

def Model.fold (M : Model L) {X} : Container.Free (Eff L.Base L.Eff M.ValBase) X → M.Comp X
  | .pure x => M.ret x
  | .request q k => M.effOp q.op q.arg (fun b => M.fold (k b))

private theorem foldBind (M : LawfulModel.{s,p,e,v,c} L) {X Y : Type v}
    (x : Container.Free (Eff L.Base L.Eff M.ValBase) X)
    (k : X → Container.Free (Eff L.Base L.Eff M.ValBase) Y) (l : X → M.Comp Y)
    (h : ∀ a, M.Rel (M.fold (k a)) (l a)) :
    M.Rel (M.fold (x.bind k)) (M.bind (M.fold x) l) := by
  induction x with
  | pure a => exact M.trans (h a) (M.symm (M.retBind a l))
  | request q _ ih =>
    exact M.trans (M.effOpCongr q.op q.arg ih) (M.symm (M.effOpBind q.op q.arg _ _))

mutual
  theorem Consumer.evalFoldIn (M : LawfulModel L) :
      {A : Ty L.Base} → {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) → (k : Consumer L A Γ Δ) → (h : k.isAcyclic) →
      (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (M.fold (k.evalFreeIn M.ValBase M.pureOp t h ρ x)) (k.evalAcyclicIn M.toModel t h ρ x)
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _, _ => M.refl _
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.evalFoldIn M t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.evalFoldIn M t h ρ
    | _, _, _, _, t, .caseSum l w u r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalFoldIn M (u.thinLeft.comp t) h.1 (w.split ρ).1 a
      | inr b => exact r.evalFoldIn M (u.thinRight.comp t) h.2 (w.split ρ).2 b
    | _, _, _, _, t, .splitBoth d, h, ρ, x => d.evalFoldIn M t h (x.1, x.2, ρ)
    | _, _, _, _, t, .splitFst d, h, ρ, x => d.evalFoldIn M t h (x.1, ρ)
    | _, _, _, _, t, .splitSnd d, h, ρ, x => d.evalFoldIn M t h (x.2, ρ)
    | _, _, _, _, _, .loop _, h, _, _ => False.elim h

  theorem Command.evalFoldIn (M : LawfulModel L) :
      {Γ Δ Z : Ctx L.Base} → (t : Thin Δ Z) → (d : Command L Γ Δ) → (h : d.isAcyclic) → (ρ : Env M.ValBase Γ) →
      M.Rel (M.fold (d.evalFreeIn M.ValBase M.pureOp t h ρ)) (d.evalAcyclicIn M.toModel t h ρ)

    | _, _, _, t, .cut p w k, h, ρ => k.evalFoldIn M t h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, _, t, .perform op p w k, h, ρ =>
      M.effOpCongr op (p.eval M.toModel (w.split ρ).1) (k.evalFoldIn M t h (w.split ρ).2)
    | _, _, _, t, .join d w u k, h, ρ => by
      let r := w.split ρ
      let free := Model.free L M.ValBase M.pureOp
      refine M.trans (foldBind M (d.evalAcyclicIn free (.keep (u.thinLeft.comp t)) h.1 r.1)
        (Sum.elim (k.evalAcyclicIn free (u.thinRight.comp t) h.2 r.2) free.ret)
        (Sum.elim (k.evalAcyclicIn M.toModel (u.thinRight.comp t) h.2 r.2) M.ret) ?_)
        (M.bindCongr (d.evalFoldIn M (.keep (u.thinLeft.comp t)) h.1 r.1) (fun _ => M.refl _))
      intro z
      cases z with
      | inl a => exact k.evalFoldIn M (u.thinRight.comp t) h.2 r.2 a
      | inr _ => exact M.refl _

end

theorem Command.evalFold (M : LawfulModel L) (d : Command L Γ Δ) (h : d.isAcyclic) (ρ : Env M.ValBase Γ) :
    M.Rel (M.fold (d.evalFree M.ValBase M.pureOp h ρ)) (d.evalAcyclic M.toModel h ρ) :=
  d.evalFoldIn M (.id _) h ρ

theorem Consumer.evalFold (M : LawfulModel L) (k : Consumer L A Γ Δ) (h : k.isAcyclic)
    (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (M.fold (k.evalFree M.ValBase M.pureOp h ρ x)) (k.evalAcyclic M.toModel h ρ x) :=
  k.evalFoldIn M (.id _) h ρ x

/-! ## Interpreting simultaneous substitutions -/

private def read (M : Model L) : {xs : Ctx L.Base} → All (fun A => Thinned (Producer L A) Γ₁) xs →
    Env M.ValBase Γ₁ → Env M.ValBase xs
  | [], _, _ => ⟨⟩
  | _ :: _, r, ρ => (r.1.term.eval M (r.1.thin.select ρ), read M r.2 ρ)

private theorem readSelect (M : Model L) : {ys xs : Ctx L.Base} → (j : Thin ys xs) →
    (r : All (fun A => Thinned (Producer L A) Γ₁) xs) → (ρ : Env M.ValBase Γ₁) →
    read M (j.select r) ρ = j.select (read M r ρ)
  | _, _, .nil, _, _ => rfl
  | _, _, .keep j, r, ρ => congrArg (_, ·) (readSelect M j r.2 ρ)
  | _, _, .skip j, r, ρ => readSelect M j r.2 ρ

private theorem readSkip (M : Model L) (x : Val M.ValBase A) : {xs : Ctx L.Base} →
    (r : All (fun A => Thinned (Producer L A) Γ₁) xs) → (ρ : Env M.ValBase Γ₁) →
    read M (skipAll A r) (x, ρ) = read M r ρ
  | [], _, _ => rfl
  | _ :: _, r, ρ => congrArg (_, ·) (readSkip M x r.2 ρ)

def HSub.env (M : Model L) (s : HSub L Γ Γ₁) (ρ : Env M.ValBase Γ₁) : Env M.ValBase Γ :=
  Sep.merge s.parti (s.passTrg.select ρ) (read M s.images ρ)

theorem HSub.envRestrict (M : Model L) (i : Thin Θ Γ) (s : HSub L Γ Γ₁) (ρ : Env M.ValBase Γ₁) :
    (s.restrict i).env M ρ = i.select (s.env M ρ) := by
  refine Eq.trans ?_ (mergeRestrict i s.parti _ _)
  dsimp only [env, restrict]
  rw [Thin.selectComp, readSelect]

theorem HSub.envLift (M : Model L) (x : Val M.ValBase A) (s : HSub L Γ Γ₁) (ρ : Env M.ValBase Γ₁) :
    (s.lift A).env M (x, ρ) = (x, s.env M ρ) := by
  dsimp only [env, lift, Sep.merge, Thin.select]
  rw [readSkip]

theorem HSub.envPassive (M : Model L) (s : HSub L Γ Γ₁) {t : Thin Γ Γ₁} (h : s.passive? = some t)
    (ρ : Env M.ValBase Γ₁) : t.select ρ = s.env M ρ := by
  obtain ⟨P, Q, w, j, r⟩ := s
  cases Q with
  | cons => cases h
  | nil =>
    cases h
    refine Eq.trans ?_ (mergeNil w w.emptyRightInv (j.select ρ) ⟨⟩)
    generalize w.emptyRightInv = e
    cases e
    rfl

theorem HSub.guardRec {P : Ctx L.Base → Type u} (C : Thinned P Γ₁ → Prop) (s : HSub L Γ Γ₁) (x : P Γ)
    (k : Unit → Thinned P Γ₁) (hs : ∀ t, s.passive? = some t → C ⟨Γ, t, x⟩) (hk : C (k ())) :
    C (s.guard x k) := by
  unfold guard
  cases h : s.passive? with
  | some t => exact hs t h
  | none => exact hk

theorem hsubP_sound (M : Model L) : {A : Ty L.Base} → {Γ Γ₁ : Ctx L.Base} → (p : Producer L A Γ) →
    (s : HSub L Γ Γ₁) → (ρ : Env M.ValBase Γ₁) →
    p.eval M (s.env M ρ) = (hsubP p s).term.eval M ((hsubP p s).thin.select ρ)
  | _, _, _, .var, ⟨_, _, .left .nil, _, _⟩, _ => rfl
  | _, _, _, .var, ⟨_, _, .right .nil, _, _⟩, _ => rfl
  | _, _, _, .unit, ⟨_, _, .nil, _, _⟩, _ => rfl
  | _, _, _, .inl p, s, ρ => by
    refine HSub.guardRec (P := Producer L _) (fun r => Producer.eval M (.inl p) (s.env M ρ) =
      r.term.eval M (r.thin.select ρ)) s _ _ ?_ ?_
    · intro t h
      exact (congrArg _ (s.envPassive M h ρ)).symm
    · exact congrArg Sum.inl (hsubP_sound M p s ρ)
  | _, _, _, .inr p, s, ρ => by
    refine HSub.guardRec (P := Producer L _) (fun r => Producer.eval M (.inr p) (s.env M ρ) =
      r.term.eval M (r.thin.select ρ)) s _ _ ?_ ?_
    · intro t h
      exact (congrArg _ (s.envPassive M h ρ)).symm
    · exact congrArg Sum.inr (hsubP_sound M p s ρ)
  | _, _, _, .prim op p, s, ρ => by
    refine HSub.guardRec (P := Producer L _) (fun r => Producer.eval M (.prim op p) (s.env M ρ) =
      r.term.eval M (r.thin.select ρ)) s _ _ ?_ ?_
    · intro t h
      exact (congrArg _ (s.envPassive M h ρ)).symm
    · exact congrArg (M.pureOp op) (hsubP_sound M p s ρ)
  | _, _, _, .pair p w q, s, ρ => by
    refine HSub.guardRec (P := Producer L _) (fun r => Producer.eval M (.pair p w q) (s.env M ρ) =
      r.term.eval M (r.thin.select ρ)) s _ _ ?_ ?_
    · intro t h
      exact (congrArg _ (s.envPassive M h ρ)).symm
    · have ha := hsubP_sound M p (s.restrict w.thinLeft) ρ
      have hb := hsubP_sound M q (s.restrict w.thinRight) ρ
      rw [HSub.envRestrict, Cover.selectLeft] at ha
      rw [HSub.envRestrict, Cover.selectRight] at hb
      dsimp only [together, Producer.eval, Producer.evalVal] at ha hb ⊢
      rw [Thin.selectCoprod, ha, hb]

theorem bindOne_soundIn (M : ElgotModel L) {Z} (t : Thin Δ Z) (r : Thinned (Command.onInputs L Δ) (A :: Γ₁)) (ρ : Env M.ValBase Γ₁)
    (x : Val M.ValBase A) :
    (bindOne r).term.evalIn M t ((bindOne r).thin.select ρ) x = r.term.evalIn M t (r.thin.select (x, ρ)) := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> rfl


theorem bindPair_soundIn (M : ElgotModel L) {Z} (t : Thin Δ Z)
    (r : Thinned (Command.onInputs L Δ) (A :: B :: Γ₁)) (ρ : Env M.ValBase Γ₁)
    (x : Val M.ValBase A) (y : Val M.ValBase B) :
    (bindPair r).term.evalIn M t ((bindPair r).thin.select ρ) (x,y) =
      r.term.evalIn M t (r.thin.select (x, y, ρ)) := by
  obtain ⟨_, i, d⟩ := r
  cases i with | keep i | skip i => cases i <;> rfl

theorem bindFst_soundIn (M : ElgotModel L) {Z} (t : Thin Δ Z)
    (r : Thinned (Command.onInputs L Δ) (A :: Γ₁)) (ρ : Env M.ValBase Γ₁)
    (x : Val M.ValBase A) (y : Val M.ValBase B) :
    (bindFst r).term.evalIn M t ((bindFst r).thin.select ρ) (x,y) =
      r.term.evalIn M t (r.thin.select (x, ρ)) := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> rfl

theorem bindSnd_soundIn (M : ElgotModel L) {Z} (t : Thin Δ Z)
    (r : Thinned (Command.onInputs L Δ) (B :: Γ₁)) (ρ : Env M.ValBase Γ₁)
    (x : Val M.ValBase A) (y : Val M.ValBase B) :
    (bindSnd r).term.evalIn M t ((bindSnd r).thin.select ρ) (x,y) =
      r.term.evalIn M t (r.thin.select (y, ρ)) := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> rfl


theorem bindOne_sound (M : ElgotModel L) (r : Thinned (Command.onInputs L Δ) (A :: Γ₁)) (ρ : Env M.ValBase Γ₁)
    (x : Val M.ValBase A) :
    (bindOne r).term.eval M ((bindOne r).thin.select ρ) x = r.term.eval M (r.thin.select (x, ρ)) := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> rfl

theorem bindPair_sound (M : ElgotModel L) (r : Thinned (Command.onInputs L Δ) (A :: B :: Γ₁))
    (ρ : Env M.ValBase Γ₁) (x : Val M.ValBase A) (y : Val M.ValBase B) :
    (bindPair r).term.eval M ((bindPair r).thin.select ρ) (x,y) =
      r.term.eval M (r.thin.select (x,y,ρ)) := bindPair_soundIn M _ _ _ _ _

def Consumer.twice (k : Consumer L A Γ₁ (A :: Δ)) : Consumer L A Γ₁ (A :: Δ) :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Γ₁)) k) (.left (Cover.diag Γ₁))
    (.right (Cover.diag Δ)) k)

mutual
  theorem hsubK_soundIn (M : LawfulElgotModel L) : {A : Ty L.Base} → {Γ Γ₁ Δ Z : Ctx L.Base} → (j : Thin Δ Z) →
      (k : Consumer L A Γ Δ) → (s : HSub L Γ Γ₁) → (ρ : Env M.ValBase Γ₁) → (x : Val M.ValBase A) →
      M.Rel (k.evalIn M.toElgotModel j (s.env M.toModel ρ) x)
        ((hsubK k s).term.evalIn M.toElgotModel j ((hsubK k s).thin.select ρ) x)
    | _, _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, _, .covar, ⟨_, _, .nil, _, _⟩, _, _ => M.refl _
    | A, _, _, _, _, j, .muTilde d, s, ρ, x => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.muTilde d) (s.env M.toModel ρ) x)
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only
        rw [bindOne_soundIn]
        have := hsubC_soundIn M j d (s.lift A) (x, ρ)
        rw [HSub.envLift] at this
        exact this
    | _, _, _, _, _, j, .drop d, s, ρ, x => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.drop d) (s.env M.toModel ρ) x)
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · exact hsubC_soundIn M j d s ρ
    | _, _, _, _, _, j, .caseSum l w u r, s, ρ, x => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun z => M.Rel (Consumer.evalIn M.toElgotModel j (.caseSum l w u r) (s.env M.toModel ρ) x)
        (z.term.evalIn M.toElgotModel j (z.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only [together, Consumer.evalIn]
        rw [Thin.selectCoprod]
        cases x with
        | inl x =>
          have ha := hsubK_soundIn M (u.thinLeft.comp j) l (s.restrict w.thinLeft) ρ x
          rw [HSub.envRestrict, Cover.selectLeft] at ha
          exact ha
        | inr x =>
          have hb := hsubK_soundIn M (u.thinRight.comp j) r (s.restrict w.thinRight) ρ x
          rw [HSub.envRestrict, Cover.selectRight] at hb
          exact hb
    | .tensor A B, _, _, _, _, j, .splitBoth d, s, ρ, (x, y) => by
      refine HSub.guardRec (P := Consumer.onInputs L (.tensor A B) _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.splitBoth d) (s.env M.toModel ρ) (x, y))
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) (x, y))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only
        rw [bindPair_soundIn]
        have := hsubC_soundIn M j d ((s.lift B).lift A) (x, y, ρ)
        rw [HSub.envLift, HSub.envLift] at this
        exact this
    | .tensor A B, _, _, _, _, j, .splitFst d, s, ρ, (x, y) => by
      refine HSub.guardRec (P := Consumer.onInputs L (.tensor A B) _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.splitFst d) (s.env M.toModel ρ) (x, y))
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) (x, y))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only
        rw [bindFst_soundIn]
        have := hsubC_soundIn M j d (s.lift A) (x, ρ)
        rw [HSub.envLift] at this
        exact this
    | .tensor A B, _, _, _, _, j, .splitSnd d, s, ρ, (x, y) => by
      refine HSub.guardRec (P := Consumer.onInputs L (.tensor A B) _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.splitSnd d) (s.env M.toModel ρ) (x, y))
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) (x, y))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only
        rw [bindSnd_soundIn]
        have := hsubC_soundIn M j d (s.lift B) (y, ρ)
        rw [HSub.envLift] at this
        exact this
    | _, _, _, _, _, j, .loop k, s, ρ, x => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.loop k) (s.env M.toModel ρ) x)
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · exact M.iterCongr (hsubK_soundIn M (.keep j) k s ρ) x

  theorem hsubC_soundIn (M : LawfulElgotModel L) : {Γ Γ₁ Δ Z : Ctx L.Base} → (j : Thin Δ Z) →
      (d : Command L Γ Δ) → (s : HSub L Γ Γ₁) → (ρ : Env M.ValBase Γ₁) →
      M.Rel (d.evalIn M.toElgotModel j (s.env M.toModel ρ))
        ((hsubC d s).term.evalIn M.toElgotModel j ((hsubC d s).thin.select ρ))

    | _, _, _, _, j, .cut p w k, s, ρ => by
      refine HSub.guardRec (P := Command.onInputs L _) (fun r => M.Rel (Command.evalIn M.toElgotModel j (.cut p w k) (s.env M.toModel ρ))
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only [together, Command.evalIn]
        have ha := hsubP_sound M.toModel p (s.restrict w.thinLeft) ρ
        rw [HSub.envRestrict, Cover.selectLeft] at ha
        rw [Thin.selectCoprod, ha]
        have hb := hsubK_soundIn M j k (s.restrict w.thinRight) ρ
        rw [HSub.envRestrict, Cover.selectRight] at hb
        exact hb _
    | _, _, _, _, j, .join d w u k, s, ρ => by
      refine HSub.guardRec (P := Command.onInputs L _) (fun r => M.Rel (Command.evalIn M.toElgotModel j (.join d w u k) (s.env M.toModel ρ))
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only [together, Command.evalIn]
        have ha := hsubC_soundIn M (.keep (u.thinLeft.comp j)) d (s.restrict w.thinLeft) ρ
        rw [HSub.envRestrict, Cover.selectLeft] at ha
        have hb := hsubK_soundIn M (u.thinRight.comp j) k (s.restrict w.thinRight) ρ
        rw [HSub.envRestrict, Cover.selectRight] at hb
        rw [Thin.selectCoprod]
        exact M.bindCongr ha fun z => by cases z with
          | inl a => exact hb a
          | inr _ => exact M.refl _
    | _, _, _, _, j, .perform op p w k, s, ρ => by
      refine HSub.guardRec (P := Command.onInputs L _) (fun r => M.Rel (Command.evalIn M.toElgotModel j (.perform op p w k) (s.env M.toModel ρ))
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only [together, Command.evalIn]
        have ha := hsubP_sound M.toModel p (s.restrict w.thinLeft) ρ
        rw [HSub.envRestrict, Cover.selectLeft] at ha
        rw [Thin.selectCoprod, ha]
        have hb := hsubK_soundIn M j k (s.restrict w.thinRight) ρ
        rw [HSub.envRestrict, Cover.selectRight] at hb
        exact M.effOpCongr op _ hb
end

section
variable (effects loops : Bool)

theorem hsubK_sound (M : LawfulElgotModel L) (k : Consumer L A Γ Δ) (s : HSub L Γ Γ₁)
    (ρ : Env M.ValBase Γ₁) (x : Val M.ValBase A) :
    M.Rel (k.eval M.toElgotModel (s.env M.toModel ρ) x)
      ((hsubK k s).term.eval M.toElgotModel ((hsubK k s).thin.select ρ) x) :=
  hsubK_soundIn M (.id _) k s ρ x

theorem hsubC_sound (M : LawfulElgotModel L) (d : Command L Γ Δ) (s : HSub L Γ Γ₁) (ρ : Env M.ValBase Γ₁) :
    M.Rel (d.eval M.toElgotModel (s.env M.toModel ρ))
      ((hsubC d s).term.eval M.toElgotModel ((hsubC d s).thin.select ρ)) :=
  hsubC_soundIn M (.id _) d s ρ

private theorem bindOne_permits (r : Thinned (Command.onInputs L Δ) (A :: Γ₁))
    (h : r.term.permits effects loops) : (bindOne r).term.permits effects loops := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> exact h


private theorem bindPair_permits (r : Thinned (Command.onInputs L Δ) (A :: B :: Γ₁))
    (h : r.term.permits effects loops) :
    (bindPair (A := A) (B := B) r).term.permits effects loops := by
  obtain ⟨_, i, d⟩ := r
  cases i with | keep i | skip i => cases i <;> exact h

private theorem bindFst_permits (r : Thinned (Command.onInputs L Δ) (A :: Γ₁))
    (h : r.term.permits effects loops) :
    (bindFst (A := A) (B := B) r).term.permits effects loops := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> exact h

private theorem bindSnd_permits (r : Thinned (Command.onInputs L Δ) (B :: Γ₁))
    (h : r.term.permits effects loops) :
    (bindSnd (A := A) (B := B) r).term.permits effects loops := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> exact h


mutual
  /-- Substituting pure producers preserves every policy on effects and back edges. -/
  theorem hsubK_permits : {A : Ty L.Base} → {Γ Γ₁ Δ : Ctx L.Base} →
      (k : Consumer L A Γ Δ) → (s : HSub L Γ Γ₁) → k.permits effects loops →
      (hsubK k s).term.permits effects loops
    | _, _, _, _, .absurd, ⟨_, _, .nil, _, _⟩, h
    | _, _, _, _, .covar, ⟨_, _, .nil, _, _⟩, h => h
    | A, _, _, _, .muTilde d, s, h => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact bindOne_permits effects loops _ (hsubC_permits d (s.lift A) h)
    | _, _, _, _, .drop d, s, h => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact hsubC_permits d s h
    | .tensor A B, _, _, _, .splitBoth d, s, h => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact bindPair_permits (A := A) (B := B) effects loops _ (hsubC_permits d ((s.lift _).lift _) h)
    | .tensor A B, _, _, _, .splitFst d, s, h => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact bindFst_permits (A := A) (B := B) effects loops _ (hsubC_permits d (s.lift _) h)
    | .tensor A B, _, _, _, .splitSnd d, s, h => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact bindSnd_permits (A := A) (B := B) effects loops _ (hsubC_permits d (s.lift _) h)
    | _, _, _, _, .loop k, s, h => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      have keep := hsubK_permits k s
      cases loops
      · exact h
      · exact keep h

    | _, _, _, _, .caseSum l w _ r, s, h => by
      refine HSub.guardRec (P := Consumer.onInputs L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact And.intro (hsubK_permits l (s.restrict w.thinLeft) h.1)
        (hsubK_permits r (s.restrict w.thinRight) h.2)

  theorem hsubC_permits : {Γ Γ₁ Δ : Ctx L.Base} →
      (d : Command L Γ Δ) → (s : HSub L Γ Γ₁) → d.permits effects loops →
      (hsubC d s).term.permits effects loops
    | _, _, _, .cut _ w k, s, h => by
      refine HSub.guardRec (P := Command.onInputs L _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact hsubK_permits k (s.restrict w.thinRight) h
    | _, _, _, .join d w _ k, s, h => by
      refine HSub.guardRec (P := Command.onInputs L _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact And.intro (hsubC_permits d (s.restrict w.thinLeft) h.1)
        (hsubK_permits k (s.restrict w.thinRight) h.2)

    | _, _, _, .perform _ _ w k, s, h => by
      refine HSub.guardRec (P := Command.onInputs L _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      have keep := hsubK_permits k (s.restrict w.thinRight)
      cases effects
      · exact h
      · exact keep h
end
end

private theorem mergePassive {S : Type u} {F : S → Type v} {X : List S} (x : All F X) :
    (Split.allRight X).flip.merge x (⟨⟩ : All F []) = x :=
  (mergeNil (Split.allRight X).flip rfl x ⟨⟩).symm

theorem HSub.envOfCut (M : Model L) (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ) (ρ : Env M.ValBase Θ) :
    (ofCut p w).env M ρ = (p.eval M (w.split ρ).1, (w.split ρ).2) := by
  dsimp only [ofCut, env, Sep.merge, read]
  rw [mergePassive, Cover.selectLeft, Cover.selectRight]

private theorem readPrefix (M : Model L) {P : Ctx L.Base} (x : Env M.ValBase Γ)
    (y : Env M.ValBase P) :
    (prependActive Γ P).merge x y = All.append y x := by
  induction P with
  | nil => exact mergePassive x
  | cons _ _ ih => exact congrArg (y.1, ·) (ih y.2)

theorem HSub.envOfPair (M : Model L) {Ξ P : Ctx L.Base} (p : Producer L A Γ)
    (v : Cover Γ Γ₁ Θ) (q : Producer L B Γ₁) (w : Cover Θ Ξ Γ₂) (mask : Thin P [A,B])
    (ρ : Env M.ValBase Γ₂) :
    (ofPair p v q w mask).env M ρ =
      All.append (mask.select (p.eval M (v.split (w.split ρ).1).1,
        q.eval M (v.split (w.split ρ).1).2, ⟨⟩)) (w.split ρ).2 := by
  dsimp only [env, ofPair]
  rw [readPrefix M, readSelect]
  dsimp only [read]
  rw [Thin.selectComp, Thin.selectComp, Cover.selectLeft, Cover.selectLeft, Cover.selectRight, Cover.selectRight]

/-- Reify the first substitution as a cut, keeping the producer shared. -/
theorem Command.anfPeel (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ)
    (body : Command L (A :: Γ₁) Δ) (ρ : Env M.ValBase Θ) :
    let d := hsubC body (.ofCut p w)
    M.Rel (d.term.eval M.toElgotModel (d.thin.select ρ))
      ((Command.cut p w (.muTilde body)).eval M.toElgotModel ρ) := by
  have h := hsubC_sound M body (.ofCut p w) ρ
  rw [HSub.envOfCut] at h
  exact M.symm h

/-- Count active primitive replacements once per use, skipping passive subtrees. -/
def Producer.substCost : {A : Ty L.Base} → {Γ Γ₁ : Ctx L.Base} →
    Producer L A Γ → HSub L Γ Γ₁ → Nat
  | _, _, _, .var, s => s.var.term.primCount
  | _, _, _, .unit, _ => 0
  | _, _, _, .inl p, s | _, _, _, .inr p, s | _, _, _, .prim _ p, s =>
    match s.passive? with
    | some _ => 0
    | none => p.substCost s
  | _, _, _, .pair p w q, s =>
    match s.passive? with
    | some _ => 0
    | none => p.substCost (s.restrict w.thinLeft) + q.substCost (s.restrict w.thinRight)

theorem Producer.primCountSubst : {A : Ty L.Base} → {Γ Γ₁ : Ctx L.Base} →
    (p : Producer L A Γ) → (s : HSub L Γ Γ₁) →
    (hsubP p s).term.primCount = p.primCount + p.substCost s
  | _, _, _, .var, ⟨_, _, .left .nil, _, _⟩ => rfl
  | _, _, _, .var, ⟨_, _, .right .nil, _, i⟩ => (Nat.zero_add i.1.term.primCount).symm
  | _, _, _, .unit, ⟨_, _, .nil, _, _⟩ => rfl
  | _, _, _, .inl p, s | _, _, _, .inr p, s => by
    dsimp only [hsubP, HSub.guard, substCost]
    cases s.passive? with
    | some => rfl
    | none => exact p.primCountSubst s
  | _, _, _, .prim _ p, s => by
    dsimp only [hsubP, HSub.guard, substCost]
    cases s.passive? with
    | some => rfl
    | none => exact (congrArg (· + 1) (p.primCountSubst s)).trans (Nat.add_right_comm _ _ _)
  | _, _, _, .pair p w q, s => by
    dsimp only [hsubP, HSub.guard, substCost]
    cases s.passive? with
    | some => rfl
    | none =>
      dsimp only [together, primCount]
      rw [p.primCountSubst, q.primCountSubst, Nat.add_assoc,
        Nat.add_left_comm (p.substCost _), ← Nat.add_assoc]

/-! ## Reducing a principal cut without copying primitive trees -/

private def letCut (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ) (body : Command L (A :: Γ₁) Δ) :
    Thinned (Command.onInputs L Δ) Θ :=
  match p.isVal with
  | true => hsubC body (.ofCut p w)
  | false => .full (.cut p w (.muTilde body))

private def splitBothCut (p : Producer L A Γ) (v : Cover Γ Γ₁ Θ) (q : Producer L B Γ₁)
    {Ξ : Ctx L.Base} (w : Cover Θ Ξ Γ₂) (body : Command L (A :: B :: Ξ) Δ) :
    Thinned (Command.onInputs L Δ) Γ₂ :=
  match p.isVal && q.isVal with
  | true => hsubC body (.ofPair p v q w (.keep (.keep .nil)))
  | false => .full (.cut (.pair p v q) w (.splitBoth body))
private def splitFstCut (p : Producer L A Γ) (v : Cover Γ Γ₁ Θ) (q : Producer L B Γ₁)
    {Ξ : Ctx L.Base} (w : Cover Θ Ξ Γ₂) (body : Command L (A :: Ξ) Δ) :
    Thinned (Command.onInputs L Δ) Γ₂ :=
  match p.isVal with
  | true => hsubC body (.ofPair p v q w (.keep (.skip .nil)))
  | false => .full (.cut (.pair p v q) w (.splitFst body))
private def splitSndCut (p : Producer L A Γ) (v : Cover Γ Γ₁ Θ) (q : Producer L B Γ₁)
    {Ξ : Ctx L.Base} (w : Cover Θ Ξ Γ₂) (body : Command L (B :: Ξ) Δ) :
    Thinned (Command.onInputs L Δ) Γ₂ :=
  match q.isVal with
  | true => hsubC body (.ofPair p v q w (.skip (.keep .nil)))
  | false => .full (.cut (.pair p v q) w (.splitSnd body))

/-- A known injection retains the payload and just the inputs of its arm.
Overlaps with the payload remain live through the new cover. -/
private def selectArm {Ξ : Ctx L.Base} (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ)
    (i : Thin Ξ Γ₁) (k : Consumer L A Ξ Δ) : Thinned (Command.onInputs L Δ) Θ :=
  let u := w.thinR i
  ⟨u.1, u.2.1, .cut p u.2.2 k⟩

set_option backward.match.sparseCases false in
/-- A principal reduction can release occurrences. The thinning records
where the remaining inputs came from, including at asymmetric cases. -/
def Command.principal (d : Command L Γ Δ) : BiThinned (Command L) Γ Δ :=
  match d with

  | .join _ _ _ _ => .full d
  | .perform _ _ _ _ => .full d
  | .cut p w k =>
    match k with
    | .absurd => .full d
    | .covar => .full d
    | .loop _ => .full d
    | .muTilde body => .ofInputs (letCut p w body)
    | .drop body => ⟨_, w.thinRight, _, .id _, body⟩
    | .caseSum l v u r =>
      match p with
      | .var => .full d
      | .inl x => let a := selectArm x w v.thinLeft l; ⟨_, a.thin, _, u.thinLeft, a.term⟩
      | .inr y => let a := selectArm y w v.thinRight r; ⟨_, a.thin, _, u.thinRight, a.term⟩
      | .prim _ _ => .full d
    | .splitBoth body =>
      match p with
      | .var => .full d
      | .pair x v y => .ofInputs (splitBothCut x v y w body)
      | .prim _ _ => .full d
    | .splitFst body =>
      match p with
      | .var => .full d
      | .pair x v y => .ofInputs (splitFstCut x v y w body)
      | .prim _ _ => .full d
    | .splitSnd body =>
      match p with
      | .var => .full d
      | .pair x v y => .ofInputs (splitSndCut x v y w body)
      | .prim _ _ => .full d

private theorem letSound (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ)
    (body : Command L (A :: Γ₁) Δ) (ρ : Env M.ValBase Θ) :
    let d := letCut p w body
    M.Rel ((Command.cut p w (.muTilde body)).eval M.toElgotModel ρ)
      (d.term.eval M.toElgotModel (d.thin.select ρ)) := by
  unfold letCut
  cases p.isVal
  · dsimp only [Thinned.full]
    rw [Thin.selectId]
    exact M.refl _
  · exact M.symm (Command.anfPeel M p w body ρ)

private theorem tensorBothSound (M : LawfulElgotModel L) {Ξ : Ctx L.Base} (p : Producer L A Γ)
    (w : Cover Γ Γ₁ Θ) (q : Producer L B Γ₁) (z : Cover Θ Ξ Γ₂)
    (body : Command L (A :: B :: Ξ) Δ) (ρ : Env M.ValBase Γ₂) :
    let d := splitBothCut p w q z body
    M.Rel ((Command.cut (.pair p w q) z (.splitBoth body)).eval M.toElgotModel ρ)
      (d.term.eval M.toElgotModel (d.thin.select ρ)) := by
  unfold splitBothCut
  cases p.isVal && q.isVal
  · dsimp only [Thinned.full]
    rw [Thin.selectId]
    exact M.refl _
  · have h := hsubC_sound M body (.ofPair p w q z (.keep (.keep .nil))) ρ
    exact M.trans (M.ofEq (congrArg (body.eval M.toElgotModel) (HSub.envOfPair M.toModel p w q z (.keep (.keep .nil)) ρ).symm)) h

private theorem tensorFstSound (M : LawfulElgotModel L) {Ξ : Ctx L.Base} (p : Producer L A Γ)
    (w : Cover Γ Γ₁ Θ) (q : Producer L B Γ₁) (z : Cover Θ Ξ Γ₂)
    (body : Command L (A :: Ξ) Δ) (ρ : Env M.ValBase Γ₂) :
    let d := splitFstCut p w q z body
    M.Rel ((Command.cut (.pair p w q) z (.splitFst body)).eval M.toElgotModel ρ)
      (d.term.eval M.toElgotModel (d.thin.select ρ)) := by
  unfold splitFstCut
  cases p.isVal
  · dsimp only [Thinned.full]
    rw [Thin.selectId]
    exact M.refl _
  · have h := hsubC_sound M body (.ofPair p w q z (.keep (.skip .nil))) ρ
    exact M.trans (M.ofEq (congrArg (body.eval M.toElgotModel) (HSub.envOfPair M.toModel p w q z (.keep (.skip .nil)) ρ).symm)) h

private theorem tensorSndSound (M : LawfulElgotModel L) {Ξ : Ctx L.Base} (p : Producer L A Γ)
    (w : Cover Γ Γ₁ Θ) (q : Producer L B Γ₁) (z : Cover Θ Ξ Γ₂)
    (body : Command L (B :: Ξ) Δ) (ρ : Env M.ValBase Γ₂) :
    let d := splitSndCut p w q z body
    M.Rel ((Command.cut (.pair p w q) z (.splitSnd body)).eval M.toElgotModel ρ)
      (d.term.eval M.toElgotModel (d.thin.select ρ)) := by
  unfold splitSndCut
  cases q.isVal
  · dsimp only [Thinned.full]
    rw [Thin.selectId]
    exact M.refl _
  · have h := hsubC_sound M body (.ofPair p w q z (.skip (.keep .nil))) ρ
    exact M.trans (M.ofEq (congrArg (body.eval M.toElgotModel) (HSub.envOfPair M.toModel p w q z (.skip (.keep .nil)) ρ).symm)) h

/-- Principal reduction introduces neither requests nor back edges. In particular
the residual of a straight command can be executed by the same pure evaluator. -/
theorem Command.principalPermits (d : Command L Γ Δ) {effects loops : Bool}
    (h : d.permits effects loops) : d.principal.term.permits effects loops := by
  cases d with
  | join | perform => exact h
  | cut p w k =>
    cases k with
    | loop | absurd | covar | drop => exact h
    | muTilde body =>
      dsimp only [principal, letCut]
      cases p.isVal
      · exact h
      · exact hsubC_permits effects loops body (.ofCut p w) h
    | splitBoth body =>
      cases p with
      | var | prim => exact h
      | pair x v y =>
        change (splitBothCut x v y w body).term.permits effects loops
        unfold splitBothCut
        cases x.isVal && y.isVal
        · exact h
        · exact hsubC_permits effects loops body (.ofPair x v y w (.keep (.keep .nil))) h
    | splitFst body =>
      cases p with
      | var | prim => exact h
      | pair x v y =>
        change (splitFstCut x v y w body).term.permits effects loops
        unfold splitFstCut
        cases x.isVal
        · exact h
        · exact hsubC_permits effects loops body (.ofPair x v y w (.keep (.skip .nil))) h
    | splitSnd body =>
      cases p with
      | var | prim => exact h
      | pair x v y =>
        change (splitSndCut x v y w body).term.permits effects loops
        unfold splitSndCut
        cases y.isVal
        · exact h
        · exact hsubC_permits effects loops body (.ofPair x v y w (.skip (.keep .nil))) h

    | caseSum l _ v r =>
      cases p with
      | var | prim => exact h
      | inl => exact h.1
      | inr => exact h.2

/-- Dropping the result releases precisely the producer-only inputs. -/
theorem Command.cutDrop (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ)
    (d : Command L Γ₁ Δ) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut p w (.drop d)).eval M.toElgotModel ρ)
      (d.eval M.toElgotModel (w.thinRight.select ρ)) := by
  rw [w.selectRight]
  exact M.refl _

private theorem selectEval {Ξ : Ctx L.Base} (M : ElgotModel L) {Z} (t : Thin Δ Z)
    (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ) (i : Thin Ξ Γ₁) (k : Consumer L A Ξ Δ)
    (ρ : Env M.ValBase Θ) :
    let u := selectArm p w i k
    u.term.evalIn M t (u.thin.select ρ) =
      k.evalIn M t (i.select (w.split ρ).2) (p.eval M.toModel (w.split ρ).1) :=
  congrArg (fun r : Env M.ValBase Γ × Env M.ValBase Ξ => k.evalIn M t r.2 (p.eval M.toModel r.1))
    (w.selectThinR i ρ)

theorem Command.principalSound (M : LawfulElgotModel L) (d : Command L Γ Δ) (ρ : Env M.ValBase Γ) :
    M.Rel (d.eval M.toElgotModel ρ) (d.principal.term.evalIn M.toElgotModel d.principal.thinΔ (d.principal.thinΓ.select ρ)) := by
  cases d with
  | join | perform =>
    dsimp only [principal, BiThinned.full]
    rw [Thin.selectId]
    exact M.refl _
  | cut p w k =>
    cases k with
    | drop d => exact Command.cutDrop M p w d ρ
    | muTilde d => exact letSound M p w d ρ
    | loop | absurd | covar =>
      dsimp only [principal, BiThinned.full]
      rw [Thin.selectId]
      exact M.refl _
    | splitBoth d =>
      cases p with
      | var | prim =>
        dsimp only [principal, BiThinned.full]
        rw [Thin.selectId]
        exact M.refl _
      | pair x v y => exact tensorBothSound M x v y w d ρ
    | splitFst d =>
      cases p with
      | var | prim =>
        dsimp only [principal, BiThinned.full]
        rw [Thin.selectId]
        exact M.refl _
      | pair x v y => exact tensorFstSound M x v y w d ρ
    | splitSnd d =>
      cases p with
      | var | prim =>
        dsimp only [principal, BiThinned.full]
        rw [Thin.selectId]
        exact M.refl _
      | pair x v y => exact tensorSndSound M x v y w d ρ

    | caseSum l v u r =>
      cases p with
      | var | prim =>
        dsimp only [principal, BiThinned.full]
        rw [Thin.selectId]
        exact M.refl _
      | inl x =>
        have e := selectEval M.toElgotModel u.thinLeft x w v.thinLeft l ρ
        rw [Cover.selectLeft] at e
        dsimp only [Command.eval, Command.evalIn, Consumer.evalIn, Sum.elim]
        rw [Thin.compId]
        exact M.ofEq e.symm
      | inr y =>
        have e := selectEval M.toElgotModel u.thinRight y w v.thinRight r ρ
        rw [Cover.selectRight] at e
        dsimp only [Command.eval, Command.evalIn, Consumer.evalIn, Sum.elim]
        rw [Thin.compId u.thinRight]
        exact M.ofEq e.symm

/-! ## Verification at a pure cut -/

abbrev valueInteraction {Base : Type s} (V : Base → Type v) (A : Ty Base)
    (Γ : Ctx Base) : Container where
  Shape := Env V Γ
  Pos _ := Val V A

abbrev interaction {Base : Type s} (V : Base → Type v) (Γ Δ : Ctx Base) : Container where
  Shape := Env V Γ
  Pos _ := ExitVal V Δ

section
variable (V : L.Base → Type v) (ops : PureOp L V)

/-- Reuse dependent evidence at the same admission when both fillings
return the very same exit and payload. Reconstruction supplies purity and
acyclicity of the original filling. Other fillings are unrestricted. -/
def Command.refill {X : Type x} {K : X → Command L Γ Δ} {d : Command L Γ Δ}
    (hd : d.isStraight)
    (S : Container.DepPoly.{_, _, a, b} (interaction V Γ Δ))
    (f : Hole.Factor K d) (replacement : X) (hr : (K replacement).isStraight)
    (same : ∀ ρ : Env V Γ, S.Pre ρ → (K f.original).runPure V ops (f.rebuild.symm ▸ hd) ρ =
      (K replacement).runPure V ops hr ρ)
    (good : Container.Evidence S (d.runPure V ops hd)) :
    Container.Evidence S ((K replacement).runPure V ops hr) := by
  obtain ⟨original, rfl⟩ := f
  exact fun ρ h => Eq.rec (motive := fun z _ => S.Post ρ h z) (good ρ h) (same ρ h)

def Consumer.lens (k : Consumer L A Γ₁ Δ) (hk : k.isStraight) (w : Cover Γ Γ₁ Θ) :
    Container.Hom (interaction V Θ Δ) (valueInteraction V A Γ) where
  shape ρ := (w.split ρ).1
  position ρ := k.runPure V ops hk (w.split ρ).2

theorem Consumer.runCut (k : Consumer L A Γ₁ Δ) (hk : k.isStraight) (w : Cover Γ Γ₁ Θ)
    (p : Producer L A Γ) :
    (k.lens V ops hk w).run (p.evalVal V ops) =
      (Command.cut p w k).runPure V ops hk := rfl

abbrev Consumer.Accepts (k : Consumer L A Γ₁ Δ) (hk : k.isStraight) (w : Cover Γ Γ₁ Θ)
    (P : Container.DepPoly.{_, _, i, j} (valueInteraction V A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction V Θ Δ)) :=
  (k.lens V ops hk w).Lift S P

/-- Each extension supplies the same cover to the verification and the cut.
The admission can depend on the ambient inputs but not on a future reply. -/
def Producer.verifyCut (p : Producer L A Γ) :
    PRSA.DWand (fun Θ (s : (Producer L A ∗ (fun Γ₁ => Consumer L A Γ₁ Δ)) Θ) =>
      (hk : s.qx.isStraight) →
      {P : Container.DepPoly.{_, _, i, j} (valueInteraction V A s.left)} →
      {S : Container.DepPoly.{_, _, a, b} (interaction V Θ Δ)} →
      Container.Evidence P (s.px.evalVal V ops) →
      s.qx.Accepts V ops hk s.sep P S →
      Container.Evidence S ((cut s).runPure V ops hk)) p :=
  fun {_ _} _ _ _ {_ _} good accept ρ h => (accept ρ h).eval good

end

variable {E : Ctx L.Base}

section Renaming
variable (M : LawfulElgotModel L) {Z : Ctx L.Base}

private theorem resumeThin (j : Thin E Z)
    {x : M.Comp (ExitVal M.ValBase (A :: E))} {y : M.Comp (ExitVal M.ValBase (A :: Z))}
    {k : Val M.ValBase A → M.Comp (ExitVal M.ValBase E)}
    {l : Val M.ValBase A → M.Comp (ExitVal M.ValBase Z)}
    (h : M.Rel y (M.bind x (fun z => M.ret ((Thin.keep j).injectExit z))))
    (next : ∀ v, M.Rel (l v) (M.bind (k v) (fun z => M.ret (j.injectExit z)))) :
    M.Rel (resume M.toModel y l) (M.bind (resume M.toModel x k) (fun z => M.ret (j.injectExit z))) := by
  unfold resume
  refine M.trans (M.bindCongr h (fun _ => M.refl _)) (M.trans (M.bindAssoc _ _ _)
    (M.trans ?_ (M.symm (M.bindAssoc _ _ _))))
  apply M.bindCongr (M.refl _)
  intro z
  refine M.trans (M.retBind _ _) ?_
  cases z with
  | inl a => exact next a
  | inr => exact M.symm (M.retBind _ _)

/- Threading an injection to the leaves agrees with mapping the final exit.
No extra binds or value adapters occur in the syntax. -/
mutual
  theorem Consumer.evalComp :
      {A : Ty L.Base} → {Γ Δ E Z : Ctx L.Base} → (k : Consumer L A Γ Δ) → (i : Thin Δ E) →
      (j : Thin E Z) → (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.evalIn M.toElgotModel (i.comp j) ρ x)
        (M.bind (k.evalIn M.toElgotModel i ρ x) (fun z => M.ret (j.injectExit z)))
    | _, _, _, _, _, .absurd, _, _, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, i, j, _, x => by
      dsimp only [Consumer.evalIn]
      rw [Thin.injectExitComp]
      exact M.symm (M.retBind _ _)
    | _, _, _, _, _, .muTilde d, i, j, ρ, x => d.evalComp i j (x,ρ)
    | _, _, _, _, _, .drop d, i, j, ρ, _ => d.evalComp i j ρ
    | _, _, _, _, _, .splitBoth d, i, j, ρ, x => d.evalComp i j (x.1, x.2, ρ)
    | _, _, _, _, _, .splitFst d, i, j, ρ, x => d.evalComp i j (x.1, ρ)
    | _, _, _, _, _, .splitSnd d, i, j, ρ, x => d.evalComp i j (x.2, ρ)
    | _, _, _, _, _, .loop k, i, j, ρ, x => by
      refine M.trans (M.iterCongr ?_ _)
        (M.symm (M.iterNatural (k.evalIn M.toElgotModel (.keep i) ρ) _ _))
      intro a
      refine M.trans (k.evalComp (.keep i) (.keep j) ρ a) (M.bindCongr (M.refl _) ?_)
      intro z
      cases z with
      | inl _ => exact M.refl _
      | inr _ => exact M.symm (M.retBind _ _)
    | _, _, _, _, _, .caseSum l w u r, i, j, ρ, x => by
      dsimp only [Consumer.evalIn]
      rw [← Thin.compAssoc, ← Thin.compAssoc u.thinRight]
      cases x with
      | inl a => exact l.evalComp (u.thinLeft.comp i) j (w.split ρ).1 a
      | inr b => exact r.evalComp (u.thinRight.comp i) j (w.split ρ).2 b

  theorem Command.evalComp :
      {Γ Δ E Z : Ctx L.Base} → (d : Command L Γ Δ) → (i : Thin Δ E) →
      (j : Thin E Z) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.evalIn M.toElgotModel (i.comp j) ρ)
        (M.bind (d.evalIn M.toElgotModel i ρ) (fun z => M.ret (j.injectExit z)))

    | _, _, _, _, .cut p w k, i, j, ρ => k.evalComp i j (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, _, _, .join d w u k, i, j, ρ => by
      dsimp only [Command.evalIn]
      rw [← Thin.compAssoc, ← Thin.compAssoc u.thinRight]
      exact resumeThin M j (d.evalComp (.keep (u.thinLeft.comp i)) (.keep j) (w.split ρ).1)
        (k.evalComp (u.thinRight.comp i) j (w.split ρ).2)
    | _, _, _, _, .perform op p w k, i, j, ρ =>
      M.trans (M.effOpCongr op (p.eval M.toModel (w.split ρ).1) (k.evalComp i j (w.split ρ).2))
        (M.symm (M.effOpBind op _ _ _))
end

theorem Command.evalThin (d : Command L Γ Δ) (i : Thin Δ E) (ρ : Env M.ValBase Γ) :
    M.Rel (d.evalIn M.toElgotModel i ρ)
      (M.bind (d.eval M.toElgotModel ρ) (fun z => M.ret (i.injectExit z))) := by
  have h := d.evalComp M (.id _) i ρ
  rw [Thin.idComp] at h
  exact h

theorem Consumer.evalThin (k : Consumer L A Γ Δ) (i : Thin Δ E) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (k.evalIn M.toElgotModel i ρ x)
      (M.bind (k.eval M.toElgotModel ρ x) (fun z => M.ret (i.injectExit z))) := by
  have h := k.evalComp M (.id _) i ρ x
  rw [Thin.idComp] at h
  exact h

end Renaming

section Tighten
variable {F : Ctx L.Base}

/-- Tighten a handler binding. A lost head removes the binder and all
handler-only support, without scanning either subterm. -/
def rejoin (u : Cover Δ E F) (w : Cover Γ Γ₁ Θ) (k : Consumer L A Γ₁ E)
    (y : BiThinned (Command L) Γ (A :: Δ)) : BiThinned (Command L) Θ F :=
  go y.thinΔ y.thinΓ y.term
where
  go : {I J : Ctx L.Base} → Thin I (A :: Δ) → Thin J Γ → Command L J I → BiThinned (Command L) Θ F
  | _, _, .skip t, g, d => ⟨_, g.comp w.thinLeft, _, t.comp u.thinLeft, d⟩
  | _, _, .keep t, g, d =>
    let a := w.thinL g
    let b := u.thinL t
    ⟨_, a.2.1, _, b.2.1, .join d a.2.2 b.2.2 k⟩

/-- Without a back edge the body takes the initial value exactly once. -/
def reloop : BiThinned (Consumer L A) Γ (A :: Δ) → BiThinned (Consumer L A) Γ Δ
  | ⟨_, g, _, .skip t, k⟩ => ⟨_, g, _, t, k⟩
  | ⟨_, g, _, .keep t, k⟩ => ⟨_, g, _, t, .loop k⟩

variable (M : LawfulElgotModel.{s,p,e,v,c} L)

theorem Command.agreesIn {d : Command L Γ Δ} {y : BiThinned (Command L) Γ Δ}
    (h : ∀ ρ, M.Rel (d.eval M.toElgotModel ρ)
      (y.term.evalIn M.toElgotModel y.thinΔ (y.thinΓ.select ρ))) (t : Thin Δ E) (ρ : Env M.ValBase Γ) :
    M.Rel (d.evalIn M.toElgotModel t ρ) (y.term.evalIn M.toElgotModel (y.thinΔ.comp t) (y.thinΓ.select ρ)) :=
  M.trans (d.evalThin M t ρ) (M.trans (M.bindCongr (h ρ) fun _ => M.refl _)
    (M.symm (y.term.evalComp M y.thinΔ t _)))

theorem Consumer.agreesIn {k : Consumer L A Γ Δ} {y : BiThinned (Consumer L A) Γ Δ}
    (h : ∀ ρ x, M.Rel (k.eval M.toElgotModel ρ x)
      (y.term.evalIn M.toElgotModel y.thinΔ (y.thinΓ.select ρ) x))
    (t : Thin Δ E) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (k.evalIn M.toElgotModel t ρ x) (y.term.evalIn M.toElgotModel (y.thinΔ.comp t) (y.thinΓ.select ρ) x) :=
  M.trans (k.evalThin M t ρ x) (M.trans (M.bindCongr (h ρ x) fun _ => M.refl _)
    (M.symm (y.term.evalComp M y.thinΔ t _ x)))

private theorem skipResume {x : M.Comp (ExitVal M.ValBase (A :: Δ))}
    {y : M.Comp (ExitVal M.ValBase Δ)}
    (k : Val M.ValBase A → M.Comp (ExitVal M.ValBase Δ))
    (h : M.Rel x (M.bind y (fun z => M.ret (Sum.inr z)))) : M.Rel (resume M.toModel x k) y := by
  refine M.trans (M.bindCongr h (fun _ => M.refl _)) (M.trans (M.bindAssoc _ _ _)
    (M.trans (M.bindCongr (M.refl _) ?_) (M.bindRet _)))
  intro a
  exact M.retBind _ _

theorem rejoin_sound {d : Command L Γ (A :: Δ)}
    (u : Cover Δ E F) (w : Cover Γ Γ₁ Θ) (k : Consumer L A Γ₁ E)
    (y : BiThinned (Command L) Γ (A :: Δ))
    (h : ∀ ρ, M.Rel (d.eval M.toElgotModel ρ)
      (y.term.evalIn M.toElgotModel y.thinΔ (y.thinΓ.select ρ))) (ρ : Env M.ValBase Θ) :
    let a := rejoin u w k y
    M.Rel ((Command.join d w u k).eval M.toElgotModel ρ)
      (a.term.evalIn M.toElgotModel a.thinΔ (a.thinΓ.select ρ)) := by
  have eq := Command.agreesIn M (d := d) (y := y) h (.keep u.thinLeft) (w.split ρ).1
  obtain ⟨_, g, _, t, x⟩ := y
  cases t with
  | keep i =>
    simp only [rejoin, rejoin.go, Command.eval, Command.evalIn]
    rw [Cover.selectThinL]
    simp only [Cover.thinL, Thin.compId, Thin.coprodLeft, Thin.coprodRight]
    exact resumeCongr M.toLawfulModel eq (fun _ => M.refl _)
  | skip i =>
    simp only [rejoin, rejoin.go,Command.eval,Command.evalIn]
    rw [Thin.selectComp,Cover.selectLeft,Thin.compId]
    apply skipResume M
    refine M.trans eq ?_
    have e := x.evalComp M (i.comp u.thinLeft) (Thin.skip (x := A) (.id _)) (g.select (w.split ρ).1)
    rw [Thin.comp,Thin.compId] at e
    refine M.trans e (M.bindCongr (M.refl _) ?_)
    intro z
    dsimp only [Thin.injectExit]
    rw [Thin.injectExitId]
    exact M.refl _

theorem reloop_sound {k : Consumer L A Γ (A :: Δ)}
    (y : BiThinned (Consumer L A) Γ (A :: Δ))
    (h : ∀ ρ x, M.Rel (k.eval M.toElgotModel ρ x)
      (y.term.evalIn M.toElgotModel y.thinΔ (y.thinΓ.select ρ) x)) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    let a := reloop y
    M.Rel ((Consumer.loop k).eval M.toElgotModel ρ x)
      (a.term.evalIn M.toElgotModel a.thinΔ (a.thinΓ.select ρ) x) := by
  obtain ⟨_, g, _, t, z⟩ := y
  cases t with
  | keep i => exact M.iterCongr (h _) _
  | skip i =>
    refine M.trans (M.iterFix _ _) (skipResume M _ (M.trans (h _ _) ?_))
    have e := z.evalComp M i (Thin.skip (x := A) (.id _)) (g.select ρ) x
    rw [Thin.comp, Thin.compId] at e
    refine M.trans e (M.bindCongr (M.refl _) ?_)
    intro z
    dsimp only [Thin.injectExit]
    rw [Thin.injectExitId]
    exact M.refl _

end Tighten

section Reduction
variable {F : Ctx L.Base}

private def recase (u : Cover Δ E F) (w : Cover Γ Γ₁ Θ)
    (l : BiThinned (Consumer L A) Γ Δ) (r : BiThinned (Consumer L B) Γ₁ E) :
    BiThinned (Consumer L (.sum A B)) Θ F :=
  let t := (l.thinΔ.comp u.thinLeft).coprod (r.thinΔ.comp u.thinRight)
  let g := (l.thinΓ.comp w.thinLeft).coprod (r.thinΓ.comp w.thinRight)
  ⟨_, g.2.1, _, t.2.1, .caseSum l.term g.2.2 t.2.2 r.term⟩

set_option backward.match.sparseCases false in
private def Consumer.isLoop (k : Consumer L A Γ Δ) : Bool :=
  match k with
  | .loop _ => true
  | _ => false

private def recut (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ)
    (r : BiThinned (Consumer L A) Γ₁ Δ) : BiThinned (Command L) Θ Δ :=
  let a := w.thinR r.thinΓ
  ⟨_, a.2.1, _, r.thinΔ, .cut p a.2.2 r.term⟩

mutual
  /-- Reduce at the principal cut under control binders. If one step removes
  the last occurrence of a bound exit, erase the binding on the way out. -/
  def Command.reduce : {Γ Δ : Ctx L.Base} → Command L Γ Δ → BiThinned (Command L) Γ Δ
    | _, _, .cut p w k =>
      if k.isLoop then recut p w k.reduce else (Command.cut p w k).principal
    | _, _, .perform op p w k => .full (.perform op p w k)
    | _, _, .join d w u k => rejoin u w k d.reduce

  def Consumer.reduce : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
      Consumer L A Γ Δ → BiThinned (Consumer L A) Γ Δ
    | _, _, _, .covar => .full .covar
    | _, _, _, .absurd => .full .absurd
    | _, _, _, .muTilde d =>
      let t := d.reduce
      let a := bindOne t.inputs
      ⟨_, a.thin, _, t.thinΔ, a.term⟩
    | _, _, _, .drop d =>
      let t := d.reduce
      ⟨_, t.thinΓ, _, t.thinΔ, .drop t.term⟩
    | _, _, _, .splitBoth d =>
      let t := d.reduce
      let a := bindPair t.inputs
      ⟨_, a.thin, _, t.thinΔ, a.term⟩
    | _, _, _, .splitFst d =>
      let t := d.reduce
      let a := bindFst t.inputs
      ⟨_, a.thin, _, t.thinΔ, a.term⟩
    | _, _, _, .splitSnd d =>
      let t := d.reduce
      let a := bindSnd t.inputs
      ⟨_, a.thin, _, t.thinΔ, a.term⟩
    | _, _, _, .loop k => reloop k.reduce

    | _, _, _, .caseSum l w u r => recase u w l.reduce r.reduce
end

variable {effects loops : Bool}
private theorem permitsRejoin (u : Cover Δ E F) (w : Cover Γ Γ₁ Θ) (k : Consumer L A Γ₁ E)
    (y : BiThinned (Command L) Γ (A :: Δ)) (h : y.term.permits effects loops)
    (next : k.permits effects loops) : (rejoin u w k y).term.permits effects loops := by
  obtain ⟨_, g, _, i, d⟩ := y
  cases i with
  | skip => exact h
  | keep => exact ⟨h,next⟩

private theorem permitsReloop (y : BiThinned (Consumer L A) Γ (A :: Δ)) (h : y.term.permits effects true) :
    (reloop y).term.permits effects true := by
  obtain ⟨_, g, _, i, k⟩ := y
  cases i <;> exact h

mutual
  theorem Command.reducePermits : {Γ Δ : Ctx L.Base} → (d : Command L Γ Δ) →
      d.permits effects loops → d.reduce.term.permits effects loops
    | _, _, .cut p w k, h => by
      have ih := k.reducePermits h
      rw [Command.reduce]
      cases k.isLoop
      · exact (Command.cut p w k).principalPermits h
      · exact ih
    | _, _, .perform .., h => h
    | _, _, .join d w u k, h => permitsRejoin u w k _ (d.reducePermits h.1) h.2

  theorem Consumer.reducePermits : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → (k : Consumer L A Γ Δ) →
      k.permits effects loops → k.reduce.term.permits effects loops
    | _, _, _, .absurd, h | _, _, _, .covar, h => h
    | _, _, _, .muTilde d, h => bindOne_permits effects loops _ (d.reducePermits h)
    | _, _, _, .drop d, h => d.reducePermits h
    | .tensor A B, _, _, .splitBoth d, h => bindPair_permits (A := A) (B := B) effects loops _ (d.reducePermits h)
    | .tensor A B, _, _, .splitFst d, h => bindFst_permits (A := A) (B := B) effects loops _ (d.reducePermits h)
    | .tensor A B, _, _, .splitSnd d, h => bindSnd_permits (A := A) (B := B) effects loops _ (d.reducePermits h)
    | _, _, _, .loop k, h => by
      have ih := k.reducePermits
      cases loops
      · exact h.elim
      · exact permitsReloop k.reduce (ih h)
    | _, _, _, .caseSum l _ _ r, h => ⟨l.reducePermits h.1,r.reducePermits h.2⟩
end

variable (M : LawfulElgotModel L)
mutual
  theorem Command.reduceSound : {Γ Δ : Ctx L.Base} → (d : Command L Γ Δ) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.eval M.toElgotModel ρ)
        (d.reduce.term.evalIn M.toElgotModel d.reduce.thinΔ (d.reduce.thinΓ.select ρ))
    | _, _, .cut p w k, ρ => by
      rw [Command.reduce]
      cases k.isLoop
      · exact (Command.cut p w k).principalSound M ρ
      · rw [if_pos rfl]
        dsimp only [recut, Command.eval, Command.evalIn]
        rw [Cover.selectThinR]
        exact k.reduceSound _ _
    | _, _, .perform .., ρ => by
      dsimp only [Command.reduce,BiThinned.full]
      rw [Thin.selectId]
      exact M.refl _
    | _, _, .join d w u k, ρ => rejoin_sound M u w k d.reduce d.reduceSound ρ

  theorem Consumer.reduceSound : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → (k : Consumer L A Γ Δ) →
      (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.eval M.toElgotModel ρ x)
        (k.reduce.term.evalIn M.toElgotModel k.reduce.thinΔ (k.reduce.thinΓ.select ρ) x)
    | _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, .covar, _, _ => M.refl _
    | _, _, _, .muTilde d, ρ, x => by
      dsimp only [Consumer.reduce]
      rw [bindOne_soundIn]
      exact d.reduceSound (x,ρ)
    | _, _, _, .drop d, ρ, _ => d.reduceSound ρ
    | _, _, _, .splitBoth d, ρ, ⟨x,y⟩ => by
      dsimp only [Consumer.reduce]
      rw [bindPair_soundIn]
      exact d.reduceSound _
    | _, _, _, .splitFst d, ρ, ⟨x,y⟩ => by
      dsimp only [Consumer.reduce]
      rw [bindFst_soundIn]
      exact d.reduceSound _
    | _, _, _, .splitSnd d, ρ, ⟨x,y⟩ => by
      dsimp only [Consumer.reduce]
      rw [bindSnd_soundIn]
      exact d.reduceSound _
    | _, _, _, .loop k, ρ, x => reloop_sound M k.reduce k.reduceSound ρ x

    | _, _, _, .caseSum l w u r, ρ, x => by
      dsimp only [Consumer.reduce,recase, Consumer.eval,Consumer.evalIn]
      rw [Thin.selectCoprod,Thin.selectComp,Thin.selectComp,Cover.selectLeft,Cover.selectRight,
        Thin.coprodLeft,Thin.coprodRight,Thin.compId,Thin.compId]
      cases x with
      | inl a => exact Consumer.agreesIn M (k := l) (y := l.reduce) l.reduceSound _ _ a
      | inr b => exact Consumer.agreesIn M (k := r) (y := r.reduce) r.reduceSound _ _ b
end
end Reduction

/-! ## Payload adapters and contraction

A route has no unused destinations. The head sends a transformed value to
one occurrence. Its cover merges that destination with the rest of the
route. Order-preserving weakening is just a thinning. -/

inductive Route (L : Sig.{s,p,e}) : Ctx L.Base → Ctx L.Base → Type (max s p) where
  | nil : Route L [] []
  | cons {A B Δ E F} : Producer L B [A] → Cover [B] E F → Route L Δ E → Route L (A :: Δ) F

namespace Route

def lift (r : Route L Δ E) (A : Ty L.Base) : Route L (A :: Δ) (A :: E) :=
  .cons .var (.left (Cover.allRight E)) r

def identity : (Δ : Ctx L.Base) → Route L Δ Δ
  | [] => .nil
  | A :: Δ => (identity Δ).lift A

def send (M : Model L) : {Δ E : Ctx L.Base} → Route L Δ E → ExitVal M.ValBase Δ → ExitVal M.ValBase E
  | _, _, .nil, z => z
  | _, _, .cons p w _, .inl x => w.thinLeft.injectExit (.inl (p.eval M (x,⟨⟩)))
  | _, _, .cons _ w r, .inr z => w.thinRight.injectExit (r.send M z)

theorem sendThere (M : Model L) (r : Route L Δ E) (A : Ty L.Base) (z : ExitVal M.ValBase Δ) :
    (r.lift A).send M (.inr z) = Sum.inr (r.send M z) := by
  dsimp only [lift,send,Cover.thinRight,Thin.injectExit]
  rw [Cover.thinAllRight, Thin.injectExitId]

theorem sendId (M : Model L) (z : ExitVal M.ValBase Δ) :
    (identity Δ).send M z = z := by
  induction Δ with
  | nil => rfl
  | cons A Δ ih => cases z with
    | inl => rfl
    | inr z => exact (sendThere M _ A z).trans (congrArg Sum.inr (ih z))

/-- Inverse image of a source cover. Overlap may be introduced by
contraction even when the sources are separate. -/
structure Parts (L : Sig) (X Y E : Ctx L.Base) where
  {left right : Ctx L.Base}
  l : Route L X left
  w : Cover left right E
  r : Route L Y right

def divide : {X Y Δ E : Ctx L.Base} → Cover X Y Δ → Route L Δ E → Parts L X Y E
  | _, _, _, _, .nil, .nil => ⟨.nil,.nil,.nil⟩
  | _, _, _, _, .left w, .cons p c r =>
    let a := divide w r
    let b := c.assocLeft a.w
    ⟨.cons p b.2.1 a.l,b.2.2,a.r⟩
  | _, _, _, _, .right w, .cons p c r =>
    let a := divide w r
    let b := c.swapOuter a.w
    ⟨a.l,b.2.1,.cons p b.2.2 a.r⟩
  | _, _, _, _, .both w, .cons p c r =>
    let a := divide w r
    let b := Cover.distribute c a.w
    ⟨.cons p b.2.2.1 a.l,b.2.2.2.2,.cons p b.2.2.2.1 a.r⟩

private theorem glue (M : Model L) {X Y Z}
    {i : Thin X Y} {j : Thin Y Z} {k : Thin X Z} (eq : i.comp j = k) (z : ExitVal M.ValBase X) :
    j.injectExit (i.injectExit z) = k.injectExit z := by
  rw [← Thin.injectExitComp, eq]

private theorem glueTail (M : Model L) {X Y Z W} {i : Thin X Y} {j : Thin Y Z} {k : Thin X W}
    {l : Thin W Z} (eq : i.comp j = k.comp l)
    {x : ExitVal M.ValBase X} {y : ExitVal M.ValBase W} (e : k.injectExit x = y) :
    j.injectExit (i.injectExit x) = l.injectExit y := by
  rw [← Thin.injectExitComp, eq, Thin.injectExitComp, e]

theorem divideSend (M : Model L) : {X Y Δ E : Ctx L.Base} → (w : Cover X Y Δ) → (r : Route L Δ E) →
    let a := divide w r
    (∀ x, a.w.thinLeft.injectExit (a.l.send M x) = r.send M (w.thinLeft.injectExit x)) ∧
    (∀ y, a.w.thinRight.injectExit (a.r.send M y) = r.send M (w.thinRight.injectExit y))
  | _, _, _, _, .nil, .nil => ⟨fun _ => rfl,fun _ => rfl⟩
  | _, _, _, _, .left w, .cons p c r => by
    obtain ⟨u,v,z⟩ := Cover.thinAssocLeft c (divide w r).w
    obtain ⟨l,h⟩ := divideSend M w r
    constructor
    · rintro (x|x)
      · exact glue M u (.inl (p.eval M (x,⟨⟩)))
      · exact glueTail M v (l x)
    · intro y
      exact (congrArg (fun t => Thin.injectExit t ((divide w r).r.send M y)) z).trans
        ((Thin.injectExitComp _ _ _).trans (congrArg c.thinRight.injectExit (h y)))
  | _, _, _, _, .right w, .cons p c r => by
    obtain ⟨u,v,z⟩ := Cover.thinSwap c (divide w r).w
    obtain ⟨l,h⟩ := divideSend M w r
    constructor
    · intro x
      exact (congrArg (fun t => Thin.injectExit t ((divide w r).l.send M x)) v).trans
        ((Thin.injectExitComp _ _ _).trans (congrArg c.thinRight.injectExit (l x)))
    · rintro (y|y)
      · exact glue M u (.inl (p.eval M (y,⟨⟩)))
      · exact glueTail M z (h y)
  | _, _, _, _, .both w, .cons p c r => by
    obtain ⟨u,v,z,b⟩ := Cover.thinDistribute c (divide w r).w
    obtain ⟨l,h⟩ := divideSend M w r
    constructor
    · rintro (x|x)
      · exact glue M u (.inl (p.eval M (x,⟨⟩)))
      · exact glueTail M v (l x)
    · rintro (y|y)
      · exact glue M z (.inl (p.eval M (y,⟨⟩)))
      · exact glueTail M b (h y)

set_option backward.match.sparseCases false in
def leaf : {E : Ctx L.Base} → Route L [A] E → Consumer L A [] E
  | _, .cons .var (.left .nil) .nil => .covar
  | _, .cons p (.left .nil) .nil => .muTilde (.cut p (.left .nil) .covar)

theorem leafEval (M : ElgotModel L) {E} (r : Route L [A] E) (x : Val M.ValBase A) :
    r.leaf.eval M ⟨⟩ x = M.ret (r.send M.toModel (.inl x)) := by
  cases r with
  | cons p w r => cases r; cases w with
    | left w => cases w; cases p <;> rfl

end Route

mutual
  def Consumer.route : {A : Ty L.Base} → {Γ Δ E : Ctx L.Base} →
      Consumer L A Γ Δ → Route L Δ E → Consumer L A Γ E
    | _, _, _, _, .absurd, .nil => .absurd
    | _, _, _, _, .covar, r => r.leaf
    | _, _, _, _, .muTilde d, r => .muTilde (d.route r)
    | _, _, _, _, .drop d, r => .drop (d.route r)
    | _, _, _, _, .caseSum l w u h, r =>
      let a := r.divide u
      .caseSum (l.route a.l) w a.w (h.route a.r)
    | _, _, _, _, .loop k, r => .loop (k.route (r.lift _))
    | _, _, _, _, .splitBoth d, r => .splitBoth (d.route r)
    | _, _, _, _, .splitFst d, r => .splitFst (d.route r)
    | _, _, _, _, .splitSnd d, r => .splitSnd (d.route r)

  def Command.route : {Γ Δ E : Ctx L.Base} → Command L Γ Δ → Route L Δ E → Command L Γ E
    | _, _, _, .cut p w c, r => .cut p w (c.route r)
    | _, _, _, .join d w u c, r =>
      let a := r.divide u
      .join (d.route (a.l.lift _)) w a.w (c.route a.r)
    | _, _, _, .perform op p w c, r => .perform op p w (c.route r)
end

open Route (sendThere)

private theorem transportRoute (M : LawfulElgotModel L) {U W : Ctx L.Base}
    (r : Route L Δ E) (u : Route L U W) (i : Thin U Δ) (j : Thin W E)
    {x : M.Comp (ExitVal M.ValBase U)} {y : M.Comp (ExitVal M.ValBase W)}
    {x' : M.Comp (ExitVal M.ValBase Δ)} {y' : M.Comp (ExitVal M.ValBase E)}
    (sq : ∀ z, j.injectExit (u.send M.toModel z) = r.send M.toModel (i.injectExit z))
    (h : M.Rel y (M.bind x (fun z => M.ret (u.send M.toModel z))))
    (hx : M.Rel x' (M.bind x (fun z => M.ret (i.injectExit z))))
    (hy : M.Rel y' (M.bind y (fun z => M.ret (j.injectExit z)))) :
    M.Rel y' (M.bind x' (fun z => M.ret (r.send M.toModel z))) := by
  refine M.trans hy (M.trans (M.bindCongr h fun _ => M.refl _) (M.trans (M.bindAssoc _ _ _) ?_))
  refine M.trans ?_ (M.symm (M.trans (M.bindCongr hx fun _ => M.refl _) (M.bindAssoc _ _ _)))
  apply M.bindCongr (M.refl _)
  intro z
  exact M.trans (M.retBind _ _) (M.trans (M.ofEq (congrArg M.ret (sq z))) (M.symm (M.retBind _ _)))

private theorem resumeRoute (M : LawfulElgotModel L) (r : Route L Δ E)
    {x : M.Comp (ExitVal M.ValBase (A :: Δ))} {y : M.Comp (ExitVal M.ValBase (A :: E))}
    {k : Val M.ValBase A → M.Comp (ExitVal M.ValBase Δ)}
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
  theorem Consumer.evalRoute (M : LawfulElgotModel L) : {A : Ty L.Base} → {Γ Δ E : Ctx L.Base} →
      (k : Consumer L A Γ Δ) → (r : Route L Δ E) → (ρ : Env M.ValBase Γ) →
      (x : Val M.ValBase A) → M.Rel ((k.route r).eval M.toElgotModel ρ x)
        (M.bind (k.eval M.toElgotModel ρ x) (fun z => M.ret (r.send M.toModel z)))
    | _, _, _, _, .absurd, .nil, _, x => PEmpty.elim x
    | _, _, _, _, .covar, r, ⟨⟩, x =>
      M.trans (M.ofEq (r.leafEval M.toElgotModel x)) (M.symm (M.retBind _ _))
    | _, _, _, _, .muTilde d, r, ρ, x => d.evalRoute M r ⟨x, ρ⟩
    | _, _, _, _, .drop d, r, ρ, _ => d.evalRoute M r ρ
    | _, _, _, _, .caseSum l w u h, r, ρ, x => by
      dsimp only [Consumer.route, Consumer.eval, Consumer.evalIn]
      simp only [Thin.compId]
      have sq := Route.divideSend M.toModel u r
      cases x with
      | inl a => exact transportRoute M r _ _ _ sq.1 (l.evalRoute M _ _ a) (l.evalThin M _ _ a) (Consumer.evalThin M _ _ _ a)
      | inr b => exact transportRoute M r _ _ _ sq.2 (h.evalRoute M _ _ b) (h.evalThin M _ _ b) (Consumer.evalThin M _ _ _ b)
    | _, _, _, _, .splitBoth d, r, ρ, x => d.evalRoute M r (x.1, x.2, ρ)
    | _, _, _, _, .splitFst d, r, ρ, x => d.evalRoute M r (x.1, ρ)
    | _, _, _, _, .splitSnd d, r, ρ, x => d.evalRoute M r (x.2, ρ)
    | _, _, _, _, .loop k, r, ρ, x => by
      refine M.trans (M.iterCongr ?_ _) (M.symm (M.iterNatural (k.eval M.toElgotModel ρ) _ _))
      intro a
      refine M.trans (k.evalRoute M (r.lift _) ρ a) (M.bindCongr (M.refl _) ?_)
      intro z
      cases z with
      | inl _ => exact M.refl _
      | inr x =>
        rw [sendThere]
        exact M.symm (M.retBind _ _)

  theorem Command.evalRoute (M : LawfulElgotModel L) : {Γ Δ E : Ctx L.Base} →
      (d : Command L Γ Δ) → (r : Route L Δ E) → (ρ : Env M.ValBase Γ) →
      M.Rel ((d.route r).eval M.toElgotModel ρ)
        (M.bind (d.eval M.toElgotModel ρ) (fun z => M.ret (r.send M.toModel z)))

    | _, _, _, .cut p w k, r, ρ =>
      let e := w.split ρ
      k.evalRoute M r e.2 (p.eval M.toModel e.1)
    | _, _, _, .join d w u k, r, ρ => by
      dsimp only [Command.route, Command.eval, Command.evalIn]
      simp only [Thin.compId]
      have sq := Route.divideSend M.toModel u r
      apply resumeRoute M
      · refine transportRoute M _ _ _ _ ?_ (d.evalRoute M _ _) (d.evalThin M _ _) (Command.evalThin M _ _ _)
        rintro (_|z)
        · rfl
        · dsimp only [Thin.injectExit]
          rw [sendThere,sendThere]
          exact congrArg Sum.inr (sq.1 z)
      · intro a
        exact transportRoute M r _ _ _ sq.2 (k.evalRoute M _ _ a) (k.evalThin M _ _ a) (Consumer.evalThin M _ _ _ a)
    | _, _, _, .perform op p w k, r, ρ =>
      let e := w.split ρ
      M.trans (M.effOpCongr op (p.eval M.toModel e.1) (k.evalRoute M r e.2))
        (M.symm (M.effOpBind op _ _ _))
end

/-! ## Exact exchange
Push an input permutation through the covers, retaining both subterms' full
supports. On exits, each pick routes exactly one occurrence without an adapter. -/
section Exchange
variable {Ω : Ctx L.Base}

private theorem pushInputs {S : Type s} {F : S → Type v} {X Y U W : List S}
    (i : Perm U W) (w : Cover X Y W) (ρ : All F U) :
    let a := Bag.push i.inv w
    let y := a.w.split ρ
    (a.px.apply y.1, a.py.apply y.2) = w.split (i.apply ρ) := by
  have h := Bag.push_sound i.inv w (i.apply ρ)
  dsimp only at h
  rw [Perm.apply_inv_left] at h
  exact h

set_option backward.match.sparseCases false in
def Producer.permute : {A : Ty L.Base} → {Γ Θ : Ctx L.Base} →
    Producer L A Γ → Perm Θ Γ → Producer L A Θ
  | _, _, _, .var, .cons .here .nil => .var
  | _, _, _, .var, .cons (.there _) t => nomatch t
  | _, _, _, .unit, .nil => .unit
  | _, _, _, .inl p, i => .inl (p.permute i)
  | _, _, _, .inr p, i => .inr (p.permute i)
  | _, _, _, .prim f p, i => .prim f (p.permute i)
  | _, _, _, .pair p w q, i =>
    let a := Bag.push i.inv w
    .pair (p.permute a.px) a.w (q.permute a.py)

set_option backward.match.sparseCases false in
theorem Producer.evalPermute (M : Model L) : {A : Ty L.Base} → {Γ Θ : Ctx L.Base} →
    (p : Producer L A Γ) → (i : Perm Θ Γ) → (ρ : Env M.ValBase Θ) →
    (p.permute i).eval M ρ = p.eval M (i.apply ρ)
  | _, _, _, .var, .cons .here .nil, _ => rfl
  | _, _, _, .var, .cons (.there _) t, _ => nomatch t
  | _, _, _, .unit, .nil, _ => rfl
  | _, _, _, .inl p, i, ρ => congrArg Sum.inl (p.evalPermute M i ρ)
  | _, _, _, .inr p, i, ρ => congrArg Sum.inr (p.evalPermute M i ρ)
  | _, _, _, .prim f p, i, ρ => congrArg (M.pureOp f) (p.evalPermute M i ρ)
  | _, _, _, .pair p w q, i, ρ => by
    dsimp only [Producer.permute, Producer.eval, Producer.evalVal]
    rw [← pushInputs i w ρ]
    exact Prod.ext (p.evalPermute M _ _) (q.evalPermute M _ _)

mutual
  def Consumer.permuteInputs : {A : Ty L.Base} → {Γ Δ Θ : Ctx L.Base} →
      Consumer L A Γ Δ → Perm Θ Γ → Consumer L A Θ Δ
    | _, _, _, _, .absurd, .nil => .absurd
    | _, _, _, _, .covar, .nil => .covar
    | _, _, _, _, .muTilde d, i => .muTilde (d.permuteInputs i.skip)
    | _, _, _, _, .drop d, i => .drop (d.permuteInputs i)
    | _, _, _, _, .caseSum l w u r, i =>
      let a := Bag.push i.inv w
      .caseSum (l.permuteInputs a.px) a.w u (r.permuteInputs a.py)
    | _, _, _, _, .splitBoth d, i => .splitBoth (d.permuteInputs i.skip.skip)
    | _, _, _, _, .splitFst d, i => .splitFst (d.permuteInputs i.skip)
    | _, _, _, _, .splitSnd d, i => .splitSnd (d.permuteInputs i.skip)
    | _, _, _, _, .loop k, i => .loop (k.permuteInputs i)

  def Command.permuteInputs : {Γ Δ Θ : Ctx L.Base} →
      Command L Γ Δ → Perm Θ Γ → Command L Θ Δ
    | _, _, _, .cut p w k, i =>
      let a := Bag.push i.inv w
      .cut (p.permute a.px) a.w (k.permuteInputs a.py)
    | _, _, _, .perform op p w k, i =>
      let a := Bag.push i.inv w
      .perform op (p.permute a.px) a.w (k.permuteInputs a.py)
    | _, _, _, .join d w u k, i =>
      let a := Bag.push i.inv w
      .join (d.permuteInputs a.px) a.w u (k.permuteInputs a.py)
end

mutual
  theorem Consumer.evalPermuteInputs (M : LawfulElgotModel L) :
      {A : Ty L.Base} → {Γ Δ Θ Ω : Ctx L.Base} → (k : Consumer L A Γ Δ) → (t : Thin Δ Ω) →
      (i : Perm Θ Γ) → (ρ : Env M.ValBase Θ) → (x : Val M.ValBase A) →
      M.Rel ((k.permuteInputs i).evalIn M.toElgotModel t ρ x)
        (k.evalIn M.toElgotModel t (i.apply ρ) x)
    | _, _, _, _, _, .absurd, _, .nil, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, .nil, _, _ => M.refl _
    | _, _, _, _, _, .muTilde d, t, i, ρ, x => d.evalPermuteInputs M t i.skip (x, ρ)
    | _, _, _, _, _, .drop d, t, i, ρ, _ => d.evalPermuteInputs M t i ρ
    | _, _, _, _, _, .splitBoth d, t, i, ρ, x => d.evalPermuteInputs M t i.skip.skip (x.1, x.2, ρ)
    | _, _, _, _, _, .splitFst d, t, i, ρ, x => d.evalPermuteInputs M t i.skip (x.1, ρ)
    | _, _, _, _, _, .splitSnd d, t, i, ρ, x => d.evalPermuteInputs M t i.skip (x.2, ρ)
    | _, _, _, _, _, .loop k, t, i, ρ, x => M.iterCongr (k.evalPermuteInputs M (.keep t) i ρ) x
    | _, _, _, _, _, .caseSum l w u r, t, i, ρ, x => by
      dsimp only [Consumer.permuteInputs, Consumer.evalIn]
      rw [← pushInputs i w ρ]
      cases x with
      | inl a => exact l.evalPermuteInputs M _ _ _ a
      | inr b => exact r.evalPermuteInputs M _ _ _ b

  theorem Command.evalPermuteInputs (M : LawfulElgotModel L) :
      {Γ Δ Θ Ω : Ctx L.Base} → (d : Command L Γ Δ) → (t : Thin Δ Ω) →
      (i : Perm Θ Γ) → (ρ : Env M.ValBase Θ) →
      M.Rel ((d.permuteInputs i).evalIn M.toElgotModel t ρ)
        (d.evalIn M.toElgotModel t (i.apply ρ))
    | _, _, _, _, .cut p w k, t, i, ρ => by
      dsimp only [Command.permuteInputs, Command.evalIn]
      rw [← pushInputs i w ρ, Producer.evalPermute]
      exact k.evalPermuteInputs M _ _ _ _
    | _, _, _, _, .perform op p w k, t, i, ρ => by
      dsimp only [Command.permuteInputs, Command.evalIn]
      rw [← pushInputs i w ρ, Producer.evalPermute]
      exact M.effOpCongr _ _ (k.evalPermuteInputs M _ _ _)
    | _, _, _, _, .join d w u k, t, i, ρ => by
      dsimp only [Command.permuteInputs, Command.evalIn]
      rw [← pushInputs i w ρ]
      exact resumeCongr M.toLawfulModel (d.evalPermuteInputs M _ _ _) (k.evalPermuteInputs M _ _ _)
end

private def pickCover {S : Type s} {x : S} : {X Y : List S} → Pick x X Y → Cover [x] Y X
  | _, _, .here => .left (Cover.allRight _)
  | _, _, .there t => .right (pickCover t)

def Route.ofPerm : {Ω Δ : Ctx L.Base} → Perm Ω Δ → Route L Δ Ω
  | _, _, .nil => .nil
  | _, _, .cons t i => .cons .var (pickCover t) (ofPerm i)

theorem Route.ofPerm_refl (Δ : Ctx L.Base) : ofPerm (L := L) (.refl Δ) = identity Δ := by
  induction Δ with
  | nil => rfl
  | cons a xs ih => exact congrArg (fun r => Route.lift r a) ih

def Consumer.permute (k : Consumer L A Γ Δ) (i : Perm Θ Γ) (j : Perm Ω Δ) : Consumer L A Θ Ω :=
  (k.permuteInputs i).route (.ofPerm j)

def Command.permute (d : Command L Γ Δ) (i : Perm Θ Γ) (j : Perm Ω Δ) : Command L Θ Ω :=
  (d.permuteInputs i).route (.ofPerm j)

theorem Command.evalPermute (M : LawfulElgotModel L) (d : Command L Γ Δ)
    (i : Perm Θ Γ) (j : Perm Ω Δ) (ρ : Env M.ValBase Θ) :
    M.Rel ((d.permute i j).eval M.toElgotModel ρ)
      (M.bind (d.eval M.toElgotModel (i.apply ρ)) (fun z => M.ret ((Route.ofPerm j).send M.toModel z))) :=
  M.trans ((d.permuteInputs i).evalRoute M _ ρ)
    (M.bindCongr (d.evalPermuteInputs M _ i ρ) fun _ => M.refl _)

theorem Consumer.evalPermute (M : LawfulElgotModel L) (k : Consumer L A Γ Δ)
    (i : Perm Θ Γ) (j : Perm Ω Δ) (ρ : Env M.ValBase Θ) (x : Val M.ValBase A) :
    M.Rel ((k.permute i j).eval M.toElgotModel ρ x)
      (M.bind (k.eval M.toElgotModel (i.apply ρ) x) (fun z => M.ret ((Route.ofPerm j).send M.toModel z))) :=
  M.trans ((k.permuteInputs i).evalRoute M _ ρ x)
    (M.bindCongr (k.evalPermuteInputs M _ i ρ x) fun _ => M.refl _)

end Exchange

/-! ## Binding and sharing local exits -/

variable {Ξ : Ctx L.Base}

/-- Remove a cut's empty consumer support from the following cover. -/
def splice {Base : Type s} {X Y Z W : Ctx Base} (w : Cover X [] Y) (z : Cover Y Z W) :
    Cover X Z W :=
  Eq.rec (motive := fun Γ _ => Cover Γ Z W) z (Sep.emptyRightInv w).symm

private theorem splicePartition (M : LawfulElgotModel L) (w : Cover Γ [] Θ) (z : Cover Θ Γ₁ Γ₂) (ρ : Env M.ValBase Γ₂) :
    ((w.split (z.split ρ).1).1, (z.split ρ).2) = (splice w z).split ρ := by
  have h := Sep.splitEmptyRight w (z.split ρ).1
  unfold splice
  generalize Sep.emptyRightInv w = e at *
  cases e
  exact congrArg (fun v => (v, (z.split ρ).2)) h

/-- Resuming at the bound exit feeds the producer directly to the handler. -/
theorem Command.joinBeta (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ [] Θ) (z : Cover Θ Γ₁ Γ₂)
    (k : Consumer L A Γ₁ Δ) (ρ : Env M.ValBase Γ₂) :
    M.Rel ((Command.join (.cut p w .covar) z (.allRight _) k).eval M.toElgotModel ρ)
      ((Command.cut p (splice w z) k).eval M.toElgotModel ρ) := by
  let applyK := fun r : Env M.ValBase Γ × Env M.ValBase Γ₁ => k.eval M.toElgotModel r.2 (p.eval M.toModel r.1)
  have h := congrArg applyK (splicePartition M w z ρ)
  dsimp only [Command.eval, Command.evalIn, Consumer.evalIn]
  rw [Cover.thinAllRight, Thin.idComp]
  exact M.trans (M.retBind _ _) (M.ofEq h)

/-- A bypassed handler is eliminated even if it has private inputs. -/
theorem Command.joinBypass (M : LawfulElgotModel L) (d : Command L Γ Δ)
    (z : Cover Γ Γ₁ Γ₂) (k : Consumer L A Γ₁ Δ) (ρ : Env M.ValBase Γ₂) :
    M.Rel (resume M.toModel (d.evalIn M.toElgotModel (.skip (.id Δ)) (z.split ρ).1)
        (k.eval M.toElgotModel (z.split ρ).2))
      (d.eval M.toElgotModel (z.thinLeft.select ρ)) := by
  rw [z.selectLeft]
  unfold resume
  refine M.trans (M.bindCongr (d.evalThin M _ _) (fun _ => M.refl _))
    (M.trans (M.bindAssoc _ _ _) (M.trans (M.bindCongr (M.refl _) ?_) (M.bindRet _)))
  intro a
  refine M.trans (M.retBind _ _) ?_
  dsimp only [Thin.injectExit,Sum.elim]
  rw [Thin.injectExitId]
  exact M.refl _

/-- Bind the head exit of a consumer, retaining the inputs of both handlers. -/
def Consumer.follow (k : Consumer L A Γ (B :: Δ)) (w : Cover Γ Γ₁ Θ)
    (h : Consumer L B Γ₁ Δ) : Consumer L A Θ Δ :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Γ)) k) (.left w) (.diag _) h)

theorem Consumer.evalFollow (M : ElgotModel L) (k : Consumer L A Γ (B :: Δ)) (w : Cover Γ Γ₁ Θ)
    (h : Consumer L B Γ₁ Δ) (ρ : Env M.ValBase Θ) (a : Val M.ValBase A) :
    (k.follow w h).eval M ρ a =
      resume M.toModel (k.eval M (w.split ρ).1 a) (h.eval M (w.split ρ).2) := by
  dsimp only [follow, Consumer.eval, Command.eval, Consumer.evalIn,Command.evalIn,Sep.split]
  simp only [Cover.thinDiagL,Cover.thinDiagR,Thin.idComp]
  rw [Cover.splitAllRight]
  rfl

def Consumer.followWith {Δ₁ Δ₂ : Ctx L.Base} (k : Consumer L A Γ (B :: Δ₁))
    (o : Cover Δ₁ Δ₂ Δ) (w : Cover Γ Γ₁ Θ) (h : Consumer L B Γ₁ Δ₂) : Consumer L A Θ Δ :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Γ)) k) (.left w) o h)

private theorem flipLeft (o : Cover Γ Γ₁ Θ) : Cover.thinLeft o.flip = o.thinRight :=
  Thin.extSelect fun ρ => by rw [Cover.selectLeft, Cover.selectRight, Sep.splitFlip]
private theorem flipRight (o : Cover Γ Γ₁ Θ) : Cover.thinRight o.flip = o.thinLeft :=
  Thin.extSelect fun ρ => by rw [Cover.selectRight, Cover.selectLeft, Sep.splitFlip]

/-- Branches that both reach a join. Their other exits and inputs may
overlap independently. -/
structure JoinArms (L : Sig) (A B R : Ty L.Base) (Γ Δ : Ctx L.Base) where
  {Δ₁ Δ₂ U W : Ctx L.Base}
  left : Consumer L A U (R :: Δ₁)
  inputs : Cover U W Γ
  exits : Cover Δ₁ Δ₂ Δ
  right : Consumer L B W (R :: Δ₂)

/-- Distribute a common handler over the actual input and exit supports of each arm. -/
theorem Command.joinCase (M : LawfulElgotModel L) {Ω Ε : Ctx L.Base}
    (p : Producer L (.sum A B) Γ) (w : Cover Γ Γ₁ Θ)
    (arms : JoinArms L A B R Γ₁ Ω) (z : Cover Θ Ξ Γ₂)
    (o : Cover Ω Ε Δ) (k : Consumer L R Ξ Ε) (ρ : Env M.ValBase Γ₂) :
    let a := w.assoc z
    let b := Cover.distribute a.2.2.flip arms.inputs
    let t := Cover.distribute o.flip arms.exits
    M.Rel ((Command.join (.cut p w (.caseSum arms.left arms.inputs (.both arms.exits) arms.right)) z o k).eval M.toElgotModel ρ)
      ((Command.cut p a.2.1 (.caseSum (arms.left.followWith t.2.2.1.flip b.2.2.1.flip k) b.2.2.2.2 t.2.2.2.2
        (arms.right.followWith t.2.2.2.1.flip b.2.2.2.1.flip k))).eval M.toElgotModel ρ) := by
  obtain ⟨l, v, e, r⟩ := arms
  rename_i Δ₁ Δ₂ U W
  let a := w.assoc z
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Γ₁ × Env M.ValBase Ξ =>
    resume M.toModel ((l.caseSum v (.both e) r).evalIn M.toElgotModel (.keep o.thinLeft)
      x.2.1 (p.eval M.toModel x.1)) (k.evalIn M.toElgotModel o.thinRight x.2.2)
  apply M.ofEq
  dsimp only [Command.eval, Command.evalIn]
  simp only [Thin.compId]
  refine Eq.trans (congrArg execute (w.splitAssoc z ρ)) ?_
  have pair := Cover.splitDistribute a.2.2.flip v (a.2.1.split ρ).2
  rw [Sep.splitFlip] at pair
  have h := Cover.thinDistribute o.flip e
  dsimp only at h
  rw [flipLeft,flipRight] at h
  dsimp only [execute, Consumer.evalIn, Cover.thinLeft,Cover.thinRight]
  simp only [Thin.compId,Thin.comp]
  cases p.eval M.toModel (a.2.1.split ρ).1 with
  | inl x =>
    dsimp only [Sum.elim, Consumer.followWith,Consumer.evalIn,Command.evalIn,Sep.split]
    rw [Cover.splitAllRight, Sep.splitFlip,flipLeft,flipRight,h.1,h.2.1]
    exact congrArg (fun pair : Env M.ValBase Ξ × Env M.ValBase U =>
      resume M.toModel (l.evalIn M.toElgotModel (.keep (e.thinLeft.comp o.thinLeft)) pair.2 x)
        (k.evalIn M.toElgotModel o.thinRight pair.1)) (congrArg Prod.fst pair)
  | inr y =>
    dsimp only [Sum.elim, Consumer.followWith,Consumer.evalIn,Command.evalIn,Sep.split]
    rw [Cover.splitAllRight, Sep.splitFlip,flipLeft,flipRight,h.2.2.1,h.2.2.2]
    exact congrArg (fun pair : Env M.ValBase Ξ × Env M.ValBase W =>
      resume M.toModel (r.evalIn M.toElgotModel (.keep (e.thinRight.comp o.thinLeft)) pair.2 y)
        (k.evalIn M.toElgotModel o.thinRight pair.1)) (congrArg Prod.snd pair)

/-- Tag the two exits handled by successive joins. Later exits stay distinct. -/

def Route.pack : Route L (A :: B :: Δ) (.sum A B :: Δ) :=
  .cons (.inl .var) (.both (Cover.allRight Δ))
    (.cons (.inr .var) (.left (Cover.allRight Δ)) (.identity Δ))

/-- Dispatch both local exits. A direct jump to the second one must reach h
even when k never executes. -/
def Consumer.cascade (k : Consumer L A Γ (B :: Δ)) (w : Cover Γ Γ₁ Θ)
    (h : Consumer L B Γ₁ Δ) : Consumer L (.sum A B) Θ Δ :=
  .caseSum (k.follow w h) w.thinRight.cover (.diag _) h

private theorem sendPack (M : Model L) (z : ExitVal M.ValBase Δ) :
    Route.send M (Route.pack (A := A) (B := B)) (.inr (.inr z)) = Sum.inr z := by
  dsimp only [Route.pack,Route.send,Cover.thinRight,Thin.injectExit]
  rw [Route.sendId,Cover.thinAllRight,Thin.injectExitId,Thin.injectExitId]

private theorem cascadeRun (M : LawfulElgotModel L) (k : Consumer L A Γ (B :: Δ))
    (w : Cover Γ Γ₁ Θ) (h : Consumer L B Γ₁ Δ) (ρ : Env M.ValBase Θ)
    (x : M.Comp (ExitVal M.ValBase (A :: B :: Δ)))
    {y : M.Comp (ExitVal M.ValBase (.sum A B :: Δ))}
    (e : M.Rel y (M.bind x (fun z => M.ret (Route.pack.send M.toModel z)))) :
    M.Rel (resume M.toModel (resume M.toModel x (k.eval M.toElgotModel (w.split ρ).1))
        (h.eval M.toElgotModel (w.split ρ).2))
      (resume M.toModel y ((k.cascade w h).eval M.toElgotModel ρ)) := by
  dsimp only [Consumer.cascade, Consumer.eval, Consumer.evalIn]
  rw [Cover.thinDiagL,Cover.thinDiagR]
  repeat rw [Thin.idComp]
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
theorem Command.joinAssoc (M : LawfulElgotModel L) (d : Command L Γ (A :: B :: Δ)) (w : Cover Γ Γ₁ Θ)
    (k : Consumer L A Γ₁ (B :: Δ)) (z : Cover Θ Ξ Γ₂) (h : Consumer L B Ξ Δ) (ρ : Env M.ValBase Γ₂) :
    let a := Cover.overlapping.assoc w z
    M.Rel ((Command.join (.join d w (.diag _) k) z (.diag _) h).eval M.toElgotModel ρ)
      ((Command.join (d.route Route.pack) a.2.1 (.diag _) (k.cascade a.2.2 h)).eval M.toElgotModel ρ) := by
  let a := Cover.overlapping.assoc w z
  let b := a.2.1.split ρ
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Γ₁ × Env M.ValBase Ξ =>
    resume M.toModel (resume M.toModel (d.eval M.toElgotModel x.1) (k.eval M.toElgotModel x.2.1)) (h.eval M.toElgotModel x.2.2)
  dsimp only [Command.eval,Command.evalIn]
  simp only [Cover.thinDiagL,Cover.thinDiagR,Thin.idComp]
  change M.Rel (execute ((w.split (z.split ρ).1).1, (w.split (z.split ρ).1).2,
      (z.split ρ).2)) _
  rw [Sep.splitAssoc w z ρ]
  exact cascadeRun M k a.2.2 h b.2 (d.eval M.toElgotModel b.1) (d.evalRoute M Route.pack b.1)

/-! ## Moving and sharing pure computations -/

section Rewrites

variable {L : Sig.{s,p,e}} {A B C E T : Ty L.Base} {Γ Γ₁ Θ Γ₂ Ξ Δ : Ctx L.Base}
  (M : LawfulElgotModel.{s,p,e,v,c} L)

/-- Expose the outer primitive and its consumer as a join handler. The
producer to its left can now be replaced by a branch with several callers. -/
theorem Command.tailPeel (f : L.Pure A B) (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ)
    (k : Consumer L B Γ₁ Δ) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut (.prim f p) w k).eval M.toElgotModel ρ)
      ((Command.join (.cut p (Cover.allRight Γ).flip .covar) w (.allRight _)
        (.muTilde (.cut (.prim f .var) (.left (Cover.allRight Γ₁)) k))).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval, Command.evalIn, Consumer.eval, Consumer.evalIn, Sep.split]
  rw [Sep.splitFlip, Cover.splitAllRight,Cover.thinAllRight,Thin.idComp]
  apply M.symm
  apply M.trans (M.retBind _ _)
  dsimp only [Sum.elim]
  rw [Cover.splitAllRight]
  exact M.refl _

/-- Exchange the offered value with the first retained input. Routing at
the boundary leaves the body of the consumer untouched. -/
def Consumer.turn (k : Consumer L A (B :: Γ) Δ) : Consumer L B (A :: Γ) Δ :=
  .muTilde (.cut .var (.right (.left (Cover.allRight Γ))) k)

private theorem Consumer.evalTurnIn {F : Ctx L.Base} (N : ElgotModel L) (k : Consumer L A (B :: Γ) Δ)
    (i : Thin Δ F) (ρ : Env N.ValBase Γ) (a : Val N.ValBase A) (b : Val N.ValBase B) :
    k.turn.evalIn N i ⟨a, ρ⟩ b = k.evalIn N i ⟨b, ρ⟩ a := by
  dsimp only [turn, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn, Sep.split]
  rw [Cover.splitAllRight]
  rfl

private theorem Consumer.evalTurn (N : ElgotModel L) (k : Consumer L A (B :: Γ) Δ)
    (ρ : Env N.ValBase Γ) (a : Val N.ValBase A) (b : Val N.ValBase B) :
    k.turn.eval N ⟨a, ρ⟩ b = k.eval N ⟨b, ρ⟩ a := by
  dsimp only [turn, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn, Sep.split]
  rw [Cover.splitAllRight]
  rfl

/-- Compute the first retained input inside the selected alternative. -/
def Consumer.sinkPure (k : Consumer L A (T :: Ξ) Δ) (p : Producer L T Γ)
    (w : Cover Γ Ξ Θ) : Consumer L A Θ Δ :=
  .muTilde (.cut p (.right w) k.turn)

/-- Sink the cut into both uses, distributing its inputs over distinct arm supports. -/
theorem Command.cutCase {U W Δ₁ Δ₂ : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Γ₂)
    (q : Producer L (.sum A B) Γ₁) (z : Cover Γ₁ Ξ Θ)
    (l : Consumer L A (T :: U) Δ₁) (e : Cover Δ₁ Δ₂ Δ) (c : Cover U W Ξ) (r : Consumer L B (T :: W) Δ₂) (ρ : Env M.ValBase Γ₂) :
    let a := w.swapOuter z
    let u := Cover.distribute a.2.2 c
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l (.both c) e r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum (l.sinkPure p u.2.2.1) u.2.2.2.2 e (r.sinkPure p u.2.2.2.1))).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Γ₁ × Env M.ValBase Ξ =>
    (l.caseSum (.both c) e r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  have h := Cover.splitDistribute a.2.2 c b.2
  dsimp only [run, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn, Sep.split]
  cases q.eval M.toModel b.1 with
  | inl x =>
    refine (congrArg (fun y : Env M.ValBase Γ × Env M.ValBase U =>
      l.evalIn M.toElgotModel (e.thinLeft.comp (.id Δ)) (p.eval M.toModel y.1, y.2) x) (congrArg Prod.fst h)).trans ?_
    exact (Consumer.evalTurnIn _ _ _ _ _ _).symm
  | inr y =>
    refine (congrArg (fun x : Env M.ValBase Γ × Env M.ValBase W =>
      r.evalIn M.toElgotModel (e.thinRight.comp (.id Δ)) (p.eval M.toModel x.1, x.2) y) (congrArg Prod.snd h)).trans ?_
    exact (Consumer.evalTurnIn _ _ _ _ _ _).symm

/-- Only the left arm receives the producer. -/
theorem Command.cutCaseLeft {U W Δ₁ Δ₂ : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Γ₂)
    (q : Producer L (.sum A B) Γ₁) (z : Cover Γ₁ Ξ Θ)
    (l : Consumer L A (T :: U) Δ₁) (e : Cover Δ₁ Δ₂ Δ) (c : Cover U W Ξ) (r : Consumer L B W Δ₂) (ρ : Env M.ValBase Γ₂) :
    let a := w.swapOuter z
    let u := a.2.2.assocLeft c
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l (.left c) e r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum (l.sinkPure p u.2.1) u.2.2 e r)).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Γ₁ × Env M.ValBase Ξ =>
    (l.caseSum (.left c) e r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  let step := fun x : Env M.ValBase Γ × Env M.ValBase U × Env M.ValBase W =>
    Sum.elim (l.evalIn M.toElgotModel (e.thinLeft.comp (.id Δ)) (p.eval M.toModel x.1, x.2.1)) (r.evalIn M.toElgotModel (e.thinRight.comp (.id Δ)) x.2.2)
      (q.eval M.toModel b.1)
  refine (congrArg step (a.2.2.splitAssocLeft c b.2)).trans ?_
  dsimp only [step, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn]
  cases q.eval M.toModel b.1 with
  | inl => exact (Consumer.evalTurnIn _ _ _ _ _ _).symm
  | inr => rfl

/-- Only the right arm receives the producer. -/
theorem Command.cutCaseRight {U W Δ₁ Δ₂ : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Γ₂)
    (q : Producer L (.sum A B) Γ₁) (z : Cover Γ₁ Ξ Θ)
    (l : Consumer L A U Δ₁) (e : Cover Δ₁ Δ₂ Δ) (c : Cover U W Ξ) (r : Consumer L B (T :: W) Δ₂) (ρ : Env M.ValBase Γ₂) :
    let a := w.swapOuter z
    let u := a.2.2.swapOuter c
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l (.right c) e r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum l u.2.1 e (r.sinkPure p u.2.2))).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Γ₁ × Env M.ValBase Ξ =>
    (l.caseSum (.right c) e r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  let step := fun x : Env M.ValBase Γ × Env M.ValBase U × Env M.ValBase W =>
    Sum.elim (l.evalIn M.toElgotModel (e.thinLeft.comp (.id Δ)) x.2.1) (r.evalIn M.toElgotModel (e.thinRight.comp (.id Δ)) (p.eval M.toModel x.1, x.2.2))
      (q.eval M.toModel b.1)
  refine (congrArg step (a.2.2.splitSwapOuter c b.2)).trans ?_
  dsimp only [step, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn]
  cases q.eval M.toModel b.1 with
  | inl => rfl
  | inr => exact (Consumer.evalTurnIn _ _ _ _ _ _).symm

/-- Exchange two independent discriminants. Each of the four consumers
still receives its branch payloads in the original order. -/
theorem Command.caseComm (p : Producer L (.sum A B) Γ) (w : Cover Γ Θ Γ₂)
    (q : Producer L (.sum C E) Γ₁) (z : Cover Γ₁ Ξ Θ)
    (ll : Consumer L C (A :: Ξ) Δ) (lr : Consumer L E (A :: Ξ) Δ)
    (rl : Consumer L C (B :: Ξ) Δ) (rr : Consumer L E (B :: Ξ) Δ) (ρ : Env M.ValBase Γ₂) :
    let a := w.swapOuter z
    M.Rel ((Command.cut p w (.caseSum
      (.muTilde (.cut q (.right z) (.caseSum ll (.diag _) (.diag _) lr)))
      (.diag _) (.diag _) (.muTilde (.cut q (.right z) (.caseSum rl (.diag _) (.diag _) rr))))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum
        (.muTilde (.cut p (.right a.2.2) (.caseSum ll.turn (.diag _) (.diag _) rl.turn)))
        (.diag _) (.diag _) (.muTilde (.cut p (.right a.2.2) (.caseSum lr.turn (.diag _) (.diag _) rr.turn))))).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let c := a.2.2.split b.2
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Γ₁ × Env M.ValBase Ξ =>
    Sum.elim
      (fun u => (ll.caseSum (.diag _) (.diag _) lr).eval M.toElgotModel ⟨u, x.2.2⟩ (q.eval M.toModel x.2.1))
      (fun u => (rl.caseSum (.diag _) (.diag _) rr).eval M.toElgotModel ⟨u, x.2.2⟩ (q.eval M.toModel x.2.1))
      (p.eval M.toModel x.1)
  apply M.ofEq
  refine Eq.trans ?_ (Eq.trans (congrArg run (Sep.splitSwapOuter w z ρ)) ?_)
  · dsimp only [run, Command.eval, Command.evalIn, Consumer.eval, Consumer.evalIn]
    rw [Cover.thinDiagL,Cover.thinDiagR]
    repeat rw [Thin.idComp]
    rw [Cover.splitDiag]
    cases p.eval M.toModel (w.split ρ).1 <;> rfl
  · dsimp only [run, Command.eval, Command.evalIn, Consumer.eval, Consumer.evalIn, Sep.split]
    rw [Cover.thinDiagL,Cover.thinDiagR]
    repeat rw [Thin.idComp]
    rw [Cover.splitDiag]
    cases q.eval M.toModel b.1 <;> cases p.eval M.toModel c.1 <;>
      dsimp only [Sum.elim] <;> rw [Cover.splitDiag, Cover.splitDiag] <;>
      exact (Consumer.evalTurn _ _ _ _ _).symm

/-- Factor a common suffix, reversing distribution over the actual input covers. -/
theorem Command.factorJoin {Ω Ε : Ctx L.Base}
    (p : Producer L (.sum A B) Γ) (w : Cover Γ Γ₁ Θ)
    (arms : JoinArms L A B T Γ₁ Ω) (z : Cover Θ Ξ Γ₂)
    (o : Cover Ω Ε Δ) (k : Consumer L T Ξ Ε) (ρ : Env M.ValBase Γ₂) :
    let a := w.assoc z
    let b := Cover.distribute a.2.2.flip arms.inputs
    let t := Cover.distribute o.flip arms.exits
    M.Rel ((Command.cut p a.2.1 (.caseSum (arms.left.followWith t.2.2.1.flip b.2.2.1.flip k) b.2.2.2.2 t.2.2.2.2
        (arms.right.followWith t.2.2.2.1.flip b.2.2.2.1.flip k))).eval M.toElgotModel ρ)
      ((Command.join (.cut p w (.caseSum arms.left arms.inputs (.both arms.exits) arms.right)) z o k).eval M.toElgotModel ρ) :=
  M.symm (Command.joinCase M p w arms z o k ρ)

/-! ## Independence of two effectful steps -/

/-- The particular operands commute when *every* continuation receiving
the two results in logical order relates the two schedules. -/
def LawfulModel.Commutes (M : LawfulModel.{s,p,e,v,c} L) (op₁ : L.Eff A B) (a₁ : Val M.ValBase A)
    (op₂ : L.Eff C E) (a₂ : Val M.ValBase C) : Prop :=
  ∀ {X : Type v} (k : Val M.ValBase B → Val M.ValBase E → M.Comp X),
    M.Rel (M.effOp op₁ a₁ fun b => M.effOp op₂ a₂ (k b))
      (M.effOp op₂ a₂ fun e => M.effOp op₁ a₁ fun b => k b e)

/-- The exact subset of first and second replies consumed by a continuation. -/
inductive ReplyBody (L : Sig.{s,p,e}) (B E : Ty L.Base) (Γ Δ : Ctx L.Base) where
  | both : Command L (E :: B :: Γ) Δ → ReplyBody L B E Γ Δ
  | first : Command L (B :: Γ) Δ → ReplyBody L B E Γ Δ
  | second : Command L (E :: Γ) Δ → ReplyBody L B E Γ Δ
  | neither : Command L Γ Δ → ReplyBody L B E Γ Δ

def ReplyBody.swap : ReplyBody L B E Ξ Δ → ReplyBody L E B Ξ Δ
  | .both d => .both (d.permuteInputs .swap)
  | .first d => .second d
  | .second d => .first d
  | .neither d => .neither d

def ReplyBody.eval (N : ElgotModel L) (r : ReplyBody L B E Ξ Δ) (ρ : Env N.ValBase Ξ)
    (b : Val N.ValBase B) (e : Val N.ValBase E) : N.Comp (ExitVal N.ValBase Δ) :=
  match r with
  | .both d => d.eval N (e, b, ρ)
  | .first d => d.eval N (b, ρ)
  | .second d => d.eval N (e, ρ)
  | .neither d => d.eval N ρ

theorem ReplyBody.evalSwap (r : ReplyBody L B E Ξ Δ) (ρ : Env M.ValBase Ξ)
    (b : Val M.ValBase B) (e : Val M.ValBase E) :
    M.Rel (r.eval M.toElgotModel ρ b e) (r.swap.eval M.toElgotModel ρ e b) := by
  cases r with
  | both d =>
    have h := d.evalPermuteInputs M (.id _) .swap (b, e, ρ)
    dsimp only [Perm.swap, Perm.apply, Pick.take] at h
    rw [Perm.apply_refl] at h
    exact M.symm h
  | _ => exact M.refl _

def Command.orderedPerform (op₁ : L.Eff A B) (p : Producer L A Γ)
    (op₂ : L.Eff C E) (q : Producer L C Γ₁) (w : Cover Γ Θ Γ₂) (z : Cover Γ₁ Ξ Θ) :
    ReplyBody L B E Ξ Δ → Command L Γ₂ Δ
  | .both d => .perform op₁ p w (.muTilde (.perform op₂ q (.right z) (.muTilde d)))
  | .first d => .perform op₁ p w (.muTilde (.perform op₂ q (.right z) (.drop d)))
  | .second d => .perform op₁ p w (.drop (.perform op₂ q z (.muTilde d)))
  | .neither d => .perform op₁ p w (.drop (.perform op₂ q z (.drop d)))

private theorem Command.orderedEval (N : ElgotModel L) (op₁ : L.Eff A B) (p : Producer L A Γ)
    (op₂ : L.Eff C E) (q : Producer L C Γ₁) (w : Cover Γ Θ Γ₂) (z : Cover Γ₁ Ξ Θ)
    (r : ReplyBody L B E Ξ Δ) (ρ : Env N.ValBase Γ₂) :
    (orderedPerform op₁ p op₂ q w z r).eval N ρ =
      N.effOp op₁ (p.eval N.toModel (w.split ρ).1) fun b =>
      N.effOp op₂ (q.eval N.toModel (z.split (w.split ρ).2).1)
        (r.eval N (z.split (w.split ρ).2).2 b) := by
  cases r <;> rfl

/-- Exchange the requests and permute precisely the replies still in use. -/
def Command.swapPerform (op₁ : L.Eff A B) (p : Producer L A Γ)
    (op₂ : L.Eff C E) (q : Producer L C Γ₁) (w : Cover Γ Θ Γ₂) (z : Cover Γ₁ Ξ Θ)
    (body : ReplyBody L B E Ξ Δ) : Command L Γ₂ Δ :=
  let a := w.swapOuter z
  orderedPerform op₂ q op₁ p a.2.1 a.2.2 body.swap

/-- Neither operand depends on the other reply. Both may read one input.
The model supplies commutation at the actual arguments. -/
theorem Command.performComm (op₁ : L.Eff A B) (p : Producer L A Γ) (w : Cover Γ Θ Γ₂)
    (op₂ : L.Eff C E) (q : Producer L C Γ₁) (z : Cover Γ₁ Ξ Θ)
    (body : ReplyBody L B E Ξ Δ) (ρ : Env M.ValBase Γ₂)
    (comm : M.Commutes op₁ (p.eval M.toModel (w.split ρ).1)
      op₂ (q.eval M.toModel (z.split (w.split ρ).2).1)) :
    M.Rel ((orderedPerform op₁ p op₂ q w z body).eval M.toElgotModel ρ)
      ((swapPerform op₁ p op₂ q w z body).eval M.toElgotModel ρ) := by
  unfold swapPerform
  rw [orderedEval, orderedEval]
  refine M.trans (comm (body.eval M.toElgotModel (z.split (w.split ρ).2).2)) ?_
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Γ₁ × Env M.ValBase Ξ =>
    M.effOp op₂ (q.eval M.toModel x.2.1) fun e =>
      M.effOp op₁ (p.eval M.toModel x.1) (body.swap.eval M.toElgotModel x.2.2 e)
  refine M.trans ?_ (M.ofEq (congrArg run (w.splitSwapOuter z ρ)))
  exact M.effOpCongr _ _ fun e => M.effOpCongr _ _ fun b => body.evalSwap M _ b e

end Rewrites

section Iteration
variable {L : Sig.{s,p,e}} {A B T : Ty L.Base} {Γ Γ₁ Θ Ξ Γ₂ Δ : Ctx L.Base}
  (M : LawfulElgotModel.{s,p,e,v,c} L)

/-- One step. A break bypasses the residual loop, which reads the same inputs. -/
theorem Consumer.loopUnfold (k : Consumer L A Γ (A :: Δ)) (ρ : Env M.ValBase Γ)
    (x : Val M.ValBase A) :
    M.Rel (k.loop.eval M.toElgotModel ρ x)
      (resume M.toModel (k.eval M.toElgotModel ρ x) (k.loop.eval M.toElgotModel ρ)) :=
  M.iterFix _ _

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

theorem Consumer.loopUnroll2 (k : Consumer L A Γ (A :: Δ)) (ρ : Env M.ValBase Γ)
    (a : Val M.ValBase A) :
    M.Rel (k.loop.eval M.toElgotModel ρ a) (k.twice.loop.eval M.toElgotModel ρ a) := by
  refine M.trans (iterDouble M (k.eval M.toElgotModel ρ) a)
    (M.iterCongr ?_ _)
  intro x
  dsimp only [Consumer.twice,Consumer.eval,Consumer.evalIn,Command.evalIn,Sep.split]
  simp only [Cover.splitAllRight,Cover.splitDiag,Cover.thinLeft,Cover.thinRight,
    Cover.thinDiagL,Cover.thinDiagR,Thin.comp,Thin.idComp]
  unfold resume
  refine M.trans ?_ (M.symm (M.trans (M.bindCongr (k.evalThin M (.keep (.skip (.id Δ))) _ x)
    (fun _ => M.refl _)) (M.bindAssoc _ _ _)))
  refine M.bindCongr (M.refl _) ?_
  intro z
  apply M.symm
  refine M.trans (M.retBind _ _) ?_
  cases z with
  | inl => exact M.refl _
  | inr z =>
    dsimp only [Thin.injectExit,Sum.elim]
    rw [Thin.injectExitId]
    exact M.refl _

theorem Command.loopUnroll2 (p : Producer L A Γ) (w : Cover Γ Γ₁ Θ)
    (k : Consumer L A Γ₁ (A :: Δ)) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut p w k.loop).eval M.toElgotModel ρ)
      ((Command.cut p w k.twice.loop).eval M.toElgotModel ρ) :=
  k.loopUnroll2 M _ _

/-- A pure state map commutes with each step, including its break exit. -/
theorem Consumer.loopUniform (k : Consumer L A Γ (A :: Δ)) (l : Consumer L B Γ (B :: Δ))
    (h : Val M.ValBase B → Val M.ValBase A) (ρ : Env M.ValBase Γ) (b : Val M.ValBase B)
    (step : ∀ x, M.Rel (k.eval M.toElgotModel ρ (h x))
      (M.bind (l.eval M.toElgotModel ρ x) (fun z => M.ret (Sum.map h id z)))) :
    M.Rel (k.loop.eval M.toElgotModel ρ (h b)) (l.loop.eval M.toElgotModel ρ b) :=
  M.iterUniform _ _ h step _

/-- Hoist a pure computation by substituting only in the captured inputs. -/
theorem Consumer.loopHoist (q : Producer L T Ξ) (z : Cover Ξ Θ Γ₂)
    (k : Consumer L A (T :: Θ) (A :: Δ)) (ρ : Env M.ValBase Γ₂) (x : Val M.ValBase A) :
    let d := hsubK k (.ofCut q z)
    M.Rel (d.term.loop.eval M.toElgotModel (d.thin.select ρ) x)
      (k.loop.eval M.toElgotModel (q.eval M.toModel (z.split ρ).1, (z.split ρ).2) x) := by
  have h := hsubK_sound M k (.ofCut q z) ρ
  rw [HSub.envOfCut] at h
  exact M.symm (M.iterCongr h x)

/-- Swap the loop's back edge with the exit to be handled. -/

def Route.swapHead (A B : Ty L.Base) (Δ : Ctx L.Base) : Route L (A :: B :: Δ) (B :: A :: Δ) :=
  .ofPerm .swap

def Consumer.onBreak (k : Consumer L A Γ₁ (A :: B :: Δ)) (v : Cover Γ₁ Ξ Γ₂) (h : Consumer L B Ξ Δ) :
    Consumer L A Γ₂ (A :: Δ) :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Γ₁)) (k.route (Route.swapHead A B Δ)))
    (.left v) (.left (.diag _)) h)

theorem Consumer.loopJoin (k : Consumer L A Γ₁ (A :: B :: Δ))
    (z : Cover Γ₁ Ξ Θ) (h : Consumer L B Ξ Δ) (ρ : Env M.ValBase Θ) (a : Val M.ValBase A) :
    M.Rel (resume M.toModel (k.loop.eval M.toElgotModel (z.split ρ).1 a)
      (h.eval M.toElgotModel (z.split ρ).2))
      ((k.onBreak z h).loop.eval M.toElgotModel ρ a) := by
  dsimp only [Consumer.eval, Consumer.evalIn, resume]
  refine M.trans (M.iterNatural _ _ _) (M.iterCongr ?_ _)
  intro x
  apply M.symm
  unfold Consumer.onBreak
  dsimp only [Consumer.eval,Consumer.evalIn,Command.evalIn,Sep.split]
  simp only [Cover.splitAllRight,Cover.thinLeft,Cover.thinRight,Cover.thinDiagL,Cover.thinDiagR,Thin.comp,Thin.idComp]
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
      refine M.trans (h.evalThin M (.skip (.id Δ)) _ b) (M.bindCongr (M.refl _) ?_)
      intro t
      dsimp only [Thin.injectExit]
      rw [Thin.injectExitId]
      exact M.refl _
    | inr u =>
      have eq : (Route.swapHead A B Δ).send M.toModel (.inr (.inr u)) = Sum.inr (.inr u) :=
        by
          dsimp only [Route.swapHead, Perm.swap, Route.ofPerm, pickCover, Route.send]
          rw [Route.ofPerm_refl]
          change ((Cover.right (Cover.left (Cover.allRight Δ))).thinRight.injectExit
            (((Route.identity (L := L) Δ).lift B).send M.toModel (.inr u))) = _
          rw [sendThere,Route.sendId]
          dsimp only [Cover.thinRight, Thin.injectExit]
          rw [Cover.thinAllRight, Thin.injectExitId]
      rw [eq]
      exact M.symm (M.retBind _ _)

/-- An operation with empty response cannot resume, even through a join. -/
theorem Command.performAbortJoin (op : L.Eff A .zero) (p : Producer L A Γ)
    (w : Cover Γ Γ₁ Θ) (k : Consumer L B Γ₁ Δ) (ρ : Env M.ValBase Θ) :
    M.Rel (resume M.toModel ((Command.perform op p (Cover.allRight Γ).flip .absurd).evalIn M.toElgotModel
        (thinEmpty (B :: Δ)) (w.split ρ).1) (k.eval M.toElgotModel (w.split ρ).2))
      ((Command.perform op p (Cover.allRight Γ).flip .absurd).evalIn
        M.toElgotModel (thinEmpty Δ) (w.thinLeft.select ρ)) := by
  rw [w.selectLeft]
  refine M.trans (M.effOpBind _ _ _ _) (M.effOpCongr _ _ ?_)
  intro x
  exact PEmpty.elim x

end Iteration
end Sonatina.Sequent
