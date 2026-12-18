import Sonatina.Binding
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
    | absurd : Consumer L .zero [] []
    | covar {A} : Consumer L A [A] []
    | muTilde {A D Γ} : Command L D (A :: Γ) → Consumer L A D Γ
    | drop {A D Γ} : Command L D Γ → Consumer L A D Γ
    | caseSum {A B D₁ D₂ D Γ₁ Γ₂ Γ} :
        Consumer L A D₁ Γ₁ → Cover D₁ D₂ D → Cover Γ₁ Γ₂ Γ → Consumer L B D₂ Γ₂ →
        Consumer L (.sum A B) D Γ
    | split {A B D Δ Γ} : Thin Δ [A, B] → Command L D (Δ ++ Γ) → Consumer L (.tensor A B) D Γ

  inductive Command (L : Sig.{s,p,e}) : Ctx L.Base → Pred.{_, max s p e} (Ctx L.Base) where
    /-- The head exit transfers a fresh state. Every iteration sees the
    same captured inputs, which may overlap the initializer's support. -/
    | loop {A D Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ → Consumer L A (A :: D) Δ → Command L D Θ
    | cut {A D Γ Δ Θ} : Producer L A Γ → Cover Γ Δ Θ → Consumer L A D Δ → Command L D Θ
    | join {A D₁ D₂ D Γ Δ Θ} : Command L (A :: D₁) Γ → Cover D₁ D₂ D → Cover Γ Δ Θ →
        Consumer L A D₂ Δ → Command L D Θ
    | perform {A B D Γ Δ Θ} : L.Eff A B → Producer L A Γ → Cover Γ Δ Θ →
        Consumer L B D Δ → Command L D Θ
end

variable {L : Sig.{s,p,e}} {A B R : Ty L.Base} {Γ Δ Θ Ω D : Ctx L.Base}

def pair (s : (Producer L A ∗ Producer L B) Γ) : Producer L (.tensor A B) Γ :=
  .pair s.px s.sep s.qx

def cut (s : (Producer L A ∗ Consumer L A D) Γ) : Command L D Γ :=
  .cut s.px s.sep s.qx

abbrev Consumer.splitBoth (d : Command L D (A :: B :: Γ)) : Consumer L (.tensor A B) D Γ :=
  .split (.keep (.keep .nil)) d

abbrev Consumer.splitFst (d : Command L D (A :: Γ)) : Consumer L (.tensor A B) D Γ :=
  .split (.keep (.skip .nil)) d

abbrev Consumer.splitSnd (d : Command L D (B :: Γ)) : Consumer L (.tensor A B) D Γ :=
  .split (.skip (.keep .nil)) d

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
structure HSub (L : Sig.{s,p,e}) (Γ Δ : Ctx L.Base) where
  pass : Ctx L.Base
  act : Ctx L.Base
  parti : Split pass act Γ
  passTrg : Thin pass Δ
  images : All (fun A => Thinned (Producer L A) Δ) act

def HSub.restrict (i : Thin Θ Γ) (s : HSub L Γ Δ) : HSub L Θ Δ :=
  let r := restrictSplit i s.parti
  ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1.comp s.passTrg, r.2.2.2.2.select s.images⟩

private def skipAll {F : Ty L.Base → Ctx L.Base → Type (max s p)} (A : Ty L.Base) : {xs : Ctx L.Base} →
    All (fun B => Thinned (F B) Δ) xs → All (fun B => Thinned (F B) (A :: Δ)) xs
  | [], _ => ⟨⟩
  | _ :: _, ρ => (⟨ρ.1.supp, .skip ρ.1.thin, ρ.1.term⟩, skipAll A ρ.2)

def HSub.lift (A : Ty L.Base) (s : HSub L Γ Δ) : HSub L (A :: Γ) (A :: Δ) :=
  ⟨A :: s.pass, s.act, .left s.parti, .keep s.passTrg, skipAll A s.images⟩

def HSub.lifts (s : HSub L Γ Δ) : (P : Ctx L.Base) → HSub L (P ++ Γ) (P ++ Δ)
  | [] => s
  | A :: P => (s.lifts P).lift A

def HSub.identity (Γ : Ctx L.Base) : HSub L Γ Γ :=
  ⟨Γ, [], (Split.allRight _).flip, .id _, ⟨⟩⟩

/-- A renaming when no input is active. -/
def HSub.passive? : HSub L Γ Δ → Option (Thin Γ Δ)
  | ⟨_, [], w, t, _⟩ => some (Eq.rec (motive := fun X _ => Thin X Δ) t w.emptyRightInv)
  | ⟨_, _ :: _, _, _, _⟩ => none

/-- Return the term itself under a renaming when no input is active. -/
@[inline] def HSub.guard {P : Ctx L.Base → Type u} (s : HSub L Γ Δ) (x : P Γ)
    (k : Unit → Thinned P Δ) : Thinned P Δ :=
  match s.passive? with
  | some t => ⟨Γ, t, x⟩
  | none => k ()

def thinEmpty {S : Type u} : (X : List S) → Thin [] X
  | [] => .nil
  | _ :: X => .skip (thinEmpty X)

def HSub.var : HSub L [A] Δ → Thinned (Producer L A) Δ
  | ⟨_, _, .left .nil, t, _⟩ => ⟨_, t, .var⟩
  | ⟨_, _, .right .nil, _, i⟩ => i.1

private def HSub.empty : HSub L [] Δ → Thin [] Δ
  | ⟨_, _, .nil, i, _⟩ => i

/-- The two child thinnings determine the new parent support and occurrence routing. -/
@[inline] private def together {P : Ctx L.Base → Type u} {Q : Ctx L.Base → Type v}
    {T : Ctx L.Base → Type w}
    (node : ∀ {X Y Z}, P X → Cover X Y Z → Q Y → T Z)
    (a : Thinned P Δ) (b : Thinned Q Δ) : Thinned T Δ :=
  let c := a.thin.coprod b.thin
  ⟨c.1, c.2.1, node a.term c.2.2 b.term⟩

def hsubP {A : Ty L.Base} {Γ Δ : Ctx L.Base} (p : Producer L A Γ) (s : HSub L Γ Δ) : Thinned (Producer L A) Δ :=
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

def bindOne : Thinned (Command L D) (A :: Δ) → Thinned (Consumer L A D) Δ
  | ⟨_, .keep i, d⟩ => ⟨_, i, .muTilde d⟩
  | ⟨_, .skip i, d⟩ => ⟨_, i, .drop d⟩

/-- Recover the bound part of the new support and compose it with the
original mask. Skipped fields contribute no syntax. -/
def bindPair {P : Ctx L.Base} (mask : Thin P [A, B]) (r : Thinned (Command L D) (P ++ Δ)) :
    Thinned (Consumer L (.tensor A B) D) Δ :=
  let t := Thin.splitPrefix P r.thin
  ⟨_, t.rest, .split (t.mask.comp mask) (t.eq ▸ r.term)⟩

mutual
  def hsubK {A : Ty L.Base} {D Γ Δ : Ctx L.Base} (k : Consumer L A D Γ) (s : HSub L Γ Δ) : Thinned (Consumer L A D) Δ :=
    s.guard k fun _ =>
      match k with
      | .absurd => ⟨[], s.empty, .absurd⟩
      | .covar => ⟨[], s.empty, .covar⟩
      | .muTilde d => bindOne (hsubC d (s.lift _))
      | .drop d =>
        let r := hsubC d s
        ⟨r.supp, r.thin, .drop r.term⟩
      | .caseSum l u w r =>
        together (fun x => Consumer.caseSum x u) (hsubK l (s.restrict w.thinLeft)) (hsubK r (s.restrict w.thinRight))
      | .split m d => bindPair m (hsubC d (s.lifts _))

  def hsubC {D Γ Δ : Ctx L.Base} (d : Command L D Γ) (s : HSub L Γ Δ) : Thinned (Command L D) Δ :=
    s.guard d fun _ =>
      match d with
      | .loop p w k =>
        together Command.loop (hsubP p (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
      | .cut p w k =>
        together Command.cut (hsubP p (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
      | .join d u w k =>
        together (fun x => Command.join x u) (hsubC d (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
      | .perform op p w k =>
        together (Command.perform op) (hsubP p (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
end

/-- The substitution of one let reduction. -/
def HSub.ofCut (p : Producer L A Γ) (w : Cover Γ Δ Θ) : HSub L (A :: Δ) Θ :=
  ⟨Δ, [A], .right (Split.allRight Δ).flip, w.thinRight, (⟨Γ, w.thinLeft, p⟩, ⟨⟩)⟩

def HSub.swapTop (A B : Ty L.Base) (Γ : Ctx L.Base) : HSub L (A :: B :: Γ) (B :: A :: Γ) :=
  ⟨Γ, [A,B], .right (.right (Split.allRight Γ).flip), .skip (.skip (.id _)),
   ⟨⟨_, .skip (.keep (thinEmpty _)), .var⟩, ⟨_, .keep (thinEmpty _), .var⟩, ⟨⟩⟩⟩

private def prependActive {S : Type u} (Γ : List S) : (P : List S) → Split Γ P (P ++ Γ)
  | [] => (Split.allRight Γ).flip
  | _ :: P => .right (prependActive Γ P)

def HSub.ofPair {Ξ P : Ctx L.Base} (p : Producer L A Γ) (v : Cover Γ Δ Θ)
    (q : Producer L B Δ) (w : Cover Θ Ξ Ω) (mask : Thin P [A, B]) : HSub L (P ++ Ξ) Ω :=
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
  | A :: D => Sum (Val V A) (ExitVal V D)

def ExitVal.inject {Base : Type s} {V : Base → Type v} {A : Ty Base} :
    {D : Ctx Base} → Elem A D → Val V A → ExitVal V D
  | _, .here, a => .inl a
  | _, .there i, a => .inr (inject i a)

def ExitVal.get {Base : Type s} {V : Base → Type v} {A : Ty Base}
    (z : ExitVal V [A]) : Val V A := Sum.elim id PEmpty.elim z

end Sonatina.Sequent

namespace Sonatina.Binding.Thin
open Prelude Sequent
variable {Base : Type s} {V : Base → Type v} {A : Ty Base} {D E F : Ctx Base}

/-- The covariant action on the exit sum, dual to selection on environments. -/
def injectExit : {D E : Ctx Base} → Thin D E → ExitVal V D → ExitVal V E
  | _, _, .nil, x => x
  | _, _, .keep _, .inl x => .inl x
  | _, _, .keep i, .inr x => .inr (injectExit i x)
  | _, _, .skip i, x => .inr (injectExit i x)

theorem injectExitId (z : ExitVal V D) : (id D).injectExit z = z := by
  induction D with
  | nil => rfl
  | cons _ _ ih => cases z with
    | inl => rfl
    | inr z => exact congrArg Sum.inr (ih z)

theorem injectExitComp (i : Thin D E) (j : Thin E F) (z : ExitVal V D) :
    (i.comp j).injectExit z = j.injectExit (i.injectExit z) := by
  induction j generalizing D with
  | nil => cases i; rfl
  | skip _ ih => exact congrArg Sum.inr (ih i z)
  | keep _ ih => cases i with
    | skip i => exact congrArg Sum.inr (ih i z)
    | keep i => cases z with
      | inl => rfl
      | inr z => exact congrArg Sum.inr (ih i z)

theorem injectExit_embed (t : Thin D E) (i : Elem A D) (x : Val V A) :
    t.injectExit (ExitVal.inject i x) = ExitVal.inject (t.embed i) x := by
  induction t with
  | nil => cases i
  | skip _ ih => exact congrArg Sum.inr (ih i)
  | keep _ ih => cases i with
    | here => rfl
    | there i => exact congrArg Sum.inr (ih i)

theorem injectExit_here (t : Thin [A] D) (x : Val V A) :
    t.injectExit (.inl x) = ExitVal.inject (t.embed .here) x :=
  injectExit_embed t .here x

end Sonatina.Binding.Thin

namespace Sonatina.Sequent
open Prelude Sonatina.Binding
variable {L : Sig.{s,p,e}} {A B R : Ty L.Base} {Γ Δ Θ Ω D : Ctx L.Base}

local infixr:65 " ∗ " => PRSA.Star

abbrev ScopedCmd (L : Sig) (D Γ : Ctx L.Base) := Thinned (fun E => Command L E Γ) D
abbrev ScopedCons (L : Sig) (A : Ty L.Base) (D Γ : Ctx L.Base) := Thinned (fun E => Consumer L A E Γ) D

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
  def Consumer.evalIn (M : ElgotModel L) : {A : Ty L.Base} → {D Γ Z : Ctx L.Base} → (t : Thin D Z) →
      Consumer L A D Γ → Env M.ValBase Γ → Val M.ValBase A → M.Comp (ExitVal M.ValBase Z)
    | _, _, _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, _, t, .covar, _, x => M.ret (t.injectExit (.inl x))
    | _, _, _, _, t, .muTilde d, ρ, x => d.evalIn M t ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, ρ, _ => d.evalIn M t ρ
    | _, _, _, _, t, .caseSum l u w r, ρ, x => Sum.elim (l.evalIn M (u.thinLeft.comp t) (w.split ρ).1) (r.evalIn M (u.thinRight.comp t) (w.split ρ).2) x
    | _, _, _, _, t, .split m d, ρ, x => d.evalIn M t (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

  def Command.evalIn (M : ElgotModel L) : {D Γ Z : Ctx L.Base} → (t : Thin D Z) →
      Command L D Γ → Env M.ValBase Γ → M.Comp (ExitVal M.ValBase Z)
    | _, _, _, t, .loop p w k, ρ =>
      let r := w.split ρ
      M.iter (k.evalIn M (.keep t) r.2) (p.eval M.toModel r.1)
    | _, _, _, t, .cut p w k, ρ =>
      let r := w.split ρ
      k.evalIn M t r.2 (p.eval M.toModel r.1)
    | _, _, _, t, .join d u w k, ρ =>
      let r := w.split ρ
      resume M.toModel (d.evalIn M (.keep (u.thinLeft.comp t)) r.1) (k.evalIn M (u.thinRight.comp t) r.2)
    | _, _, _, t, .perform op p w k, ρ =>
      let r := w.split ρ
      M.effOp op (p.eval M.toModel r.1) (k.evalIn M t r.2)
end

abbrev Command.eval (M : ElgotModel L) (d : Command L D Γ) :=
  d.evalIn M (.id D)

abbrev Consumer.eval (M : ElgotModel L) (k : Consumer L A D Γ) :=
  k.evalIn M (.id D)

abbrev ScopedCmd.eval (M : ElgotModel L) (d : ScopedCmd L D Γ) := d.term.evalIn M d.thin
abbrev ScopedCons.eval (M : ElgotModel L) (k : ScopedCons L A D Γ) := k.term.evalIn M k.thin

/-! ## Pure fragments of a mixed signature -/

-- One traversal, with independent tests for requests and back edges.
-- The conjunction keeps the proof shape of cases and joins for runPure.
mutual
  def Consumer.permits (effects loops : Bool) : {A : Ty L.Base} → {D Γ : Ctx L.Base} → Consumer L A D Γ → Prop
    | _, _, _, .absurd | _, _, _, .covar => True
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split _ d => d.permits effects loops
    | _, _, _, .caseSum l _ _ r => l.permits effects loops ∧ r.permits effects loops

  def Command.permits (effects loops : Bool) : {D Γ : Ctx L.Base} → Command L D Γ → Prop
    | _, _, .loop _ _ k => (match loops with | false => False | true => k.permits effects loops)
    | _, _, .cut _ _ k => k.permits effects loops
    | _, _, .join d _ _ k => d.permits effects loops ∧ k.permits effects loops
    | _, _, .perform _ _ _ k => (match effects with | false => False | true => k.permits effects loops)
end

mutual
  def Consumer.decidePermits (effects loops : Bool) : {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      Decidable (k.permits effects loops)
    | _, _, _, .absurd | _, _, _, .covar => .isTrue True.intro
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split _ d => d.decidePermits effects loops
    | _, _, _, .caseSum l _ _ r =>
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
    | _, _, _, .absurd | _, _, _, .covar => True.intro
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split _ d => d.pureOf no
    | _, _, _, .caseSum l _ _ r => ⟨l.pureOf no, r.pureOf no⟩

  theorem Command.pureOf (no : NoEff L) : {D Γ : Ctx L.Base} → (d : Command L D Γ) → d.isPure
    | _, _, .loop _ _ k | _, _, .cut _ _ k => k.pureOf no
    | _, _, .join d _ _ k => ⟨d.pureOf no, k.pureOf no⟩
    | _, _, .perform op _ _ _ => no op
end

mutual
  theorem Consumer.acyclicOfStraight : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      (k : Consumer L A D Γ) → k.isStraight → k.isAcyclic
    | _, _, _, .absurd, _ | _, _, _, .covar, _ => True.intro
    | _, _, _, .muTilde d, h | _, _, _, .drop d, h | _, _, _, .split _ d, h => d.acyclicOfStraight h
    | _, _, _, .caseSum l _ _ r, h => ⟨l.acyclicOfStraight h.1, r.acyclicOfStraight h.2⟩

  theorem Command.acyclicOfStraight : {D Γ : Ctx L.Base} → (d : Command L D Γ) → d.isStraight → d.isAcyclic
    | _, _, .cut _ _ k, h => k.acyclicOfStraight h
    | _, _, .join d _ _ k, h => ⟨d.acyclicOfStraight h.1, k.acyclicOfStraight h.2⟩
    | _, _, .perform _ _ _ _, h => False.elim (h)
    | _, _, .loop _ _ _, h => False.elim h
end

mutual
  theorem Consumer.straight : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      (k : Consumer L A D Γ) → k.isPure → k.isAcyclic → k.isStraight
    | _, _, _, .absurd, _, _ | _, _, _, .covar, _, _ => True.intro
    | _, _, _, .muTilde d, h, a | _, _, _, .drop d, h, a | _, _, _, .split _ d, h, a => d.straight h a
    | _, _, _, .caseSum l _ _ r, h, a => ⟨l.straight h.1 a.1, r.straight h.2 a.2⟩

  theorem Command.straight : {D Γ : Ctx L.Base} → (d : Command L D Γ) →
      d.isPure → d.isAcyclic → d.isStraight
    | _, _, .cut _ _ k, h, a => k.straight h a
    | _, _, .join d _ _ k, h, a => ⟨d.straight h.1 a.1, k.straight h.2 a.2⟩
    | _, _, .perform _ _ _ _, h, _ => False.elim h
    | _, _, .loop _ _ _, _, h => False.elim h
end

theorem Consumer.straightOf (no : NoEff L) (k : Consumer L A D Γ) (ha : k.isAcyclic) :
    k.isStraight := k.straight (k.pureOf no) ha

theorem Command.straightOf (no : NoEff L) (d : Command L D Γ) (ha : d.isAcyclic) :
    d.isStraight := d.straight (d.pureOf no) ha

mutual
  def Consumer.evalAcyclicIn (M : Model L) : {A : Ty L.Base} → {D Γ Z : Ctx L.Base} → (t : Thin D Z) →
      (k : Consumer L A D Γ) → k.isAcyclic → Env M.ValBase Γ → Val M.ValBase A → M.Comp (ExitVal M.ValBase Z)
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, t, .covar, _, _, x => M.ret (t.injectExit (.inl x))
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.evalAcyclicIn M t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.evalAcyclicIn M t h ρ
    | _, _, _, _, t, .caseSum l u w r, h, ρ, x =>
      Sum.elim (l.evalAcyclicIn M (u.thinLeft.comp t) h.1 (w.split ρ).1) (r.evalAcyclicIn M (u.thinRight.comp t) h.2 (w.split ρ).2) x
    | _, _, _, _, t, .split m d, h, ρ, x => d.evalAcyclicIn M t h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

  def Command.evalAcyclicIn (M : Model L) : {D Γ Z : Ctx L.Base} → (t : Thin D Z) →
      (d : Command L D Γ) → d.isAcyclic → Env M.ValBase Γ → M.Comp (ExitVal M.ValBase Z)
    | _, _, _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, _, t, .cut p w k, h, ρ =>
      let r := w.split ρ
      k.evalAcyclicIn M t h r.2 (p.eval M r.1)
    | _, _, _, t, .join d u w k, h, ρ =>
      let r := w.split ρ
      resume M (d.evalAcyclicIn M (.keep (u.thinLeft.comp t)) h.1 r.1) (k.evalAcyclicIn M (u.thinRight.comp t) h.2 r.2)
    | _, _, _, t, .perform op p w k, h, ρ =>
      let r := w.split ρ
      M.effOp op (p.eval M r.1) (k.evalAcyclicIn M t h r.2)
end

abbrev Command.evalAcyclic (M : Model L) (d : Command L D Γ) :=
  d.evalAcyclicIn M (.id D)

abbrev Consumer.evalAcyclic (M : Model L) (k : Consumer L A D Γ) :=
  k.evalAcyclicIn M (.id D)

abbrev Command.evalFree (V : L.Base → Type v) (ops : PureOp L V) (d : Command L D Γ) :=
  d.evalAcyclic (Model.free L V ops)

abbrev Consumer.evalFree (V : L.Base → Type v) (ops : PureOp L V) (k : Consumer L A D Γ) :=
  k.evalAcyclic (Model.free L V ops)

abbrev Command.evalFreeIn (V : L.Base → Type v) (ops : PureOp L V) {Z} (j : Thin D Z) (d : Command L D Γ) :=
  d.evalAcyclicIn (Model.free L V ops) j
abbrev Consumer.evalFreeIn (V : L.Base → Type v) (ops : PureOp L V) {Z} (j : Thin D Z) (k : Consumer L A D Γ) :=
  k.evalAcyclicIn (Model.free L V ops) j

mutual
  def Consumer.runPureIn (V : L.Base → Type v) (ops : PureOp L V) :
      {A : Ty L.Base} → {D Γ Z : Ctx L.Base} → (t : Thin D Z) → (k : Consumer L A D Γ) →
      k.isStraight → Env V Γ → Val V A → ExitVal V Z
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, t, .covar, _, _, x => t.injectExit (.inl x)
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.runPureIn V ops t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.runPureIn V ops t h ρ
    | _, _, _, _, t, .caseSum l u w r, h, ρ, x =>
      Sum.elim (l.runPureIn V ops (u.thinLeft.comp t) h.1 (w.split ρ).1) (r.runPureIn V ops (u.thinRight.comp t) h.2 (w.split ρ).2) x
    | _, _, _, _, t, .split m d, h, ρ, x => d.runPureIn V ops t h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

  def Command.runPureIn (V : L.Base → Type v) (ops : PureOp L V) :
      {D Γ Z : Ctx L.Base} → (t : Thin D Z) → (d : Command L D Γ) → d.isStraight → Env V Γ → ExitVal V Z
    | _, _, _, t, .cut p w k, h, ρ =>
      let r := w.split ρ
      k.runPureIn V ops t h r.2 (p.evalVal V ops r.1)
    | _, _, _, t, .join d u w k, h, ρ =>
      let r := w.split ρ
      Sum.elim (k.runPureIn V ops (u.thinRight.comp t) h.2 r.2) id (d.runPureIn V ops (.keep (u.thinLeft.comp t)) h.1 r.1)
    | _, _, _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, _, _, .perform _ _ _ _, h, _ => False.elim h
end

abbrev Command.runPure (V : L.Base → Type v) (ops : PureOp L V) (d : Command L D Γ) :=
  d.runPureIn V ops (.id D)

abbrev Consumer.runPure (V : L.Base → Type v) (ops : PureOp L V) (k : Consumer L A D Γ) :=
  k.runPureIn V ops (.id D)

def Structural.run {R : Ty Empty} {Γ : Ctx Empty} (d : Command Structural [R] Γ)
    (ha : d.isAcyclic) (ρ : Env valBase Γ) : Val valBase R :=
  ExitVal.get (d.runPure valBase pureOp (d.straightOf noEff ha) ρ)

theorem resumeCongr (M : LawfulModel L) {x y : M.Comp (ExitVal M.ValBase (A :: D))}
    {k l : Val M.ValBase A → M.Comp (ExitVal M.ValBase D)}
    (h : M.Rel x y) (g : ∀ a, M.Rel (k a) (l a)) :
    M.Rel (resume M.toModel x k) (resume M.toModel y l) :=
  M.bindCongr h fun z => by cases z with
    | inl a => exact g a
    | inr _ => exact M.refl _

mutual
  theorem Consumer.evalRunPureIn (M : LawfulModel L) :
      {A : Ty L.Base} → {D Γ Z : Ctx L.Base} → (t : Thin D Z) → (k : Consumer L A D Γ) →
      (h : k.isStraight) → (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.evalAcyclicIn M.toModel t (k.acyclicOfStraight h) ρ x) (M.ret (k.runPureIn M.ValBase M.pureOp t h ρ x))
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _, _ => M.refl _
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.evalRunPureIn M t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.evalRunPureIn M t h ρ
    | _, _, _, _, t, .caseSum l u w r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalRunPureIn M (u.thinLeft.comp t) h.1 (w.split ρ).1 a
      | inr b => exact r.evalRunPureIn M (u.thinRight.comp t) h.2 (w.split ρ).2 b
    | _, _, _, _, t, .split m d, h, ρ, x => d.evalRunPureIn M t h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

  theorem Command.evalRunPureIn (M : LawfulModel L) :
      {D Γ Z : Ctx L.Base} → (t : Thin D Z) → (d : Command L D Γ) → (h : d.isStraight) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.evalAcyclicIn M.toModel t (d.acyclicOfStraight h) ρ) (M.ret (d.runPureIn M.ValBase M.pureOp t h ρ))
    | _, _, _, t, .cut p w k, h, ρ => k.evalRunPureIn M t h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, _, t, .join d u w k, h, ρ => by
      let r := w.split ρ
      dsimp only [Command.evalAcyclicIn, Command.runPureIn, resume]
      refine M.trans (M.bindCongr (d.evalRunPureIn M (.keep (u.thinLeft.comp t)) h.1 r.1) (fun _ => M.refl _))
        (M.trans (M.retBind _ _) ?_)
      cases d.runPureIn M.ValBase M.pureOp (.keep (u.thinLeft.comp t)) h.1 (w.split ρ).1 with
      | inl x => exact k.evalRunPureIn M (u.thinRight.comp t) h.2 r.2 x
      | inr _ => exact M.refl _
    | _, _, _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, _, _, .perform _ _ _ _, h, _ => False.elim h
end

theorem Command.evalRunPure (M : LawfulModel L) (d : Command L D Γ) (h : d.isStraight) (ρ : Env M.ValBase Γ) :
    M.Rel (d.evalAcyclic M.toModel (d.acyclicOfStraight h) ρ) (M.ret (d.runPure M.ValBase M.pureOp h ρ)) :=
  d.evalRunPureIn M (.id _) h ρ

theorem Consumer.evalRunPure (M : LawfulModel L) (k : Consumer L A D Γ)
    (h : k.isStraight) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (k.evalAcyclic M.toModel (k.acyclicOfStraight h) ρ x) (M.ret (k.runPure M.ValBase M.pureOp h ρ x)) :=
  k.evalRunPureIn M (.id _) h ρ x

mutual
  theorem Consumer.evalOfAcyclicIn (M : LawfulElgotModel L) :
      {A : Ty L.Base} → {D Γ Z : Ctx L.Base} → (t : Thin D Z) → (k : Consumer L A D Γ) →
      (h : k.isAcyclic) → (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.evalIn M.toElgotModel t ρ x) (k.evalAcyclicIn M.toModel t h ρ x)
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _, _ => M.refl _
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.evalOfAcyclicIn M t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.evalOfAcyclicIn M t h ρ
    | _, _, _, _, t, .caseSum l u w r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalOfAcyclicIn M (u.thinLeft.comp t) h.1 (w.split ρ).1 a
      | inr b => exact r.evalOfAcyclicIn M (u.thinRight.comp t) h.2 (w.split ρ).2 b
    | _, _, _, _, t, .split m d, h, ρ, x => d.evalOfAcyclicIn M t h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

  theorem Command.evalOfAcyclicIn (M : LawfulElgotModel L) :
      {D Γ Z : Ctx L.Base} → (t : Thin D Z) → (d : Command L D Γ) → (h : d.isAcyclic) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.evalIn M.toElgotModel t ρ) (d.evalAcyclicIn M.toModel t h ρ)
    | _, _, _, t, .cut p w k, h, ρ => k.evalOfAcyclicIn M t h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, _, t, .join d u w k, h, ρ =>
      resumeCongr M.toLawfulModel (d.evalOfAcyclicIn M (.keep (u.thinLeft.comp t)) h.1 (w.split ρ).1)
        (k.evalOfAcyclicIn M (u.thinRight.comp t) h.2 (w.split ρ).2)
    | _, _, _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, _, t, .perform op p w k, h, ρ =>
      M.effOpCongr op (p.eval M.toModel (w.split ρ).1) (k.evalOfAcyclicIn M t h (w.split ρ).2)
end

theorem Command.evalOfAcyclic (M : LawfulElgotModel L) (d : Command L D Γ) (h : d.isAcyclic) (ρ : Env M.ValBase Γ) :
    M.Rel (d.eval M.toElgotModel ρ) (d.evalAcyclic M.toModel h ρ) :=
  d.evalOfAcyclicIn M (.id _) h ρ

theorem Consumer.evalOfAcyclic (M : LawfulElgotModel L) (k : Consumer L A D Γ)
    (h : k.isAcyclic) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (k.eval M.toElgotModel ρ x) (k.evalAcyclic M.toModel h ρ x) :=
  k.evalOfAcyclicIn M (.id _) h ρ x

theorem Command.evalStraightIn (M : LawfulElgotModel L) {Z} (t : Thin D Z) (d : Command L D Γ)
    (h : d.isStraight) (ρ : Env M.ValBase Γ) :
    M.Rel (d.evalIn M.toElgotModel t ρ) (M.ret (d.runPureIn M.ValBase M.pureOp t h ρ)) :=
  M.trans (d.evalOfAcyclicIn M t (d.acyclicOfStraight h) ρ) (d.evalRunPureIn M.toLawfulModel t h ρ)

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
  theorem Consumer.evalFoldIn (M : LawfulModel L) :
      {A : Ty L.Base} → {D Γ Z : Ctx L.Base} → (t : Thin D Z) → (k : Consumer L A D Γ) → (h : k.isAcyclic) →
      (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (M.fold (k.evalFreeIn M.ValBase M.pureOp t h ρ x)) (k.evalAcyclicIn M.toModel t h ρ x)
    | _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, .covar, _, _, _ => M.refl _
    | _, _, _, _, t, .muTilde d, h, ρ, x => d.evalFoldIn M t h ⟨x, ρ⟩
    | _, _, _, _, t, .drop d, h, ρ, _ => d.evalFoldIn M t h ρ
    | _, _, _, _, t, .caseSum l u w r, h, ρ, x => by
      cases x with
      | inl a => exact l.evalFoldIn M (u.thinLeft.comp t) h.1 (w.split ρ).1 a
      | inr b => exact r.evalFoldIn M (u.thinRight.comp t) h.2 (w.split ρ).2 b
    | _, _, _, _, t, .split m d, h, ρ, x => d.evalFoldIn M t h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

  theorem Command.evalFoldIn (M : LawfulModel L) :
      {D Γ Z : Ctx L.Base} → (t : Thin D Z) → (d : Command L D Γ) → (h : d.isAcyclic) → (ρ : Env M.ValBase Γ) →
      M.Rel (M.fold (d.evalFreeIn M.ValBase M.pureOp t h ρ)) (d.evalAcyclicIn M.toModel t h ρ)
    | _, _, _, _, .loop _ _ _, h, _ => False.elim h
    | _, _, _, t, .cut p w k, h, ρ => k.evalFoldIn M t h (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, _, t, .perform op p w k, h, ρ =>
      M.effOpCongr op (p.eval M.toModel (w.split ρ).1) (k.evalFoldIn M t h (w.split ρ).2)
    | _, _, _, t, .join d u w k, h, ρ => by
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

theorem Command.evalFold (M : LawfulModel L) (d : Command L D Γ) (h : d.isAcyclic) (ρ : Env M.ValBase Γ) :
    M.Rel (M.fold (d.evalFree M.ValBase M.pureOp h ρ)) (d.evalAcyclic M.toModel h ρ) :=
  d.evalFoldIn M (.id _) h ρ

theorem Consumer.evalFold (M : LawfulModel L) (k : Consumer L A D Γ) (h : k.isAcyclic)
    (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (M.fold (k.evalFree M.ValBase M.pureOp h ρ x)) (k.evalAcyclic M.toModel h ρ x) :=
  k.evalFoldIn M (.id _) h ρ x

/-! ## Interpreting simultaneous substitutions -/

private def read (M : Model L) : {xs : Ctx L.Base} → All (fun A => Thinned (Producer L A) Δ) xs →
    Env M.ValBase Δ → Env M.ValBase xs
  | [], _, _ => ⟨⟩
  | _ :: _, r, ρ => (r.1.term.eval M (r.1.thin.select ρ), read M r.2 ρ)

private theorem readSelect (M : Model L) : {ys xs : Ctx L.Base} → (j : Thin ys xs) →
    (r : All (fun A => Thinned (Producer L A) Δ) xs) → (ρ : Env M.ValBase Δ) →
    read M (j.select r) ρ = j.select (read M r ρ)
  | _, _, .nil, _, _ => rfl
  | _, _, .keep j, r, ρ => congrArg (_, ·) (readSelect M j r.2 ρ)
  | _, _, .skip j, r, ρ => readSelect M j r.2 ρ

private theorem readSkip (M : Model L) (x : Val M.ValBase A) : {xs : Ctx L.Base} →
    (r : All (fun A => Thinned (Producer L A) Δ) xs) → (ρ : Env M.ValBase Δ) →
    read M (skipAll A r) (x, ρ) = read M r ρ
  | [], _, _ => rfl
  | _ :: _, r, ρ => congrArg (_, ·) (readSkip M x r.2 ρ)

def HSub.env (M : Model L) (s : HSub L Γ Δ) (ρ : Env M.ValBase Δ) : Env M.ValBase Γ :=
  Sep.merge s.parti (s.passTrg.select ρ) (read M s.images ρ)

theorem HSub.envRestrict (M : Model L) (i : Thin Θ Γ) (s : HSub L Γ Δ) (ρ : Env M.ValBase Δ) :
    (s.restrict i).env M ρ = i.select (s.env M ρ) := by
  refine Eq.trans ?_ (mergeRestrict i s.parti _ _)
  dsimp only [env, restrict]
  rw [Thin.selectComp, readSelect]

theorem HSub.envLift (M : Model L) (x : Val M.ValBase A) (s : HSub L Γ Δ) (ρ : Env M.ValBase Δ) :
    (s.lift A).env M (x, ρ) = (x, s.env M ρ) := by
  dsimp only [env, lift, Sep.merge, Thin.select]
  rw [readSkip]

theorem HSub.envPassive (M : Model L) (s : HSub L Γ Δ) {t : Thin Γ Δ} (h : s.passive? = some t)
    (ρ : Env M.ValBase Δ) : t.select ρ = s.env M ρ := by
  obtain ⟨P, Q, w, j, r⟩ := s
  cases Q with
  | cons => cases h
  | nil =>
    cases h
    refine Eq.trans ?_ (mergeNil w w.emptyRightInv (j.select ρ) ⟨⟩)
    generalize w.emptyRightInv = e
    cases e
    rfl

theorem HSub.guardRec {P : Ctx L.Base → Type u} (C : Thinned P Δ → Prop) (s : HSub L Γ Δ) (x : P Γ)
    (k : Unit → Thinned P Δ) (hs : ∀ t, s.passive? = some t → C ⟨Γ, t, x⟩) (hk : C (k ())) :
    C (s.guard x k) := by
  unfold guard
  cases h : s.passive? with
  | some t => exact hs t h
  | none => exact hk

theorem hsubP_sound (M : Model L) : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → (p : Producer L A Γ) →
    (s : HSub L Γ Δ) → (ρ : Env M.ValBase Δ) →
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

theorem bindOne_soundIn (M : ElgotModel L) {Z} (t : Thin D Z) (r : Thinned (Command L D) (A :: Δ)) (ρ : Env M.ValBase Δ)
    (x : Val M.ValBase A) :
    (bindOne r).term.evalIn M t ((bindOne r).thin.select ρ) x = r.term.evalIn M t (r.thin.select (x, ρ)) := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> rfl

theorem HSub.envLifts (M : Model L) (s : HSub L Γ Δ) (ρ : Env M.ValBase Δ) :
    (P : Ctx L.Base) → (x : Env M.ValBase P) →
    (s.lifts P).env M (All.append x ρ) = All.append x (s.env M ρ)
  | [], _ => rfl
  | _ :: P, x => (HSub.envLift M x.1 (s.lifts P) _).trans (congrArg (x.1, ·) (envLifts M s ρ P x.2))

theorem bindPair_soundIn (M : ElgotModel L) {Z} (t : Thin D Z) {P : Ctx L.Base}
    (mask : Thin P [A, B]) (r : Thinned (Command L D) (P ++ Δ)) (ρ : Env M.ValBase Δ)
    (x : Val M.ValBase A) (y : Val M.ValBase B) :
    (bindPair mask r).term.evalIn M t ((bindPair mask r).thin.select ρ) (x, y) =
      r.term.evalIn M t (r.thin.select (All.append (mask.select (x, y, ⟨⟩)) ρ)) := by
  dsimp only [bindPair, Consumer.evalIn]
  rw [Thin.selectComp, ← Thin.selectPrefix]
  generalize (Thin.splitPrefix P r.thin).eq = h
  exact evalCast _ _ h
where
  evalCast {X Y : Ctx L.Base} (d : Command L D X) (e : Env M.ValBase X) (h : X = Y) :
      (h ▸ d : Command L D Y).evalIn M t (Eq.rec (motive := fun Z _ => Env M.ValBase Z) e h) = d.evalIn M t e := by
    cases h
    rfl

theorem bindOne_sound (M : ElgotModel L) (r : Thinned (Command L D) (A :: Δ)) (ρ : Env M.ValBase Δ)
    (x : Val M.ValBase A) :
    (bindOne r).term.eval M ((bindOne r).thin.select ρ) x = r.term.eval M (r.thin.select (x, ρ)) := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> rfl

theorem bindPair_sound (M : ElgotModel L) {P : Ctx L.Base}
    (mask : Thin P [A, B]) (r : Thinned (Command L D) (P ++ Δ)) (ρ : Env M.ValBase Δ)
    (x : Val M.ValBase A) (y : Val M.ValBase B) :
    (bindPair mask r).term.eval M ((bindPair mask r).thin.select ρ) (x, y) =
      r.term.eval M (r.thin.select (All.append (mask.select (x, y, ⟨⟩)) ρ)) := by
  dsimp only [bindPair, Consumer.eval, Consumer.evalIn]
  rw [Thin.selectComp, ← Thin.selectPrefix]
  generalize (Thin.splitPrefix P r.thin).eq = h
  exact evalCast _ _ h
where
  evalCast {X Y : Ctx L.Base} (d : Command L D X) (e : Env M.ValBase X) (h : X = Y) :
      (h ▸ d : Command L D Y).eval M (Eq.rec (motive := fun Z _ => Env M.ValBase Z) e h) = d.eval M e := by
    cases h
    rfl

def Consumer.twice (k : Consumer L A (A :: D) Δ) : Consumer L A (A :: D) Δ :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Δ)) k) (.right (Cover.diag D))
    (.left (Cover.diag Δ)) k)

mutual
  theorem hsubK_soundIn (M : LawfulElgotModel L) : {A : Ty L.Base} → {D Γ Δ Z : Ctx L.Base} → (j : Thin D Z) →
      (k : Consumer L A D Γ) → (s : HSub L Γ Δ) → (ρ : Env M.ValBase Δ) → (x : Val M.ValBase A) →
      M.Rel (k.evalIn M.toElgotModel j (s.env M.toModel ρ) x)
        ((hsubK k s).term.evalIn M.toElgotModel j ((hsubK k s).thin.select ρ) x)
    | _, _, _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, _, _, .covar, ⟨_, _, .nil, _, _⟩, _, _ => M.refl _
    | A, _, _, _, _, j, .muTilde d, s, ρ, x => by
      refine HSub.guardRec (P := Consumer L _ _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.muTilde d) (s.env M.toModel ρ) x)
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only
        rw [bindOne_soundIn]
        have := hsubC_soundIn M j d (s.lift A) (x, ρ)
        rw [HSub.envLift] at this
        exact this
    | _, _, _, _, _, j, .drop d, s, ρ, x => by
      refine HSub.guardRec (P := Consumer L _ _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.drop d) (s.env M.toModel ρ) x)
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · exact hsubC_soundIn M j d s ρ
    | _, _, _, _, _, j, .caseSum l u w r, s, ρ, x => by
      refine HSub.guardRec (P := Consumer L _ _) (fun z => M.Rel (Consumer.evalIn M.toElgotModel j (.caseSum l u w r) (s.env M.toModel ρ) x)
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
    | .tensor A B, _, _, _, _, j, .split m d, s, ρ, (x, y) => by
      refine HSub.guardRec (P := Consumer L (.tensor A B) _) (fun r => M.Rel (Consumer.evalIn M.toElgotModel j (.split m d) (s.env M.toModel ρ) (x, y))
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ) (x, y))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only
        rw [bindPair_soundIn]
        have := hsubC_soundIn M j d (s.lifts _) (All.append (m.select (x, y, ⟨⟩)) ρ)
        rw [HSub.envLifts] at this
        exact this

  theorem hsubC_soundIn (M : LawfulElgotModel L) : {D Γ Δ Z : Ctx L.Base} → (j : Thin D Z) →
      (d : Command L D Γ) → (s : HSub L Γ Δ) → (ρ : Env M.ValBase Δ) →
      M.Rel (d.evalIn M.toElgotModel j (s.env M.toModel ρ))
        ((hsubC d s).term.evalIn M.toElgotModel j ((hsubC d s).thin.select ρ))
    | _, _, _, _, j, .loop p w k, s, ρ => by
      refine HSub.guardRec (P := Command L _) (fun r => M.Rel (Command.evalIn M.toElgotModel j (.loop p w k) (s.env M.toModel ρ))
        (r.term.evalIn M.toElgotModel j (r.thin.select ρ))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · dsimp only [together, Command.evalIn]
        have ha := hsubP_sound M.toModel p (s.restrict w.thinLeft) ρ
        rw [HSub.envRestrict, Cover.selectLeft] at ha
        rw [Thin.selectCoprod, ha]
        have hb := hsubK_soundIn M (.keep j) k (s.restrict w.thinRight) ρ
        rw [HSub.envRestrict, Cover.selectRight] at hb
        exact M.iterCongr hb _
    | _, _, _, _, j, .cut p w k, s, ρ => by
      refine HSub.guardRec (P := Command L _) (fun r => M.Rel (Command.evalIn M.toElgotModel j (.cut p w k) (s.env M.toModel ρ))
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
    | _, _, _, _, j, .join d u w k, s, ρ => by
      refine HSub.guardRec (P := Command L _) (fun r => M.Rel (Command.evalIn M.toElgotModel j (.join d u w k) (s.env M.toModel ρ))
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
      refine HSub.guardRec (P := Command L _) (fun r => M.Rel (Command.evalIn M.toElgotModel j (.perform op p w k) (s.env M.toModel ρ))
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

theorem hsubK_sound (M : LawfulElgotModel L) (k : Consumer L A D Γ) (s : HSub L Γ Δ)
    (ρ : Env M.ValBase Δ) (x : Val M.ValBase A) :
    M.Rel (k.eval M.toElgotModel (s.env M.toModel ρ) x)
      ((hsubK k s).term.eval M.toElgotModel ((hsubK k s).thin.select ρ) x) :=
  hsubK_soundIn M (.id _) k s ρ x

theorem hsubC_sound (M : LawfulElgotModel L) (d : Command L D Γ) (s : HSub L Γ Δ) (ρ : Env M.ValBase Δ) :
    M.Rel (d.eval M.toElgotModel (s.env M.toModel ρ))
      ((hsubC d s).term.eval M.toElgotModel ((hsubC d s).thin.select ρ)) :=
  hsubC_soundIn M (.id _) d s ρ

private theorem bindOne_permits (r : Thinned (Command L D) (A :: Δ))
    (h : r.term.permits effects loops) : (bindOne r).term.permits effects loops := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> exact h

private theorem bindPair_permits {P : Ctx L.Base} (mask : Thin P [A, B])
    (r : Thinned (Command L D) (P ++ Δ)) (h : r.term.permits effects loops) :
    (bindPair mask r).term.permits effects loops := by
  dsimp only [bindPair, Consumer.permits]
  exact castPermits (Thin.splitPrefix P r.thin).eq h
where
  castPermits {X Y : Ctx L.Base} {d : Command L D X} (e : X = Y) (h : d.permits effects loops) :
      (e ▸ d : Command L D Y).permits effects loops := by
    cases e
    exact h

mutual
  /-- Substituting pure producers preserves every policy on effects and back edges. -/
  theorem hsubK_permits : {A : Ty L.Base} → {D Γ Δ : Ctx L.Base} →
      (k : Consumer L A D Γ) → (s : HSub L Γ Δ) → k.permits effects loops →
      (hsubK k s).term.permits effects loops
    | _, _, _, _, .absurd, ⟨_, _, .nil, _, _⟩, h
    | _, _, _, _, .covar, ⟨_, _, .nil, _, _⟩, h => h
    | A, _, _, _, .muTilde d, s, h => by
      refine HSub.guardRec (P := Consumer L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact bindOne_permits effects loops _ (hsubC_permits d (s.lift A) h)
    | _, _, _, _, .drop d, s, h => by
      refine HSub.guardRec (P := Consumer L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact hsubC_permits d s h
    | _, _, _, _, .split m d, s, h => by
      refine HSub.guardRec (P := Consumer L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact bindPair_permits effects loops m _ (hsubC_permits d (s.lifts _) h)
    | _, _, _, _, .caseSum l _ w r, s, h => by
      refine HSub.guardRec (P := Consumer L _ _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact And.intro (hsubK_permits l (s.restrict w.thinLeft) h.1)
        (hsubK_permits r (s.restrict w.thinRight) h.2)

  theorem hsubC_permits : {D Γ Δ : Ctx L.Base} →
      (d : Command L D Γ) → (s : HSub L Γ Δ) → d.permits effects loops →
      (hsubC d s).term.permits effects loops
    | _, _, _, .cut _ w k, s, h => by
      refine HSub.guardRec (P := Command L _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact hsubK_permits k (s.restrict w.thinRight) h
    | _, _, _, .join d _ w k, s, h => by
      refine HSub.guardRec (P := Command L _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      exact And.intro (hsubC_permits d (s.restrict w.thinLeft) h.1)
        (hsubK_permits k (s.restrict w.thinRight) h.2)
    | _, _, _, .loop _ w k, s, h => by
      refine HSub.guardRec (P := Command L _) (fun r => r.term.permits effects loops)
        s _ _ (fun _ _ => h) ?_
      have keep := hsubK_permits k (s.restrict w.thinRight)
      cases loops
      · exact h
      · exact keep h
    | _, _, _, .perform _ _ w k, s, h => by
      refine HSub.guardRec (P := Command L _) (fun r => r.term.permits effects loops)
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

theorem HSub.envOfCut (M : Model L) (p : Producer L A Γ) (w : Cover Γ Δ Θ) (ρ : Env M.ValBase Θ) :
    (ofCut p w).env M ρ = (p.eval M (w.split ρ).1, (w.split ρ).2) := by
  dsimp only [ofCut, env, Sep.merge, read]
  rw [mergePassive, Cover.selectLeft, Cover.selectRight]

theorem HSub.envSwapTop (M : Model L) (A B : Ty L.Base) (Γ : Ctx L.Base)
    (a : Val M.ValBase A) (b : Val M.ValBase B) (ρ : Env M.ValBase Γ) :
    (swapTop A B Γ).env M (b, a, ρ) = (a, b, ρ) := by
  dsimp only [swapTop, env, Sep.merge, read, Thin.select, Producer.eval, Producer.evalVal]
  rw [mergePassive, Thin.selectId]
  rfl

private theorem readPrefix (M : Model L) {P : Ctx L.Base} (x : Env M.ValBase Γ)
    (y : Env M.ValBase P) :
    (prependActive Γ P).merge x y = All.append y x := by
  induction P with
  | nil => exact mergePassive x
  | cons _ _ ih => exact congrArg (y.1, ·) (ih y.2)

theorem HSub.envOfPair (M : Model L) {Ξ P : Ctx L.Base} (p : Producer L A Γ)
    (v : Cover Γ Δ Θ) (q : Producer L B Δ) (w : Cover Θ Ξ Ω) (mask : Thin P [A,B])
    (ρ : Env M.ValBase Ω) :
    (ofPair p v q w mask).env M ρ =
      All.append (mask.select (p.eval M (v.split (w.split ρ).1).1,
        q.eval M (v.split (w.split ρ).1).2, ⟨⟩)) (w.split ρ).2 := by
  dsimp only [env, ofPair]
  rw [readPrefix M, readSelect]
  dsimp only [read]
  rw [Thin.selectComp, Thin.selectComp, Cover.selectLeft, Cover.selectLeft, Cover.selectRight, Cover.selectRight]

/-- Reify the first substitution as a cut, keeping the producer shared. -/
theorem Command.anfPeel (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (body : Command L D (A :: Δ)) (ρ : Env M.ValBase Θ) :
    let d := hsubC body (.ofCut p w)
    M.Rel (d.term.eval M.toElgotModel (d.thin.select ρ))
      ((Command.cut p w (.muTilde body)).eval M.toElgotModel ρ) := by
  have h := hsubC_sound M body (.ofCut p w) ρ
  rw [HSub.envOfCut] at h
  exact M.symm h

/-- Count active primitive replacements once per use, skipping passive subtrees. -/
def Producer.substCost : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
    Producer L A Γ → HSub L Γ Δ → Nat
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

theorem Producer.primCountSubst : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} →
    (p : Producer L A Γ) → (s : HSub L Γ Δ) →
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

private def letCut (p : Producer L A Γ) (w : Cover Γ Δ Θ) (body : Command L D (A :: Δ)) :
    Thinned (Command L D) Θ :=
  match p.isVal with
  | true => hsubC body (.ofCut p w)
  | false => .full (.cut p w (.muTilde body))

private def splitCut (p : Producer L A Γ) (v : Cover Γ Δ Θ) (q : Producer L B Δ)
    {Ξ P : Ctx L.Base} (w : Cover Θ Ξ Ω) (mask : Thin P [A, B]) (body : Command L D (P ++ Ξ)) :
    Thinned (Command L D) Ω :=
  match p.isVal && q.isVal with
  | true => hsubC body (.ofPair p v q w mask)
  | false => .full (.cut (.pair p v q) w (.split mask body))

/-- A known injection retains the payload and just the inputs of its arm.
Overlaps with the payload remain live through the new cover. -/
private def selectArm {Ξ : Ctx L.Base} (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (i : Thin Ξ Δ) (k : Consumer L A D Ξ) : Thinned (Command L D) Θ :=
  let u := w.thinR i
  ⟨u.1, u.2.1, .cut p u.2.2 k⟩

set_option backward.match.sparseCases false in
/-- A principal reduction can release occurrences. The thinning records
where the remaining inputs came from, including at asymmetric cases. -/
def Command.principal (d : Command L D Γ) : BiThinned (Command L) D Γ :=
  match d with
  | .loop _ _ _ => .full d
  | .join _ _ _ _ => .full d
  | .perform _ _ _ _ => .full d
  | .cut p w k =>
    match k with
    | .absurd => .full d
    | .covar => .full d
    | .muTilde body => .ofInputs (letCut p w body)
    | .drop body => ⟨_, .id _, _, w.thinRight, body⟩
    | .caseSum l u v r =>
      match p with
      | .var => .full d
      | .inl x => let a := selectArm x w v.thinLeft l; ⟨_, u.thinLeft, _, a.thin, a.term⟩
      | .inr y => let a := selectArm y w v.thinRight r; ⟨_, u.thinRight, _, a.thin, a.term⟩
      | .prim _ _ => .full d
    | .split mask body =>
      match p with
      | .var => .full d
      | .pair x v y => .ofInputs (splitCut x v y w mask body)
      | .prim _ _ => .full d

private theorem letSound (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (body : Command L D (A :: Δ)) (ρ : Env M.ValBase Θ) :
    let d := letCut p w body
    M.Rel ((Command.cut p w (.muTilde body)).eval M.toElgotModel ρ)
      (d.term.eval M.toElgotModel (d.thin.select ρ)) := by
  unfold letCut
  cases p.isVal
  · dsimp only [Thinned.full]
    rw [Thin.selectId]
    exact M.refl _
  · exact M.symm (Command.anfPeel M p w body ρ)

private theorem tensorSound (M : LawfulElgotModel L) {Ξ P : Ctx L.Base} (p : Producer L A Γ)
    (w : Cover Γ Δ Θ) (q : Producer L B Δ) (z : Cover Θ Ξ Ω)
    (mask : Thin P [A,B]) (body : Command L D (P ++ Ξ)) (ρ : Env M.ValBase Ω) :
    let d := splitCut p w q z mask body
    M.Rel ((Command.cut (.pair p w q) z (.split mask body)).eval M.toElgotModel ρ)
      (d.term.eval M.toElgotModel (d.thin.select ρ)) := by
  unfold splitCut
  cases p.isVal && q.isVal
  · dsimp only [Thinned.full]
    rw [Thin.selectId]
    exact M.refl _
  · have h := hsubC_sound M body (.ofPair p w q z mask) ρ
    rw [HSub.envOfPair] at h
    exact h

/-- Principal reduction introduces neither requests nor back edges. In particular
the residual of a straight command can be executed by the same pure evaluator. -/
theorem Command.principalPermits (d : Command L D Γ) {effects loops : Bool}
    (h : d.permits effects loops) : d.principal.term.permits effects loops := by
  cases d with
  | loop | join | perform => exact h
  | cut p w k =>
    cases k with
    | absurd | covar | drop => exact h
    | muTilde body =>
      dsimp only [principal, letCut]
      cases p.isVal
      · exact h
      · exact hsubC_permits effects loops body (.ofCut p w) h
    | split mask body =>
      cases p with
      | var | prim => exact h
      | pair x v y =>
        change (splitCut x v y w mask body).term.permits effects loops
        unfold splitCut
        cases x.isVal && y.isVal
        · exact h
        · exact hsubC_permits effects loops body (.ofPair x v y w mask) h
    | caseSum l _ v r =>
      cases p with
      | var | prim => exact h
      | inl => exact h.1
      | inr => exact h.2

/-- Dropping the result releases precisely the producer-only inputs. -/
theorem Command.cutDrop (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (d : Command L D Δ) (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.cut p w (.drop d)).eval M.toElgotModel ρ)
      (d.eval M.toElgotModel (w.thinRight.select ρ)) := by
  rw [w.selectRight]
  exact M.refl _

private theorem selectEval {Ξ : Ctx L.Base} (M : ElgotModel L) {Z} (t : Thin D Z)
    (p : Producer L A Γ) (w : Cover Γ Δ Θ) (i : Thin Ξ Δ) (k : Consumer L A D Ξ)
    (ρ : Env M.ValBase Θ) :
    let u := selectArm p w i k
    u.term.evalIn M t (u.thin.select ρ) =
      k.evalIn M t (i.select (w.split ρ).2) (p.eval M.toModel (w.split ρ).1) :=
  congrArg (fun r : Env M.ValBase Γ × Env M.ValBase Ξ => k.evalIn M t r.2 (p.eval M.toModel r.1))
    (w.selectThinR i ρ)

theorem Command.principalSound (M : LawfulElgotModel L) (d : Command L D Γ) (ρ : Env M.ValBase Γ) :
    M.Rel (d.eval M.toElgotModel ρ) (d.principal.term.evalIn M.toElgotModel d.principal.thinD (d.principal.thinG.select ρ)) := by
  cases d with
  | loop | join | perform =>
    dsimp only [principal, BiThinned.full]
    rw [Thin.selectId]
    exact M.refl _
  | cut p w k =>
    cases k with
    | drop d => exact Command.cutDrop M p w d ρ
    | muTilde d => exact letSound M p w d ρ
    | absurd | covar =>
      dsimp only [principal, BiThinned.full]
      rw [Thin.selectId]
      exact M.refl _
    | split mask d =>
      cases p with
      | var | prim =>
        dsimp only [principal, BiThinned.full]
        rw [Thin.selectId]
        exact M.refl _
      | pair x v y => exact tensorSound M x v y w mask d ρ
    | caseSum l u v r =>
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
      {A : Ty L.Base} → {D Γ E Z : Ctx L.Base} → (k : Consumer L A D Γ) → (i : Thin D E) →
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
    | _, _, _, _, _, .split m d, i, j, ρ, x => d.evalComp i j (All.append (m.select (x.1,x.2,⟨⟩)) ρ)
    | _, _, _, _, _, .caseSum l u w r, i, j, ρ, x => by
      dsimp only [Consumer.evalIn]
      rw [← Thin.compAssoc, ← Thin.compAssoc u.thinRight]
      cases x with
      | inl a => exact l.evalComp (u.thinLeft.comp i) j (w.split ρ).1 a
      | inr b => exact r.evalComp (u.thinRight.comp i) j (w.split ρ).2 b

  theorem Command.evalComp :
      {D Γ E Z : Ctx L.Base} → (d : Command L D Γ) → (i : Thin D E) →
      (j : Thin E Z) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.evalIn M.toElgotModel (i.comp j) ρ)
        (M.bind (d.evalIn M.toElgotModel i ρ) (fun z => M.ret (j.injectExit z)))
    | _, _, _, _, .loop p w k, i, j, ρ => by
      refine M.trans (M.iterCongr ?_ _)
        (M.symm (M.iterNatural (k.evalIn M.toElgotModel (.keep i) (w.split ρ).2) _ _))
      intro a
      refine M.trans (k.evalComp (.keep i) (.keep j) (w.split ρ).2 a) (M.bindCongr (M.refl _) ?_)
      intro z
      cases z with
      | inl _ => exact M.refl _
      | inr _ => exact M.symm (M.retBind _ _)
    | _, _, _, _, .cut p w k, i, j, ρ => k.evalComp i j (w.split ρ).2 (p.eval M.toModel (w.split ρ).1)
    | _, _, _, _, .join d u w k, i, j, ρ => by
      dsimp only [Command.evalIn]
      rw [← Thin.compAssoc, ← Thin.compAssoc u.thinRight]
      exact resumeThin M j (d.evalComp (.keep (u.thinLeft.comp i)) (.keep j) (w.split ρ).1)
        (k.evalComp (u.thinRight.comp i) j (w.split ρ).2)
    | _, _, _, _, .perform op p w k, i, j, ρ =>
      M.trans (M.effOpCongr op (p.eval M.toModel (w.split ρ).1) (k.evalComp i j (w.split ρ).2))
        (M.symm (M.effOpBind op _ _ _))
end

theorem Command.evalThin (d : Command L D Γ) (i : Thin D E) (ρ : Env M.ValBase Γ) :
    M.Rel (d.evalIn M.toElgotModel i ρ)
      (M.bind (d.eval M.toElgotModel ρ) (fun z => M.ret (i.injectExit z))) := by
  have h := d.evalComp M (.id _) i ρ
  rw [Thin.idComp] at h
  exact h

theorem Consumer.evalThin (k : Consumer L A D Γ) (i : Thin D E) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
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
def rejoin (u : Cover D E F) (w : Cover Γ Δ Θ) (k : Consumer L A E Δ)
    (y : BiThinned (Command L) (A :: D) Γ) : BiThinned (Command L) F Θ :=
  go y.thinD y.thinG y.term
where
  go : {I J : Ctx L.Base} → Thin I (A :: D) → Thin J Γ → Command L I J → BiThinned (Command L) F Θ
  | _, _, .skip t, g, d => ⟨_, t.comp u.thinLeft, _, g.comp w.thinLeft, d⟩
  | _, _, .keep t, g, d =>
    let a := w.thinL g
    let b := u.thinL t
    ⟨_, b.2.1, _, a.2.1, .join d b.2.2 a.2.2 k⟩

/-- Without a back edge the body takes the initial value exactly once. -/
def reloop (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (y : BiThinned (Consumer L A) (A :: D) Δ) : BiThinned (Command L) D Θ :=
  go y.thinD y.thinG y.term
where
  go : {I J : Ctx L.Base} → Thin I (A :: D) → Thin J Δ → Consumer L A I J → BiThinned (Command L) D Θ
  | _, _, .skip t, g, k =>
    let a := w.thinR g
    ⟨_, t, _, a.2.1, .cut p a.2.2 k⟩
  | _, _, .keep t, g, k =>
    let a := w.thinR g
    ⟨_, t, _, a.2.1, .loop p a.2.2 k⟩

variable (M : LawfulElgotModel.{s,p,e,v,c} L)

theorem Command.agreesIn {d : Command L D Γ} {y : BiThinned (Command L) D Γ}
    (h : ∀ ρ, M.Rel (d.eval M.toElgotModel ρ)
      (y.term.evalIn M.toElgotModel y.thinD (y.thinG.select ρ))) (t : Thin D E) (ρ : Env M.ValBase Γ) :
    M.Rel (d.evalIn M.toElgotModel t ρ) (y.term.evalIn M.toElgotModel (y.thinD.comp t) (y.thinG.select ρ)) :=
  M.trans (d.evalThin M t ρ) (M.trans (M.bindCongr (h ρ) fun _ => M.refl _)
    (M.symm (y.term.evalComp M y.thinD t _)))

theorem Consumer.agreesIn {k : Consumer L A D Γ} {y : BiThinned (Consumer L A) D Γ}
    (h : ∀ ρ x, M.Rel (k.eval M.toElgotModel ρ x)
      (y.term.evalIn M.toElgotModel y.thinD (y.thinG.select ρ) x))
    (t : Thin D E) (ρ : Env M.ValBase Γ) (x : Val M.ValBase A) :
    M.Rel (k.evalIn M.toElgotModel t ρ x) (y.term.evalIn M.toElgotModel (y.thinD.comp t) (y.thinG.select ρ) x) :=
  M.trans (k.evalThin M t ρ x) (M.trans (M.bindCongr (h ρ x) fun _ => M.refl _)
    (M.symm (y.term.evalComp M y.thinD t _ x)))

private theorem skipResume {x : M.Comp (ExitVal M.ValBase (A :: D))}
    {y : M.Comp (ExitVal M.ValBase D)}
    (k : Val M.ValBase A → M.Comp (ExitVal M.ValBase D))
    (h : M.Rel x (M.bind y (fun z => M.ret (Sum.inr z)))) : M.Rel (resume M.toModel x k) y := by
  refine M.trans (M.bindCongr h (fun _ => M.refl _)) (M.trans (M.bindAssoc _ _ _)
    (M.trans (M.bindCongr (M.refl _) ?_) (M.bindRet _)))
  intro a
  exact M.retBind _ _

theorem rejoin_sound {d : Command L (A :: D) Γ}
    (u : Cover D E F) (w : Cover Γ Δ Θ) (k : Consumer L A E Δ)
    (y : BiThinned (Command L) (A :: D) Γ)
    (h : ∀ ρ, M.Rel (d.eval M.toElgotModel ρ)
      (y.term.evalIn M.toElgotModel y.thinD (y.thinG.select ρ))) (ρ : Env M.ValBase Θ) :
    let a := rejoin u w k y
    M.Rel ((Command.join d u w k).eval M.toElgotModel ρ)
      (a.term.evalIn M.toElgotModel a.thinD (a.thinG.select ρ)) := by
  have eq := Command.agreesIn M (d := d) (y := y) h (.keep u.thinLeft) (w.split ρ).1
  obtain ⟨_, t, _, g, x⟩ := y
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

theorem reloop_sound {k : Consumer L A (A :: D) Δ}
    (p : Producer L A Γ) (w : Cover Γ Δ Θ) (y : BiThinned (Consumer L A) (A :: D) Δ)
    (h : ∀ ρ x, M.Rel (k.eval M.toElgotModel ρ x)
      (y.term.evalIn M.toElgotModel y.thinD (y.thinG.select ρ) x)) (ρ : Env M.ValBase Θ) :
    let a := reloop p w y
    M.Rel ((Command.loop p w k).eval M.toElgotModel ρ)
      (a.term.evalIn M.toElgotModel a.thinD (a.thinG.select ρ)) := by
  obtain ⟨_, t, _, g, z⟩ := y
  cases t with
  | keep i =>
    simp only [reloop,reloop.go, Command.eval,Command.evalIn]
    rw [Cover.selectThinR]
    exact M.iterCongr (h _) _
  | skip i =>
    simp only [reloop,reloop.go,Command.eval,Command.evalIn]
    rw [Cover.selectThinR]
    refine M.trans (M.iterFix _ _) (skipResume M _ (M.trans (h _ _) ?_))
    have e := z.evalComp M i (Thin.skip (x := A) (.id _)) (g.select (w.split ρ).2) (p.eval M.toModel (w.split ρ).1)
    rw [Thin.comp, Thin.compId] at e
    refine M.trans e (M.bindCongr (M.refl _) ?_)
    intro x
    dsimp only [Thin.injectExit]
    rw [Thin.injectExitId]
    exact M.refl _

end Tighten

section Reduction
variable {F : Ctx L.Base}

private def recase (u : Cover D E F) (w : Cover Γ Δ Θ)
    (l : BiThinned (Consumer L A) D Γ) (r : BiThinned (Consumer L B) E Δ) :
    BiThinned (Consumer L (.sum A B)) F Θ :=
  let t := (l.thinD.comp u.thinLeft).coprod (r.thinD.comp u.thinRight)
  let g := (l.thinG.comp w.thinLeft).coprod (r.thinG.comp w.thinRight)
  ⟨_, t.2.1, _, g.2.1, .caseSum l.term t.2.2 g.2.2 r.term⟩

mutual
  /-- Reduce at the principal cut under control binders. If one step removes
  the last occurrence of a bound exit, erase the binding on the way out. -/
  def Command.reduce : {D Γ : Ctx L.Base} → Command L D Γ → BiThinned (Command L) D Γ
    | _, _, .cut p w k => (Command.cut p w k).principal
    | _, _, .perform op p w k => .full (.perform op p w k)
    | _, _, .join d u w k => rejoin u w k d.reduce
    | _, _, .loop p w k => reloop p w k.reduce

  def Consumer.reduce : {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      Consumer L A D Γ → BiThinned (Consumer L A) D Γ
    | _, _, _, .covar => .full .covar
    | _, _, _, .absurd => .full .absurd
    | _, _, _, .muTilde d =>
      let t := d.reduce
      let a := bindOne t.inputs
      ⟨_, t.thinD, _, a.thin, a.term⟩
    | _, _, _, .drop d =>
      let t := d.reduce
      ⟨_, t.thinD, _, t.thinG, .drop t.term⟩
    | _, _, _, .split mask d =>
      let t := d.reduce
      let a := bindPair mask t.inputs
      ⟨_, t.thinD, _, a.thin, a.term⟩
    | _, _, _, .caseSum l u w r => recase u w l.reduce r.reduce
end

variable {effects loops : Bool}
private theorem permitsRejoin (u : Cover D E F) (w : Cover Γ Δ Θ) (k : Consumer L A E Δ)
    (y : BiThinned (Command L) (A :: D) Γ) (h : y.term.permits effects loops)
    (next : k.permits effects loops) : (rejoin u w k y).term.permits effects loops := by
  obtain ⟨_, i, _, g, d⟩ := y
  cases i with
  | skip => exact h
  | keep => exact ⟨h,next⟩

private theorem permitsReloop (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (y : BiThinned (Consumer L A) (A :: D) Δ) (h : y.term.permits effects true) :
    (reloop p w y).term.permits effects true := by
  obtain ⟨_, i, _, g, k⟩ := y
  cases i <;> exact h

mutual
  theorem Command.reducePermits : {D Γ : Ctx L.Base} → (d : Command L D Γ) →
      d.permits effects loops → d.reduce.term.permits effects loops
    | _, _, .cut p w k, h => (Command.cut p w k).principalPermits h
    | _, _, .perform .., h => h
    | _, _, .join d u w k, h => permitsRejoin u w k _ (d.reducePermits h.1) h.2
    | _, _, .loop p w k, h => by
      have ih := k.reducePermits
      cases loops
      · exact h.elim
      · exact permitsReloop p w k.reduce (ih h)
  theorem Consumer.reducePermits : {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      k.permits effects loops → k.reduce.term.permits effects loops
    | _, _, _, .absurd, h | _, _, _, .covar, h => h
    | _, _, _, .muTilde d, h => bindOne_permits effects loops _ (d.reducePermits h)
    | _, _, _, .drop d, h => d.reducePermits h
    | _, _, _, .split m d, h => bindPair_permits effects loops m _ (d.reducePermits h)
    | _, _, _, .caseSum l _ _ r, h => ⟨l.reducePermits h.1,r.reducePermits h.2⟩
end

variable (M : LawfulElgotModel L)
mutual
  theorem Command.reduceSound : {D Γ : Ctx L.Base} → (d : Command L D Γ) → (ρ : Env M.ValBase Γ) →
      M.Rel (d.eval M.toElgotModel ρ)
        (d.reduce.term.evalIn M.toElgotModel d.reduce.thinD (d.reduce.thinG.select ρ))
    | _, _, .cut p w k, ρ => (Command.cut p w k).principalSound M ρ
    | _, _, .perform .., ρ => by
      dsimp only [Command.reduce,BiThinned.full]
      rw [Thin.selectId]
      exact M.refl _
    | _, _, .join d u w k, ρ => rejoin_sound M u w k d.reduce d.reduceSound ρ
    | _, _, .loop p w k, ρ => reloop_sound M p w k.reduce (k.reduceSound) ρ

  theorem Consumer.reduceSound : {A : Ty L.Base} → {D Γ : Ctx L.Base} → (k : Consumer L A D Γ) →
      (ρ : Env M.ValBase Γ) → (x : Val M.ValBase A) →
      M.Rel (k.eval M.toElgotModel ρ x)
        (k.reduce.term.evalIn M.toElgotModel k.reduce.thinD (k.reduce.thinG.select ρ) x)
    | _, _, _, .absurd, _, x => PEmpty.elim x
    | _, _, _, .covar, _, _ => M.refl _
    | _, _, _, .muTilde d, ρ, x => by
      dsimp only [Consumer.reduce]
      rw [bindOne_soundIn]
      exact d.reduceSound (x,ρ)
    | _, _, _, .drop d, ρ, _ => d.reduceSound ρ
    | _, _, _, .split m d, ρ, ⟨x,y⟩ => by
      dsimp only [Consumer.reduce]
      rw [bindPair_soundIn]
      exact d.reduceSound _
    | _, _, _, .caseSum l u w r, ρ, x => by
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
  | cons {A B D E F} : Producer L B [A] → Cover [B] E F → Route L D E → Route L (A :: D) F

namespace Route

def lift (r : Route L D E) (A : Ty L.Base) : Route L (A :: D) (A :: E) :=
  .cons .var (.left (Cover.allRight E)) r

def identity : (D : Ctx L.Base) → Route L D D
  | [] => .nil
  | A :: D => (identity D).lift A

def send (M : Model L) : {D E : Ctx L.Base} → Route L D E → ExitVal M.ValBase D → ExitVal M.ValBase E
  | _, _, .nil, z => z
  | _, _, .cons p w _, .inl x => w.thinLeft.injectExit (.inl (p.eval M (x,⟨⟩)))
  | _, _, .cons _ w r, .inr z => w.thinRight.injectExit (r.send M z)

theorem sendThere (M : Model L) (r : Route L D E) (A : Ty L.Base) (z : ExitVal M.ValBase D) :
    (r.lift A).send M (.inr z) = Sum.inr (r.send M z) := by
  dsimp only [lift,send,Cover.thinRight,Thin.injectExit]
  rw [Cover.thinAllRight, Thin.injectExitId]

theorem sendId (M : Model L) (z : ExitVal M.ValBase D) :
    (identity D).send M z = z := by
  induction D with
  | nil => rfl
  | cons A D ih => cases z with
    | inl => rfl
    | inr z => exact (sendThere M _ A z).trans (congrArg Sum.inr (ih z))

/-- Inverse image of a source cover. Overlap may be introduced by
contraction even when the sources are separate. -/
structure Parts (L : Sig) (X Y E : Ctx L.Base) where
  {left right : Ctx L.Base}
  l : Route L X left
  w : Cover left right E
  r : Route L Y right

def divide : {X Y D E : Ctx L.Base} → Cover X Y D → Route L D E → Parts L X Y E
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

theorem divideSend (M : Model L) : {X Y D E : Ctx L.Base} → (w : Cover X Y D) → (r : Route L D E) →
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
def leaf : {E : Ctx L.Base} → Route L [A] E → Consumer L A E []
  | _, .cons .var (.left .nil) .nil => .covar
  | _, .cons p (.left .nil) .nil => .muTilde (.cut p (.left .nil) .covar)

theorem leafEval (M : ElgotModel L) {E} (r : Route L [A] E) (x : Val M.ValBase A) :
    r.leaf.eval M ⟨⟩ x = M.ret (r.send M.toModel (.inl x)) := by
  cases r with
  | cons p w r => cases r; cases w with
    | left w => cases w; cases p <;> rfl

end Route

mutual
  def Consumer.route : {A : Ty L.Base} → {D Γ E : Ctx L.Base} →
      Consumer L A D Γ → Route L D E → Consumer L A E Γ
    | _, _, _, _, .absurd, .nil => .absurd
    | _, _, _, _, .covar, r => r.leaf
    | _, _, _, _, .muTilde d, r => .muTilde (d.route r)
    | _, _, _, _, .drop d, r => .drop (d.route r)
    | _, _, _, _, .caseSum l u w h, r =>
      let a := r.divide u
      .caseSum (l.route a.l) a.w w (h.route a.r)
    | _, _, _, _, .split m d, r => .split m (d.route r)

  def Command.route : {D Γ E : Ctx L.Base} → Command L D Γ → Route L D E → Command L E Γ
    | _, _, _, .loop p w k, r => .loop p w (k.route (r.lift _))
    | _, _, _, .cut p w c, r => .cut p w (c.route r)
    | _, _, _, .join d u w c, r =>
      let a := r.divide u
      .join (d.route (a.l.lift _)) a.w w (c.route a.r)
    | _, _, _, .perform op p w c, r => .perform op p w (c.route r)
end

open Route (sendThere)

private theorem transportRoute (M : LawfulElgotModel L) {U W : Ctx L.Base}
    (r : Route L D E) (u : Route L U W) (i : Thin U D) (j : Thin W E)
    {x : M.Comp (ExitVal M.ValBase U)} {y : M.Comp (ExitVal M.ValBase W)}
    {x' : M.Comp (ExitVal M.ValBase D)} {y' : M.Comp (ExitVal M.ValBase E)}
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
    | _, _, _, _, .absurd, .nil, _, x => PEmpty.elim x
    | _, _, _, _, .covar, r, ⟨⟩, x =>
      M.trans (M.ofEq (r.leafEval M.toElgotModel x)) (M.symm (M.retBind _ _))
    | _, _, _, _, .muTilde d, r, ρ, x => d.evalRoute M r ⟨x, ρ⟩
    | _, _, _, _, .drop d, r, ρ, _ => d.evalRoute M r ρ
    | _, _, _, _, .caseSum l u w h, r, ρ, x => by
      dsimp only [Consumer.route, Consumer.eval, Consumer.evalIn]
      simp only [Thin.compId]
      have sq := Route.divideSend M.toModel u r
      cases x with
      | inl a => exact transportRoute M r _ _ _ sq.1 (l.evalRoute M _ _ a) (l.evalThin M _ _ a) (Consumer.evalThin M _ _ _ a)
      | inr b => exact transportRoute M r _ _ _ sq.2 (h.evalRoute M _ _ b) (h.evalThin M _ _ b) (Consumer.evalThin M _ _ _ b)
    | _, _, _, _, .split m d, r, ρ, x => d.evalRoute M r (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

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
    | _, _, _, .join d u w k, r, ρ => by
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

/-! ## Binding and sharing local exits -/

variable {Ξ : Ctx L.Base}

/-- Remove a cut's empty consumer support from the following cover. -/
def splice {Base : Type s} {X Y Z W : Ctx Base} (w : Cover X [] Y) (z : Cover Y Z W) :
    Cover X Z W :=
  Eq.rec (motive := fun Γ _ => Cover Γ Z W) z (Sep.emptyRightInv w).symm

private theorem splicePartition (M : LawfulElgotModel L) (w : Cover Γ [] Θ) (z : Cover Θ Δ Ω) (ρ : Env M.ValBase Ω) :
    ((w.split (z.split ρ).1).1, (z.split ρ).2) = (splice w z).split ρ := by
  have h := Sep.splitEmptyRight w (z.split ρ).1
  unfold splice
  generalize Sep.emptyRightInv w = e at *
  cases e
  exact congrArg (fun v => (v, (z.split ρ).2)) h

/-- Resuming at the bound exit feeds the producer directly to the handler. -/
theorem Command.joinBeta (M : LawfulElgotModel L) (p : Producer L A Γ) (w : Cover Γ [] Θ) (z : Cover Θ Δ Ω)
    (k : Consumer L A D Δ) (ρ : Env M.ValBase Ω) :
    M.Rel ((Command.join (.cut p w .covar) (.allRight _) z k).eval M.toElgotModel ρ)
      ((Command.cut p (splice w z) k).eval M.toElgotModel ρ) := by
  let applyK := fun r : Env M.ValBase Γ × Env M.ValBase Δ => k.eval M.toElgotModel r.2 (p.eval M.toModel r.1)
  have h := congrArg applyK (splicePartition M w z ρ)
  dsimp only [Command.eval, Command.evalIn, Consumer.evalIn]
  rw [Cover.thinAllRight, Thin.idComp]
  exact M.trans (M.retBind _ _) (M.ofEq h)

/-- A bypassed handler is eliminated even if it has private inputs. -/
theorem Command.joinBypass (M : LawfulElgotModel L) (d : Command L D Γ)
    (z : Cover Γ Δ Ω) (k : Consumer L A D Δ) (ρ : Env M.ValBase Ω) :
    M.Rel (resume M.toModel (d.evalIn M.toElgotModel (.skip (.id D)) (z.split ρ).1)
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
def Consumer.follow (k : Consumer L A (B :: D) Γ) (w : Cover Γ Δ Θ)
    (h : Consumer L B D Δ) : Consumer L A D Θ :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Γ)) k) (.diag _) (.left w) h)

theorem Consumer.evalFollow (M : ElgotModel L) (k : Consumer L A (B :: D) Γ) (w : Cover Γ Δ Θ)
    (h : Consumer L B D Δ) (ρ : Env M.ValBase Θ) (a : Val M.ValBase A) :
    (k.follow w h).eval M ρ a =
      resume M.toModel (k.eval M (w.split ρ).1 a) (h.eval M (w.split ρ).2) := by
  dsimp only [follow, Consumer.eval, Command.eval, Consumer.evalIn,Command.evalIn,Sep.split]
  simp only [Cover.thinDiagL,Cover.thinDiagR,Thin.idComp]
  rw [Cover.splitAllRight]
  rfl

def Consumer.followWith {D₁ D₂ : Ctx L.Base} (k : Consumer L A (B :: D₁) Γ)
    (o : Cover D₁ D₂ D) (w : Cover Γ Δ Θ) (h : Consumer L B D₂ Δ) : Consumer L A D Θ :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Γ)) k) o (.left w) h)

private theorem flipLeft (o : Cover Γ Δ Θ) : Cover.thinLeft o.flip = o.thinRight :=
  Thin.extSelect fun ρ => by rw [Cover.selectLeft, Cover.selectRight, Sep.splitFlip]
private theorem flipRight (o : Cover Γ Δ Θ) : Cover.thinRight o.flip = o.thinLeft :=
  Thin.extSelect fun ρ => by rw [Cover.selectRight, Cover.selectLeft, Sep.splitFlip]

/-- Branches that both reach a join. Their other exits and inputs may
overlap independently. -/
structure JoinArms (L : Sig) (A B R : Ty L.Base) (D Γ : Ctx L.Base) where
  {D₁ D₂ U W : Ctx L.Base}
  left : Consumer L A (R :: D₁) U
  exits : Cover D₁ D₂ D
  inputs : Cover U W Γ
  right : Consumer L B (R :: D₂) W

/-- Distribute a common handler over the actual input and exit supports of each arm. -/
theorem Command.joinCase (M : LawfulElgotModel L) {D₃ D₄ : Ctx L.Base}
    (p : Producer L (.sum A B) Γ) (w : Cover Γ Δ Θ)
    (arms : JoinArms L A B R D₃ Δ) (o : Cover D₃ D₄ D)
    (z : Cover Θ Ξ Ω) (k : Consumer L R D₄ Ξ) (ρ : Env M.ValBase Ω) :
    let a := w.assoc z
    let b := Cover.distribute a.2.2.flip arms.inputs
    let t := Cover.distribute o.flip arms.exits
    M.Rel ((Command.join (.cut p w (.caseSum arms.left (.both arms.exits) arms.inputs arms.right)) o z k).eval M.toElgotModel ρ)
      ((Command.cut p a.2.1 (.caseSum (arms.left.followWith t.2.2.1.flip b.2.2.1.flip k) t.2.2.2.2 b.2.2.2.2
        (arms.right.followWith t.2.2.2.1.flip b.2.2.2.1.flip k))).eval M.toElgotModel ρ) := by
  obtain ⟨l, e, v, r⟩ := arms
  rename_i D₁ D₂ U W
  let a := w.assoc z
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel ((l.caseSum (.both e) v r).evalIn M.toElgotModel (.keep o.thinLeft)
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

def Route.pack : Route L (A :: B :: D) (.sum A B :: D) :=
  .cons (.inl .var) (.both (Cover.allRight D))
    (.cons (.inr .var) (.left (Cover.allRight D)) (.identity D))

/-- Dispatch both local exits. A direct jump to the second one must reach h
even when k never executes. -/
def Consumer.cascade (k : Consumer L A (B :: D) Γ) (w : Cover Γ Δ Θ)
    (h : Consumer L B D Δ) : Consumer L (.sum A B) D Θ :=
  .caseSum (k.follow w h) (.diag _) w.thinRight.cover h

private theorem sendPack (M : Model L) (z : ExitVal M.ValBase D) :
    Route.send M (Route.pack (A := A) (B := B)) (.inr (.inr z)) = Sum.inr z := by
  dsimp only [Route.pack,Route.send,Cover.thinRight,Thin.injectExit]
  rw [Route.sendId,Cover.thinAllRight,Thin.injectExitId,Thin.injectExitId]

private theorem cascadeRun (M : LawfulElgotModel L) (k : Consumer L A (B :: D) Γ)
    (w : Cover Γ Δ Θ) (h : Consumer L B D Δ) (ρ : Env M.ValBase Θ)
    (x : M.Comp (ExitVal M.ValBase (A :: B :: D)))
    {y : M.Comp (ExitVal M.ValBase (.sum A B :: D))}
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
theorem Command.joinAssoc (M : LawfulElgotModel L) (d : Command L (A :: B :: D) Γ) (w : Cover Γ Δ Θ)
    (k : Consumer L A (B :: D) Δ) (z : Cover Θ Ξ Ω) (h : Consumer L B D Ξ) (ρ : Env M.ValBase Ω) :
    let a := Cover.overlapping.assoc w z
    M.Rel ((Command.join (.join d (.diag _) w k) (.diag _) z h).eval M.toElgotModel ρ)
      ((Command.join (d.route Route.pack) (.diag _) a.2.1 (k.cascade a.2.2 h)).eval M.toElgotModel ρ) := by
  let a := Cover.overlapping.assoc w z
  let b := a.2.1.split ρ
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel (resume M.toModel (d.eval M.toElgotModel x.1) (k.eval M.toElgotModel x.2.1)) (h.eval M.toElgotModel x.2.2)
  dsimp only [Command.eval,Command.evalIn]
  simp only [Cover.thinDiagL,Cover.thinDiagR,Thin.idComp]
  change M.Rel (execute ((w.split (z.split ρ).1).1, (w.split (z.split ρ).1).2,
      (z.split ρ).2)) _
  rw [Sep.splitAssoc w z ρ]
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
      ((Command.join (.cut p (Cover.allRight Γ).flip .covar) (.allRight _) w
        (.muTilde (.cut (.prim f .var) (.left (Cover.allRight Δ)) k))).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval, Command.evalIn, Consumer.eval, Consumer.evalIn, Sep.split]
  rw [Sep.splitFlip, Cover.splitAllRight,Cover.thinAllRight,Thin.idComp]
  apply M.symm
  apply M.trans (M.retBind _ _)
  dsimp only [Sum.elim]
  rw [Cover.splitAllRight]
  exact M.refl _

/-- Exchange the offered value with the first retained input. Routing at
the boundary leaves the body of the consumer untouched. -/
def Consumer.turn (k : Consumer L A D (B :: Γ)) : Consumer L B D (A :: Γ) :=
  .muTilde (.cut .var (.right (.left (Cover.allRight Γ))) k)

private theorem Consumer.evalTurnIn {F : Ctx L.Base} (N : ElgotModel L) (k : Consumer L A D (B :: Γ))
    (i : Thin D F) (ρ : Env N.ValBase Γ) (a : Val N.ValBase A) (b : Val N.ValBase B) :
    k.turn.evalIn N i ⟨a, ρ⟩ b = k.evalIn N i ⟨b, ρ⟩ a := by
  dsimp only [turn, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn, Sep.split]
  rw [Cover.splitAllRight]
  rfl

private theorem Consumer.evalTurn (N : ElgotModel L) (k : Consumer L A D (B :: Γ))
    (ρ : Env N.ValBase Γ) (a : Val N.ValBase A) (b : Val N.ValBase B) :
    k.turn.eval N ⟨a, ρ⟩ b = k.eval N ⟨b, ρ⟩ a := by
  dsimp only [turn, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn, Sep.split]
  rw [Cover.splitAllRight]
  rfl

/-- Compute the first retained input inside the selected alternative. -/
def Consumer.sinkPure (k : Consumer L A D (T :: Ξ)) (p : Producer L T Γ)
    (w : Cover Γ Ξ Θ) : Consumer L A D Θ :=
  .muTilde (.cut p (.right w) k.turn)

/-- Sink the cut into both uses, distributing its inputs over distinct arm supports. -/
theorem Command.cutCase {U W D₁ D₂ : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum A B) Δ) (z : Cover Δ Ξ Θ)
    (l : Consumer L A D₁ (T :: U)) (e : Cover D₁ D₂ D) (c : Cover U W Ξ) (r : Consumer L B D₂ (T :: W)) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    let u := Cover.distribute a.2.2 c
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l e (.both c) r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum (l.sinkPure p u.2.2.1) e u.2.2.2.2 (r.sinkPure p u.2.2.2.1))).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    (l.caseSum e (.both c) r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  have h := Cover.splitDistribute a.2.2 c b.2
  dsimp only [run, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn, Sep.split]
  cases q.eval M.toModel b.1 with
  | inl x =>
    refine (congrArg (fun y : Env M.ValBase Γ × Env M.ValBase U =>
      l.evalIn M.toElgotModel (e.thinLeft.comp (.id D)) (p.eval M.toModel y.1, y.2) x) (congrArg Prod.fst h)).trans ?_
    exact (Consumer.evalTurnIn _ _ _ _ _ _).symm
  | inr y =>
    refine (congrArg (fun x : Env M.ValBase Γ × Env M.ValBase W =>
      r.evalIn M.toElgotModel (e.thinRight.comp (.id D)) (p.eval M.toModel x.1, x.2) y) (congrArg Prod.snd h)).trans ?_
    exact (Consumer.evalTurnIn _ _ _ _ _ _).symm

/-- Only the left arm receives the producer. -/
theorem Command.cutCaseLeft {U W D₁ D₂ : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum A B) Δ) (z : Cover Δ Ξ Θ)
    (l : Consumer L A D₁ (T :: U)) (e : Cover D₁ D₂ D) (c : Cover U W Ξ) (r : Consumer L B D₂ W) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    let o := Cover.overlapping.assocLeftOuter (fun _ => a.2.2) (fun _ => c)
    let i := Cover.overlapping.assocLeftInner (fun _ => a.2.2) (fun _ => c)
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l e (.left c) r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum (l.sinkPure p o) e i r)).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    (l.caseSum e (.left c) r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  let step := fun x : Env M.ValBase Γ × Env M.ValBase U × Env M.ValBase W =>
    Sum.elim (l.evalIn M.toElgotModel (e.thinLeft.comp (.id D)) (p.eval M.toModel x.1, x.2.1)) (r.evalIn M.toElgotModel (e.thinRight.comp (.id D)) x.2.2)
      (q.eval M.toModel b.1)
  refine (congrArg step (a.2.2.splitAssocLeft c b.2)).trans ?_
  dsimp only [step, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn]
  cases q.eval M.toModel b.1 with
  | inl => exact (Consumer.evalTurnIn _ _ _ _ _ _).symm
  | inr => rfl

/-- Only the right arm receives the producer. -/
theorem Command.cutCaseRight {U W D₁ D₂ : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum A B) Δ) (z : Cover Δ Ξ Θ)
    (l : Consumer L A D₁ U) (e : Cover D₁ D₂ D) (c : Cover U W Ξ) (r : Consumer L B D₂ (T :: W)) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    let u := a.2.2.swapOuter c
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l e (.right c) r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum l e u.2.1 (r.sinkPure p u.2.2))).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    (l.caseSum e (.right c) r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  let step := fun x : Env M.ValBase Γ × Env M.ValBase U × Env M.ValBase W =>
    Sum.elim (l.evalIn M.toElgotModel (e.thinLeft.comp (.id D)) x.2.1) (r.evalIn M.toElgotModel (e.thinRight.comp (.id D)) (p.eval M.toModel x.1, x.2.2))
      (q.eval M.toModel b.1)
  refine (congrArg step (a.2.2.splitSwapOuter c b.2)).trans ?_
  dsimp only [step, Consumer.eval, Consumer.evalIn, Command.eval, Command.evalIn]
  cases q.eval M.toModel b.1 with
  | inl => rfl
  | inr => exact (Consumer.evalTurnIn _ _ _ _ _ _).symm

/-- Exchange two independent discriminants. Each of the four consumers
still receives its branch payloads in the original order. -/
theorem Command.caseComm (p : Producer L (.sum A B) Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum C E) Δ) (z : Cover Δ Ξ Θ)
    (ll : Consumer L C D (A :: Ξ)) (lr : Consumer L E D (A :: Ξ))
    (rl : Consumer L C D (B :: Ξ)) (rr : Consumer L E D (B :: Ξ)) (ρ : Env M.ValBase Ω) :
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
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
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
theorem Command.factorJoin {D₃ D₄ : Ctx L.Base}
    (p : Producer L (.sum A B) Γ) (w : Cover Γ Δ Θ)
    (arms : JoinArms L A B T D₃ Δ) (o : Cover D₃ D₄ D)
    (z : Cover Θ Ξ Ω) (k : Consumer L T D₄ Ξ) (ρ : Env M.ValBase Ω) :
    let a := w.assoc z
    let b := Cover.distribute a.2.2.flip arms.inputs
    let t := Cover.distribute o.flip arms.exits
    M.Rel ((Command.cut p a.2.1 (.caseSum (arms.left.followWith t.2.2.1.flip b.2.2.1.flip k) t.2.2.2.2 b.2.2.2.2
        (arms.right.followWith t.2.2.2.1.flip b.2.2.2.1.flip k))).eval M.toElgotModel ρ)
      ((Command.join (.cut p w (.caseSum arms.left (.both arms.exits) arms.inputs arms.right)) o z k).eval M.toElgotModel ρ) :=
  M.symm (Command.joinCase M p w arms o z k ρ)

/-! ## Independence of two effectful steps -/

/-- The particular operands commute when *every* continuation receiving
the two results in logical order relates the two schedules. -/
def LawfulModel.Commutes (M : LawfulModel.{s,p,e,v,c} L) (op₁ : L.Eff A B) (a₁ : Val M.ValBase A)
    (op₂ : L.Eff C E) (a₂ : Val M.ValBase C) : Prop :=
  ∀ {X : Type v} (k : Val M.ValBase B → Val M.ValBase E → M.Comp X),
    M.Rel (M.effOp op₁ a₁ fun b => M.effOp op₂ a₂ (k b))
      (M.effOp op₂ a₂ fun e => M.effOp op₁ a₁ fun b => k b e)

private def performAt (op : L.Eff A B) (p : Producer L A Γ) (w : Cover Γ Δ Θ)
    (body : Thinned (Command L D) (B :: Δ)) : Thinned (Command L D) Θ :=
  let k := bindOne body
  let v := w.thinR k.thin
  ⟨_, v.2.1, .perform op p v.2.2 k.term⟩

private theorem evalPerformAt (N : ElgotModel L) (op : L.Eff A B) (p : Producer L A Γ)
    (w : Cover Γ Δ Θ) (body : Thinned (Command L D) (B :: Δ)) (ρ : Env N.ValBase Θ) :
    let d := performAt op p w body
    d.term.eval N (d.thin.select ρ) = N.effOp op (p.eval N.toModel (w.split ρ).1)
      (fun b => body.term.eval N (body.thin.select (b, (w.split ρ).2))) := by
  dsimp only [performAt, Command.eval, Command.evalIn]
  rw [Cover.selectThinR]
  cases body with
  | mk _ i d => cases i <;> rfl

/-- Move the independent requests, renaming the replies in their common continuation. -/
def Command.swapPerform (op₁ : L.Eff A B) (p : Producer L A Γ)
    (op₂ : L.Eff C E) (q : Producer L C Δ) (w : Cover Γ Θ Ω) (z : Cover Δ Ξ Θ)
    (body : Command L D (E :: B :: Ξ)) : Thinned (Command L D) Ω :=
  let a := w.swapOuter z
  performAt op₂ q a.2.1 (performAt op₁ p (.right a.2.2) (hsubC body (.swapTop E B Ξ)))

/-- Neither operand depends on the other reply. Both may read one input.
Reordering effects
also requires the model's commutation law at the two actual arguments. -/
theorem Command.performComm (op₁ : L.Eff A B) (p : Producer L A Γ) (w : Cover Γ Θ Ω)
    (op₂ : L.Eff C E) (q : Producer L C Δ) (z : Cover Δ Ξ Θ)
    (body : Command L D (E :: B :: Ξ)) (ρ : Env M.ValBase Ω)
    (comm : M.Commutes op₁ (p.eval M.toModel (w.split ρ).1)
      op₂ (q.eval M.toModel (z.split (w.split ρ).2).1)) :
    let d := swapPerform op₁ p op₂ q w z body
    M.Rel ((Command.perform op₁ p w (.muTilde
      (.perform op₂ q (.right z) (.muTilde body)))).eval M.toElgotModel ρ)
      (d.term.eval M.toElgotModel (d.thin.select ρ)) := by
  let a := w.swapOuter z
  let t := hsubC body (.swapTop E B Ξ)
  dsimp only [swapPerform]
  rw [evalPerformAt]
  refine M.trans (comm (fun b e => body.eval M.toElgotModel ⟨e, b, (z.split (w.split ρ).2).2⟩)) ?_
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    M.effOp op₂ (q.eval M.toModel x.2.1) fun e =>
      M.effOp op₁ (p.eval M.toModel x.1) fun b => t.term.eval M.toElgotModel (t.thin.select (b, e, x.2.2))
  refine M.trans ?_ (M.trans (M.ofEq (congrArg run (w.splitSwapOuter z ρ))) ?_)
  · refine M.effOpCongr _ _ fun e => M.effOpCongr _ _ fun b => ?_
    have h := hsubC_sound M body (.swapTop E B Ξ) ⟨b, e, (z.split (w.split ρ).2).2⟩
    rw [HSub.envSwapTop] at h
    exact h
  · refine M.effOpCongr _ _ fun e => M.ofEq ?_
    exact (evalPerformAt M.toElgotModel op₁ p (.right a.2.2) t (e, (a.2.1.split ρ).2)).symm

end Rewrites

section Iteration
variable {L : Sig.{s,p,e}} {A B T : Ty L.Base} {Γ Δ Θ Ξ Ω Ψ D : Ctx L.Base}
  (M : LawfulElgotModel.{s,p,e,v,c} L)

/-- One step. A break bypasses the residual loop, which reads the same inputs. -/
theorem Command.loopUnfold (p : Producer L A Γ) (w : Cover Γ Δ Θ) (k : Consumer L A (A :: D) Δ)
    (ρ : Env M.ValBase Θ) :
    M.Rel ((Command.loop p w k).eval M.toElgotModel ρ)
      ((Command.join (.cut p w k) (.diag _) w.thinRight.cover
        (.muTilde (.loop .var (.left (Cover.allRight Δ)) k))).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval, Command.evalIn, Consumer.eval, Consumer.evalIn, Sep.split]
  rw [Cover.thinDiagL,Cover.thinDiagR]
  repeat rw [Thin.idComp]
  rw [Thin.splitCover, Cover.selectRight, Cover.splitAllRight]
  exact M.iterFix _ _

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
  dsimp only [Consumer.twice,Consumer.eval,Consumer.evalIn,Command.evalIn,Sep.split]
  simp only [Cover.splitAllRight,Cover.splitDiag,Cover.thinLeft,Cover.thinRight,
    Cover.thinDiagL,Cover.thinDiagR,Thin.comp,Thin.idComp]
  unfold resume
  refine M.trans ?_ (M.symm (M.trans (M.bindCongr (k.evalThin M (.keep (.skip (.id D))) _ x)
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

/-- A pure state map commutes with each step, including its break exit. -/
theorem Command.loopUniform (p : Producer L B Γ) (q : Producer L A Γ) (w : Cover Γ Δ Θ)
    (k : Consumer L A (A :: D) Δ) (l : Consumer L B (B :: D) Δ)
    (h : Val M.ValBase B → Val M.ValBase A) (ρ : Env M.ValBase Θ)
    (init : q.eval M.toModel (w.split ρ).1 = h (p.eval M.toModel (w.split ρ).1))
    (step : ∀ x, M.Rel (k.eval M.toElgotModel (w.split ρ).2 (h x))
      (M.bind (l.eval M.toElgotModel (w.split ρ).2 x) (fun z => M.ret (Sum.map h id z)))) :
    M.Rel ((Command.loop q w k).eval M.toElgotModel ρ)
      ((Command.loop p w l).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval, Command.evalIn]
  rw [init]
  exact M.iterUniform _ _ h step _

/-- Hoisting and sinking of a pure computation on loop inputs is substitution:
the left side recomputes `q` wherever the body reads it, the right side computes it once. -/
theorem Command.loopHoist (q : Producer L T Ξ) (z : Cover Ξ Θ Ω)
    (p : Producer L A Γ) (w : Cover Γ Δ (T :: Θ)) (k : Consumer L A (A :: D) Δ)
    (ρ : Env M.ValBase Ω) :
    let d := hsubC (.loop p w k) (.ofCut q z)
    M.Rel (d.term.eval M.toElgotModel (d.thin.select ρ))
      ((Command.cut q z (.muTilde (.loop p w k))).eval M.toElgotModel ρ) :=
  Command.anfPeel M q z (.loop p w k) ρ

/-- Swap the loop's back edge with the exit to be handled. -/

def Route.swapHead (A B : Ty L.Base) (D : Ctx L.Base) : Route L (A :: B :: D) (B :: A :: D) :=
  .cons .var (.right (.left (Cover.allRight D))) ((identity D).lift B)

def Consumer.onBreak (k : Consumer L A (A :: B :: D) Δ) (v : Cover Δ Ξ Ω) (h : Consumer L B D Ξ) :
    Consumer L A (A :: D) Ω :=
  .muTilde (.join (.cut .var (.left (Cover.allRight Δ)) (k.route (Route.swapHead A B D)))
    (.left (.diag _)) (.left v) h)

theorem Command.loopJoin (p : Producer L A Γ) (w : Cover Γ Δ Θ) (k : Consumer L A (A :: B :: D) Δ)
    (z : Cover Θ Ξ Ψ) (h : Consumer L B D Ξ) (ρ : Env M.ValBase Ψ) :
    M.Rel ((Command.join (.loop p w k) (.diag _) z h).eval M.toElgotModel ρ)
      ((Command.loop p (w.assoc z).2.1 (k.onBreak (w.assoc z).2.2 h)).eval M.toElgotModel ρ) := by
  let lhs := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel (M.iter (k.eval M.toElgotModel x.2.1) (p.eval M.toModel x.1))
      (h.eval M.toElgotModel x.2.2)
  have e := w.splitAssoc z ρ
  dsimp only [Command.eval,Command.evalIn]
  simp only [Cover.thinDiagL,Cover.thinDiagR,Thin.idComp]
  change M.Rel (lhs ((w.split (z.split ρ).1).1, (w.split (z.split ρ).1).2, (z.split ρ).2)) _
  dsimp only at e
  rw [e]
  dsimp only [lhs, Command.eval, Command.evalIn, resume]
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
      refine M.trans (h.evalThin M (.skip (.id D)) _ b) (M.bindCongr (M.refl _) ?_)
      intro t
      dsimp only [Thin.injectExit]
      rw [Thin.injectExitId]
      exact M.refl _
    | inr u =>
      have eq : (Route.swapHead A B D).send M.toModel (.inr (.inr u)) = Sum.inr (.inr u) :=
        by
          dsimp only [Route.swapHead, Route.send]
          rw [sendThere,Route.sendId]
          dsimp only [Cover.thinRight, Thin.injectExit]
          rw [Cover.thinAllRight, Thin.injectExitId]
      rw [eq]
      exact M.symm (M.retBind _ _)

/-- An operation with empty response cannot resume, even through a join. -/
theorem Command.performAbortJoin (op : L.Eff A .zero) (p : Producer L A Γ)
    (w : Cover Γ Δ Θ) (k : Consumer L B D Δ) (ρ : Env M.ValBase Θ) :
    M.Rel (resume M.toModel ((Command.perform op p (Cover.allRight Γ).flip .absurd).evalIn M.toElgotModel
        (thinEmpty (B :: D)) (w.split ρ).1) (k.eval M.toElgotModel (w.split ρ).2))
      ((Command.perform op p (Cover.allRight Γ).flip .absurd).evalIn
        M.toElgotModel (thinEmpty D) (w.thinLeft.select ρ)) := by
  rw [w.selectLeft]
  refine M.trans (M.effOpBind _ _ _ _) (M.effOpCongr _ _ ?_)
  intro x
  exact PEmpty.elim x

end Iteration
end Sonatina.Sequent
