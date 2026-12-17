import Sonatina.Binding
import Sonatina.Core.Hole

/-!
# Pure producers, Cartesian supports and additive return interfaces

Cartesian supports follow Conor McBride, *Everybody’s Got To Be Somewhere*
(MSFP 2018), §§5–9. The judgment predicates follow A. J. Rouvoet, *Correct by Construction Language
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
    | split {A B D Δ Γ} : Thin Δ [A, B] → Command L D (Δ ++ Γ) → Consumer L (.tensor A B) D Γ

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
private def bindPair {P : Ctx L.Base} (mask : Thin P [A, B]) (r : Thinned (Command L D) (P ++ Δ)) :
    Thinned (Consumer L (.tensor A B) D) Δ :=
  let t := Thin.splitPrefix P r.thin
  ⟨_, t.rest, .split (t.mask.comp mask) (t.eq ▸ r.term)⟩

mutual
  def hsubK {A : Ty L.Base} {D Γ Δ : Ctx L.Base} (k : Consumer L A D Γ) (s : HSub L Γ Δ) : Thinned (Consumer L A D) Δ :=
    s.guard k fun _ =>
      match k with
      | .absurd => ⟨[], s.empty, .absurd⟩
      | .covar i => ⟨[], s.empty, .covar i⟩
      | .muTilde d => bindOne (hsubC d (s.lift _))
      | .drop d =>
        let r := hsubC d s
        ⟨r.supp, r.thin, .drop r.term⟩
      | .caseSum l w r =>
        together Consumer.caseSum (hsubK l (s.restrict w.thinLeft)) (hsubK r (s.restrict w.thinRight))
      | .split m d => bindPair m (hsubC d (s.lifts _))

  def hsubC {D Γ Δ : Ctx L.Base} (d : Command L D Γ) (s : HSub L Γ Δ) : Thinned (Command L D) Δ :=
    s.guard d fun _ =>
      match d with
      | .loop p w k =>
        together Command.loop (hsubP p (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
      | .cut p w k =>
        together Command.cut (hsubP p (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
      | .join d w k =>
        together Command.join (hsubC d (s.restrict w.thinLeft)) (hsubK k (s.restrict w.thinRight))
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
    | _, _, _, .split m d, ρ, x => d.eval M (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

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
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split _ d => d.permits effects loops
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
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split _ d => d.decidePermits effects loops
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
    | _, _, _, .muTilde d | _, _, _, .drop d | _, _, _, .split _ d => d.pureOf no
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
    | _, _, _, .muTilde d, h | _, _, _, .drop d, h | _, _, _, .split _ d, h => d.acyclicOfStraight h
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
    | _, _, _, .muTilde d, h, a | _, _, _, .drop d, h, a | _, _, _, .split _ d, h, a => d.straight h a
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
    | _, _, _, .split m d, h, ρ, x => d.evalAcyclic M h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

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
    | _, _, _, .split m d, h, ρ, x => d.runPure V ops h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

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
    | _, _, _, .split m d, h, ρ, x => d.evalRunPure M h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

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
    | _, _, _, .split m d, h, ρ, x => d.evalOfAcyclic M h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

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
    | _, _, _, .split m d, h, ρ, x => d.evalFold M h (All.append (m.select (x.1, x.2, ⟨⟩)) ρ)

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
    ·
      have ha := hsubP_sound M p (s.restrict w.thinLeft) ρ
      have hb := hsubP_sound M q (s.restrict w.thinRight) ρ
      rw [HSub.envRestrict, Cover.selectLeft] at ha
      rw [HSub.envRestrict, Cover.selectRight] at hb
      dsimp only [together, Producer.eval, Producer.evalVal] at ha hb ⊢
      rw [Thin.selectCoprod, ha, hb]

theorem bindOne_sound (M : ElgotModel L) (r : Thinned (Command L D) (A :: Δ)) (ρ : Env M.ValBase Δ)
    (x : Val M.ValBase A) :
    (bindOne r).term.eval M ((bindOne r).thin.select ρ) x = r.term.eval M (r.thin.select (x, ρ)) := by
  obtain ⟨_, i, d⟩ := r
  cases i <;> rfl


theorem HSub.envLifts (M : Model L) (s : HSub L Γ Δ) (ρ : Env M.ValBase Δ) :
    (P : Ctx L.Base) → (x : Env M.ValBase P) →
    (s.lifts P).env M (All.append x ρ) = All.append x (s.env M ρ)
  | [], _ => rfl
  | _ :: P, x => (HSub.envLift M x.1 (s.lifts P) _).trans (congrArg (x.1, ·) (envLifts M s ρ P x.2))

private theorem bindPair_sound (M : ElgotModel L) {P : Ctx L.Base}
    (mask : Thin P [A, B]) (r : Thinned (Command L D) (P ++ Δ)) (ρ : Env M.ValBase Δ)
    (x : Val M.ValBase A) (y : Val M.ValBase B) :
    (bindPair mask r).term.eval M ((bindPair mask r).thin.select ρ) (x, y) =
      r.term.eval M (r.thin.select (All.append (mask.select (x, y, ⟨⟩)) ρ)) := by
  dsimp only [bindPair, Consumer.eval]
  rw [Thin.selectComp, ← Thin.selectPrefix]
  generalize (Thin.splitPrefix P r.thin).eq = h
  exact evalCast _ _ h
where
  evalCast {X Y : Ctx L.Base} (d : Command L D X) (e : Env M.ValBase X) (h : X = Y) :
      (h ▸ d : Command L D Y).eval M (Eq.rec (motive := fun Z _ => Env M.ValBase Z) e h) = d.eval M e := by
    cases h
    rfl

mutual
  theorem hsubK_sound (M : LawfulElgotModel L) : {A : Ty L.Base} → {D Γ Δ : Ctx L.Base} →
      (k : Consumer L A D Γ) → (s : HSub L Γ Δ) → (ρ : Env M.ValBase Δ) → (x : Val M.ValBase A) →
      M.Rel (k.eval M.toElgotModel (s.env M.toModel ρ) x)
        ((hsubK k s).term.eval M.toElgotModel ((hsubK k s).thin.select ρ) x)
    | _, _, _, _, .absurd, _, _, x => PEmpty.elim x
    | _, _, _, _, .covar _, ⟨_, _, .nil, _, _⟩, _, _ => M.refl _
    | A, _, _, _, .muTilde d, s, ρ, x => by
      refine HSub.guardRec (P := Consumer L _ _) (fun r => M.Rel (Consumer.eval M.toElgotModel (.muTilde d) (s.env M.toModel ρ) x)
        (r.term.eval M.toElgotModel (r.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      ·
        dsimp only
        rw [bindOne_sound]
        have := hsubC_sound M d (s.lift A) (x, ρ)
        rw [HSub.envLift] at this
        exact this
    | _, _, _, _, .drop d, s, ρ, x => by
      refine HSub.guardRec (P := Consumer L _ _) (fun r => M.Rel (Consumer.eval M.toElgotModel (.drop d) (s.env M.toModel ρ) x)
        (r.term.eval M.toElgotModel (r.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      · exact hsubC_sound M d s ρ
    | _, _, _, _, .caseSum l w r, s, ρ, x => by
      refine HSub.guardRec (P := Consumer L _ _) (fun z => M.Rel (Consumer.eval M.toElgotModel (.caseSum l w r) (s.env M.toModel ρ) x)
        (z.term.eval M.toElgotModel (z.thin.select ρ) x)) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      ·
        dsimp only [together, Consumer.eval]
        rw [Thin.selectCoprod]
        cases x with
        | inl x =>
          have ha := hsubK_sound M l (s.restrict w.thinLeft) ρ x
          rw [HSub.envRestrict, Cover.selectLeft] at ha
          exact ha
        | inr x =>
          have hb := hsubK_sound M r (s.restrict w.thinRight) ρ x
          rw [HSub.envRestrict, Cover.selectRight] at hb
          exact hb
    | .tensor A B, _, _, _, .split m d, s, ρ, (x, y) => by
      refine HSub.guardRec (P := Consumer L (.tensor A B) _) (fun r => M.Rel (Consumer.eval M.toElgotModel (.split m d) (s.env M.toModel ρ) (x, y))
        (r.term.eval M.toElgotModel (r.thin.select ρ) (x, y))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      ·
        dsimp only
        rw [bindPair_sound]
        have := hsubC_sound M d (s.lifts _) (All.append (m.select (x, y, ⟨⟩)) ρ)
        rw [HSub.envLifts] at this
        exact this

  theorem hsubC_sound (M : LawfulElgotModel L) : {D Γ Δ : Ctx L.Base} →
      (d : Command L D Γ) → (s : HSub L Γ Δ) → (ρ : Env M.ValBase Δ) →
      M.Rel (d.eval M.toElgotModel (s.env M.toModel ρ))
        ((hsubC d s).term.eval M.toElgotModel ((hsubC d s).thin.select ρ))
    | _, _, _, .loop p w k, s, ρ => by
      refine HSub.guardRec (P := Command L _) (fun r => M.Rel (Command.eval M.toElgotModel (.loop p w k) (s.env M.toModel ρ))
        (r.term.eval M.toElgotModel (r.thin.select ρ))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      ·
        dsimp only [together, Command.eval]
        have ha := hsubP_sound M.toModel p (s.restrict w.thinLeft) ρ
        rw [HSub.envRestrict, Cover.selectLeft] at ha
        rw [Thin.selectCoprod, ha]
        have hb := hsubK_sound M k (s.restrict w.thinRight) ρ
        rw [HSub.envRestrict, Cover.selectRight] at hb
        exact M.iterCongr hb _
    | _, _, _, .cut p w k, s, ρ => by
      refine HSub.guardRec (P := Command L _) (fun r => M.Rel (Command.eval M.toElgotModel (.cut p w k) (s.env M.toModel ρ))
        (r.term.eval M.toElgotModel (r.thin.select ρ))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      ·
        dsimp only [together, Command.eval]
        have ha := hsubP_sound M.toModel p (s.restrict w.thinLeft) ρ
        rw [HSub.envRestrict, Cover.selectLeft] at ha
        rw [Thin.selectCoprod, ha]
        have hb := hsubK_sound M k (s.restrict w.thinRight) ρ
        rw [HSub.envRestrict, Cover.selectRight] at hb
        exact hb _
    | _, _, _, .join d w k, s, ρ => by
      refine HSub.guardRec (P := Command L _) (fun r => M.Rel (Command.eval M.toElgotModel (.join d w k) (s.env M.toModel ρ))
        (r.term.eval M.toElgotModel (r.thin.select ρ))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      ·
        dsimp only [together, Command.eval]
        have ha := hsubC_sound M d (s.restrict w.thinLeft) ρ
        rw [HSub.envRestrict, Cover.selectLeft] at ha
        have hb := hsubK_sound M k (s.restrict w.thinRight) ρ
        rw [HSub.envRestrict, Cover.selectRight] at hb
        rw [Thin.selectCoprod]
        exact M.bindCongr ha fun z => by cases z with
          | inl a => exact hb a
          | inr _ => exact M.refl _
    | _, _, _, .perform op p w k, s, ρ => by
      refine HSub.guardRec (P := Command L _) (fun r => M.Rel (Command.eval M.toElgotModel (.perform op p w k) (s.env M.toModel ρ))
        (r.term.eval M.toElgotModel (r.thin.select ρ))) s _ _ ?_ ?_
      · intro t h
        dsimp only; rw [s.envPassive M.toModel h ρ]; exact M.refl _
      ·
        dsimp only [together, Command.eval]
        have ha := hsubP_sound M.toModel p (s.restrict w.thinLeft) ρ
        rw [HSub.envRestrict, Cover.selectLeft] at ha
        rw [Thin.selectCoprod, ha]
        have hb := hsubK_sound M k (s.restrict w.thinRight) ρ
        rw [HSub.envRestrict, Cover.selectRight] at hb
        exact M.effOpCongr op _ hb
end

section
variable (effects loops : Bool)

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
    | _, _, _, _, .covar _, ⟨_, _, .nil, _, _⟩, h => h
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
    | _, _, _, _, .caseSum l w r, s, h => by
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
    | _, _, _, .join d w k, s, h => by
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
def Command.reduce (d : Command L D Γ) : Thinned (Command L D) Γ :=
  match d with
  | .loop _ _ _ => .full d
  | .join _ _ _ => .full d
  | .perform _ _ _ _ => .full d
  | .cut p w k =>
    match k with
    | .absurd => .full d
    | .covar _ => .full d
    | .muTilde body => letCut p w body
    | .drop body => ⟨_, w.thinRight, body⟩
    | .caseSum l v r =>
      match p with
      | .var => .full d
      | .inl x => selectArm x w v.thinLeft l
      | .inr y => selectArm y w v.thinRight r
      | .prim _ _ => .full d
    | .split mask body =>
      match p with
      | .var => .full d
      | .pair x v y => splitCut x v y w mask body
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
theorem Command.reducePermits (d : Command L D Γ) {effects loops : Bool}
    (h : d.permits effects loops) : d.reduce.term.permits effects loops := by
  cases d with
  | loop | join | perform => exact h
  | cut p w k =>
    cases k with
    | absurd | covar | drop => exact h
    | muTilde body =>
      dsimp only [reduce, letCut]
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
    | caseSum l v r =>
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
    | muTilde d => exact letSound M p w d ρ
    | absurd | covar =>
      dsimp only [reduce, Thinned.full]
      rw [Thin.selectId]
      exact M.refl _
    | split mask d =>
      cases p with
      | var | prim =>
        dsimp only [reduce, Thinned.full]
        rw [Thin.selectId]
        exact M.refl _
      | pair x v y => exact tensorSound M x v y w mask d ρ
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
    | _, _, _, _, .split m d, r => .split m (d.route r)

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
  dsimp only [follow, Consumer.eval, Command.eval, Sep.split]
  rw [Cover.splitAllRight]
  rfl

/-- Distribute the same handler into both arms, sharing its inputs with
each arm's actual support. The arms can use different inputs. -/
theorem Command.joinCase (M : LawfulElgotModel L) {U W : Ctx L.Base}
    (p : Producer L (.sum A B) Γ) (w : Cover Γ Δ Θ)
    (l : Consumer L A (R :: D) U) (v : Cover U W Δ) (r : Consumer L B (R :: D) W)
    (z : Cover Θ Ξ Ω) (k : Consumer L R D Ξ) (ρ : Env M.ValBase Ω) :
    let a := w.assoc z
    let b := Cover.distribute a.2.2.flip v
    M.Rel ((Command.join (.cut p w (.caseSum l v r)) z k).eval M.toElgotModel ρ)
      ((Command.cut p a.2.1 (.caseSum (l.follow b.2.2.1.flip k) b.2.2.2.2
        (r.follow b.2.2.2.1.flip k))).eval M.toElgotModel ρ) := by
  let a := w.assoc z
  let t := a.2.1.split ρ
  let execute := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    resume M.toModel ((l.caseSum v r).eval M.toElgotModel x.2.1 (p.eval M.toModel x.1)) (k.eval M.toElgotModel x.2.2)
  apply M.ofEq
  refine Eq.trans (congrArg execute (w.splitAssoc z ρ)) ?_
  have e := Cover.splitDistribute a.2.2.flip v t.2
  rw [Sep.splitFlip] at e
  dsimp only [execute, Consumer.eval, Command.eval]
  cases p.eval M.toModel (a.2.1.split ρ).1 with
  | inl x =>
    dsimp only [Sum.elim]
    rw [Consumer.evalFollow, Sep.splitFlip]
    exact congrArg (fun pair : Env M.ValBase Ξ × Env M.ValBase U =>
      resume M.toModel (l.eval M.toElgotModel pair.2 x) (k.eval M.toElgotModel pair.1)) (congrArg Prod.fst e)
  | inr y =>
    dsimp only [Sum.elim]
    rw [Consumer.evalFollow, Sep.splitFlip]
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
      ((Command.join (.cut p (Cover.allRight Γ).flip (.covar .here)) w
        (.muTilde (.cut (.prim f .var) (.left (Cover.allRight Δ)) k))).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval, Consumer.eval, Sep.split]
  rw [Sep.splitFlip, Cover.splitAllRight]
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
  dsimp only [turn, Consumer.eval, Command.eval, Sep.split]
  rw [Cover.splitAllRight]
  rfl

/-- Compute the first retained input inside the selected alternative. -/
def Consumer.sinkPure (k : Consumer L A D (T :: Ξ)) (p : Producer L T Γ)
    (w : Cover Γ Ξ Θ) : Consumer L A D Θ :=
  .muTilde (.cut p (.right w) k.turn)

/-- Sink the cut into both uses, distributing its inputs over distinct arm supports. -/
theorem Command.cutCase {U W : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum A B) Δ) (z : Cover Δ Ξ Θ)
    (l : Consumer L A D (T :: U)) (c : Cover U W Ξ) (r : Consumer L B D (T :: W)) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    let u := Cover.distribute a.2.2 c
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l (.both c) r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum (l.sinkPure p u.2.2.1) u.2.2.2.2 (r.sinkPure p u.2.2.2.1))).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    (l.caseSum (.both c) r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  have h := Cover.splitDistribute a.2.2 c b.2
  dsimp only [run, Consumer.eval, Command.eval, Sep.split]
  cases q.eval M.toModel b.1 with
  | inl x =>
    refine (congrArg (fun y : Env M.ValBase Γ × Env M.ValBase U =>
      l.eval M.toElgotModel (p.eval M.toModel y.1, y.2) x) (congrArg Prod.fst h)).trans ?_
    exact (Consumer.evalTurn _ _ _ _ _).symm
  | inr y =>
    refine (congrArg (fun x : Env M.ValBase Γ × Env M.ValBase W =>
      r.eval M.toElgotModel (p.eval M.toModel x.1, x.2) y) (congrArg Prod.snd h)).trans ?_
    exact (Consumer.evalTurn _ _ _ _ _).symm

/-- Only the left arm receives the producer. -/
theorem Command.cutCaseLeft {U W : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum A B) Δ) (z : Cover Δ Ξ Θ)
    (l : Consumer L A D (T :: U)) (c : Cover U W Ξ) (r : Consumer L B D W) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    let o := Cover.overlapping.assocLeftOuter (fun _ => a.2.2) (fun _ => c)
    let i := Cover.overlapping.assocLeftInner (fun _ => a.2.2) (fun _ => c)
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l (.left c) r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum (l.sinkPure p o) i r)).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    (l.caseSum (.left c) r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  let step := fun x : Env M.ValBase Γ × Env M.ValBase U × Env M.ValBase W =>
    Sum.elim (l.eval M.toElgotModel (p.eval M.toModel x.1, x.2.1)) (r.eval M.toElgotModel x.2.2)
      (q.eval M.toModel b.1)
  refine (congrArg step (a.2.2.splitAssocLeft c b.2)).trans ?_
  dsimp only [step, Consumer.eval, Command.eval]
  cases q.eval M.toModel b.1 with
  | inl => exact (Consumer.evalTurn _ _ _ _ _).symm
  | inr => rfl

/-- Only the right arm receives the producer. -/
theorem Command.cutCaseRight {U W : Ctx L.Base} (p : Producer L T Γ) (w : Cover Γ Θ Ω)
    (q : Producer L (.sum A B) Δ) (z : Cover Δ Ξ Θ)
    (l : Consumer L A D U) (c : Cover U W Ξ) (r : Consumer L B D (T :: W)) (ρ : Env M.ValBase Ω) :
    let a := w.swapOuter z
    let u := a.2.2.swapOuter c
    M.Rel ((Command.cut p w (.muTilde (.cut q (.right z) (.caseSum l (.right c) r)))).eval M.toElgotModel ρ)
      ((Command.cut q a.2.1 (.caseSum l u.2.1 (r.sinkPure p u.2.2))).eval M.toElgotModel ρ) := by
  let a := w.swapOuter z
  let b := a.2.1.split ρ
  let run := fun x : Env M.ValBase Γ × Env M.ValBase Δ × Env M.ValBase Ξ =>
    (l.caseSum (.right c) r).eval M.toElgotModel ⟨p.eval M.toModel x.1, x.2.2⟩ (q.eval M.toModel x.2.1)
  apply M.ofEq
  refine (congrArg run (w.splitSwapOuter z ρ)).trans ?_
  let step := fun x : Env M.ValBase Γ × Env M.ValBase U × Env M.ValBase W =>
    Sum.elim (l.eval M.toElgotModel x.2.1) (r.eval M.toElgotModel (p.eval M.toModel x.1, x.2.2))
      (q.eval M.toModel b.1)
  refine (congrArg step (a.2.2.splitSwapOuter c b.2)).trans ?_
  dsimp only [step, Consumer.eval, Command.eval]
  cases q.eval M.toModel b.1 with
  | inl => rfl
  | inr => exact (Consumer.evalTurn _ _ _ _ _).symm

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
  refine Eq.trans ?_ (Eq.trans (congrArg run (Sep.splitSwapOuter w z ρ)) ?_)
  · dsimp only [run, Command.eval, Consumer.eval]
    rw [Cover.splitDiag]
    cases p.eval M.toModel (w.split ρ).1 <;> rfl
  · dsimp only [run, Command.eval, Consumer.eval, Sep.split]
    rw [Cover.splitDiag]
    cases q.eval M.toModel b.1 <;> cases p.eval M.toModel c.1 <;>
      dsimp only [Sum.elim] <;> rw [Cover.splitDiag, Cover.splitDiag] <;>
      exact (Consumer.evalTurn _ _ _ _ _).symm

/-- Factor a common suffix, reversing distribution over the actual input covers. -/
theorem Command.factorJoin {U W : Ctx L.Base}
    (p : Producer L (.sum A B) Γ) (w : Cover Γ Δ Θ)
    (l : Consumer L A (T :: D) U) (v : Cover U W Δ) (r : Consumer L B (T :: D) W)
    (z : Cover Θ Ξ Ω) (k : Consumer L T D Ξ) (ρ : Env M.ValBase Ω) :
    let a := w.assoc z
    let b := Cover.distribute a.2.2.flip v
    M.Rel ((Command.cut p a.2.1 (.caseSum (l.follow b.2.2.1.flip k) b.2.2.2.2
        (r.follow b.2.2.2.1.flip k))).eval M.toElgotModel ρ)
      ((Command.join (.cut p w (.caseSum l v r)) z k).eval M.toElgotModel ρ) :=
  M.symm (Command.joinCase M p w l v r z k ρ)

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
  dsimp only [performAt, Command.eval]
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
      ((Command.join (.cut p w k) w.thinRight.cover
        (.muTilde (.loop .var (.left (Cover.allRight Δ)) k))).eval M.toElgotModel ρ) := by
  dsimp only [Command.eval, Consumer.eval, Sep.split]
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
    let d := hsubC (.loop p w k) (.ofCut q z)
    M.Rel (d.term.eval M.toElgotModel (d.thin.select ρ))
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
