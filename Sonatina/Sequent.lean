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

universe u v s o w x a b i j

namespace Sonatina.Sequent
open Prelude Sonatina.Binding

inductive Ty (Base : Type s) where
  | base (a : Base)
  | one
  | tensor : Ty Base → Ty Base → Ty Base
  | sum : Ty Base → Ty Base → Ty Base

/-- Base types, their denotations and operation symbols vary independently. -/
structure Sig.{s₀,v₀,o₀} where
  Base : Type s₀
  ValBase : Base → Type v₀
  Op : Ty Base → Ty Base → Type o₀

/-- The structural fragment has only unit, sums and tensors. -/
abbrev Structural : Sig.{0,0,0} := ⟨Empty, fun _ => Empty, fun _ _ => Empty⟩

abbrev Ctx (Base : Type s) := List (Ty Base)
abbrev Pred (X : Type u) := X → Type w

scoped instance {Base : Type s} : PRSA (Ctx Base) := Split.disjoint
local infixr:65 " ∗ " => PRSA.Star

inductive Mode where
  | pure
  | eff

-- Split only the free input occurrences. The return interface is shared
-- by alternatives. Only a pure, single-return command can become a value.
mutual
  inductive Producer (L : Sig.{s,v,o}) : Ty L.Base → Pred.{_, max s v o} (Ctx L.Base) where
    | var {A} : Producer L A [A]
    | lit {a : L.Base} : L.ValBase a → Producer L (.base a) []
    | mu {A Γ} : Command L .pure [A] Γ → Producer L A Γ
    | unit : Producer L .one []
    | inl {A B Γ} : Producer L A Γ → Producer L (.sum A B) Γ
    | inr {A B Γ} : Producer L B Γ → Producer L (.sum A B) Γ
    | pair {A B Γ Δ Θ} : Producer L A Γ → Split Γ Δ Θ → Producer L B Δ →
        Producer L (.tensor A B) Θ

  inductive Consumer (L : Sig.{s,v,o}) : Mode → Ty L.Base → Ctx L.Base → Pred.{_, max s v o} (Ctx L.Base) where
    | covar {m A D} : Elem A D → Consumer L m A D []
    | muTilde {m A D Γ} : Command L m D (A :: Γ) → Consumer L m A D Γ
    | dup {m A D Γ} : Command L m D (A :: A :: Γ) → Consumer L m A D Γ
    | drop {m A D Γ} : Command L m D Γ → Consumer L m A D Γ
    | caseSum {m A B D Γ} : Consumer L m A D Γ → Consumer L m B D Γ →
        Consumer L m (.sum A B) D Γ
    | split {m A B D Γ} : Command L m D (A :: B :: Γ) → Consumer L m (.tensor A B) D Γ

  inductive Command (L : Sig.{s,v,o}) : Mode → Ctx L.Base → Pred.{_, max s v o} (Ctx L.Base) where
    | cut {m A D Γ Δ Θ} : Producer L A Γ → Split Γ Δ Θ → Consumer L m A D Δ → Command L m D Θ
    | join {m A D Γ Δ Θ} : Command L m (A :: D) Γ → Split Γ Δ Θ →
        Consumer L m A D Δ → Command L m D Θ
    | perform {A B D Γ Δ Θ} : L.Op A B → Producer L A Γ → Split Γ Δ Θ →
        Consumer L .eff B D Δ → Command L .eff D Θ
end

variable {L : Sig.{s,v,o}} {A B R : Ty L.Base} {Γ Δ Θ Ω D : Ctx L.Base} {m : Mode}

def pair (s : (Producer L A ∗ Producer L B) Γ) : Producer L (.tensor A B) Γ :=
  .pair s.px s.sep s.qx

def cut (s : (Producer L A ∗ Consumer L m A D) Γ) : Command L m D Γ :=
  .cut s.px s.sep s.qx

/-- One producer per free input, with disjoint supports. -/
abbrev Sub (L : Sig) := Stars (Producer L)

/-- Cross a value binder by routing the fresh occurrence to itself. -/
def Sub.lift (A : Ty L.Base) (s : Sub L Γ Δ) : Sub L (A :: Γ) (A :: Δ) :=
  ⟨.var, Split.left (Split.allRight Δ), s⟩

def Sub.identity : (Γ : Ctx L.Base) → Sub L Γ Γ
  | [] => ⟨⟨rfl⟩⟩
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
  PRSA.Star.elimEmpRight (fun h t => Eq.rec (motive := fun Λ _ => Producer L x Λ) t h)
    ⟨s.px, s.sep, s.qx.down⟩

mutual
  def Producer.subst : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → Producer L A Γ → Sub L Γ Δ → Producer L A Δ
    | _, _, _, .var, s => s.single
    | _, _, _, .lit x, ⟨⟨rfl⟩⟩ => .lit x
    | _, _, _, .mu body, s => .mu (body.subst s)
    | _, _, _, .unit, ⟨⟨rfl⟩⟩ => .unit
    | _, _, _, .inl p, s => .inl (p.subst s)
    | _, _, _, .inr q, s => .inr (q.subst s)
    | _, _, _, .pair p w q, s =>
      let r := Sub.divide w s
      pair ⟨p.subst r.px, r.sep, q.subst r.qx⟩

  def Consumer.subst : {m : Mode} → {A : Ty L.Base} → {D Γ Δ : Ctx L.Base} →
      Consumer L m A D Γ → Sub L Γ Δ → Consumer L m A D Δ
    | _, _, _, _, _, .covar i, ⟨⟨rfl⟩⟩ => .covar i
    | _, _, _, _, _, .muTilde body, s => .muTilde (body.subst (s.lift _))
    | _, _, _, _, _, .dup d, s => .dup (d.subst ((s.lift _).lift _))
    | _, _, _, _, _, .drop d, s => .drop (d.subst s)
    | _, _, _, _, _, .caseSum l r, s => .caseSum (l.subst s) (r.subst s)
    | _, _, _, _, _, .split body, s => .split (body.subst ((s.lift _).lift _))

  def Command.subst : {m : Mode} → {D Γ Δ : Ctx L.Base} →
      Command L m D Γ → Sub L Γ Δ → Command L m D Δ
    | _, _, _, _, .cut p w c, s =>
      let r := Sub.divide w s
      .cut (p.subst r.px) r.sep (c.subst r.qx)
    | _, _, _, _, .join d w c, s =>
      let r := Sub.divide w s
      .join (d.subst r.px) r.sep (c.subst r.qx)
    | _, _, _, _, .perform op p w c, s =>
      let r := Sub.divide w s
      .perform op (p.subst r.px) r.sep (c.subst r.qx)
end

set_option backward.match.sparseCases false in
/-- One principal pure cut reduction. Joins and other roots stay intact. -/
def Command.reduce : Command L .pure [R] Γ → Command L .pure [R] Γ
  | @Command.cut _ _ _ _ _ Ξ _ (.pair (A := A) (B := B) p w q) z (.split body) =>
    let parts : ((Producer L A ∗ Producer L B) ∗ Sub L Ξ) Γ := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
    body.subst parts.assoc
  | .cut .unit w (.drop d) =>
    Eq.rec (motive := fun Γ _ => Command L .pure [R] Γ) d (Split.disjoint.idLeftInv w)
  | .cut (.inl p) w (.caseSum l _) => .cut p w l
  | .cut (.inr q) w (.caseSum _ r) => .cut q w r
  | d => d

/-- Unit, pairs and alternatives are interpreted structurally. -/
def Val (L : Sig.{s,v,o}) : Ty L.Base → Type v
  | .base a => L.ValBase a
  | .one => PUnit.{v + 1}
  | .tensor A B => Val L A × Val L B
  | .sum A B => Sum (Val L A) (Val L B)

abbrev Env (L : Sig) := All (Val L)

/-- Equal payload types may name distinct exits. The common answer universe
lets both modes use the same eliminator without wrapping pure exits. -/
structure ExitVal (L : Sig.{s,v,o}) (D : Ctx L.Base) : Type (max s v o) where
  {ty : Ty L.Base}
  index : Elem ty D
  value : Val L ty

def ExitVal.dispatch {X : Type u} (z : ExitVal L (A :: D)) (here : Val L A → X)
    (there : ExitVal L D → X) : X :=
  z.index.consCases (motive := fun B _ => Val L B → X) here
    (fun _ i v => there ⟨i, v⟩) z.value

def ExitVal.get (z : ExitVal L [A]) : Val L A :=
  z.dispatch id (fun e => e.index.ofNil)

structure Request (L : Sig) where
  {input output : Ty L.Base}
  op : L.Op input output
  arg : Val L input

abbrev Eff (L : Sig) : Container where
  Shape := Request L
  Pos q := Val L q.output

def Answer (L : Sig.{s,v,o}) : Mode → Ctx L.Base → Type (max s v o)
  | .pure, D => ExitVal L D
  | .eff, D => Container.Free (Eff L) (ExitVal L D)

def deliver : (m : Mode) → ExitVal L D → Answer L m D
  | .pure, z => z
  | .eff, z => .pure z

/-- Only the new head is bound. A tail exit forwards the same occurrence
and payload to the outer interface, skipping the local handler. -/
def resume : (m : Mode) → Answer L m (A :: D) → (Val L A → Answer L m D) → Answer L m D
  | .pure, z, k => z.dispatch k id
  | .eff, x, k => x.bind fun z => z.dispatch k .pure

-- Lean's mutual recursor requires one result universe. Lift only the
-- internal producer result. The public interpretation returns Val directly.
mutual
  private def Producer.value : {A : Ty L.Base} → {Γ : Ctx L.Base} →
      Producer L A Γ → Env L Γ → ULift.{max s o} (Val L A)
    | _, _, .var, ρ => ⟨ρ.1⟩
    | _, _, .mu d, ρ => ⟨ExitVal.get (d.eval ρ)⟩
    | _, _, .lit x, _ => ⟨x⟩
    | _, _, .unit, _ => ⟨⟨⟩⟩
    | _, _, .inl p, ρ => ⟨Sum.inl (p.value ρ).down⟩
    | _, _, .inr q, ρ => ⟨Sum.inr (q.value ρ).down⟩
    | _, _, .pair p w q, ρ =>
      let r := w.partition ρ
      ⟨(p.value r.1).down, (q.value r.2).down⟩

  def Consumer.eval : {m : Mode} → {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      Consumer L m A D Γ → Env L Γ → Val L A → Answer L m D
    | m, _, _, _, .covar i, _, x => deliver m ⟨i, x⟩
    | _, _, _, _, .muTilde d, ρ, x => d.eval ⟨x, ρ⟩
    | _, _, _, _, .dup d, ρ, x => d.eval ⟨x, x, ρ⟩
    | _, _, _, _, .drop d, ρ, _ => d.eval ρ
    | _, _, _, _, .caseSum l r, ρ, x =>
      match x with
      | .inl a => l.eval ρ a
      | .inr b => r.eval ρ b
    | _, _, _, _, .split d, ρ, x => d.eval ⟨x.1, x.2, ρ⟩

  def Command.eval : {m : Mode} → {D Γ : Ctx L.Base} → Command L m D Γ → Env L Γ → Answer L m D
    | _, _, _, .cut p w c, ρ =>
      let r := w.partition ρ
      c.eval r.2 (p.value r.1).down
    | m, _, _, .join d w c, ρ =>
      let r := w.partition ρ
      resume m (d.eval r.1) (c.eval r.2)
    | .eff, _, _, .perform op p w c, ρ =>
      let r := w.partition ρ
      Container.Free.request (C := Eff L) ⟨op, (p.value r.1).down⟩ (c.eval r.2)
end

@[inline] def Producer.run (p : Producer L A Γ) (ρ : Env L Γ) : Val L A :=
  (p.value ρ).down

def Consumer.run (c : Consumer L .pure A [R] Γ) (ρ : Env L Γ) (x : Val L A) : Val L R :=
  ExitVal.get (c.eval ρ x)

def Command.run (d : Command L .pure [R] Γ) (ρ : Env L Γ) : Val L R :=
  ExitVal.get (d.eval ρ)

/-- A pure interaction takes the free inputs and delivers one result. -/
abbrev interaction (L : Sig) (R : Ty L.Base) (Γ : Ctx L.Base) : Container where
  Shape := Env L Γ
  Pos _ := Val L R

/-- Reuse a command's verification at a hole. The context closes both
fillers under the same admission, which can restrict the environments
where the two commands must agree. -/
def Command.refill {X : Type x} {K : X → Command L .pure [R] Γ} {d : Command L .pure [R] Γ}
    (S : Container.DepPoly.{_, _, a, b} (interaction L R Γ))
    (f : Hole.Factor K d) (replacement : X)
    (same : ∀ ρ : Env L Γ, S.Pre ρ → (K f.original).run ρ = (K replacement).run ρ)
    (good : Container.Evidence S d.run) :
    Container.Evidence S (K replacement).run :=
  let tests : Contextual.Tests (Command L .pure [R] Γ) (Val L R) :=
    ⟨(ρ : Env L Γ) × S.Pre ρ, fun i c => c.run i.1⟩
  let agree := f.refill (Δ := tests) (x := replacement) (fun i => same i.1 i.2)
  fun ρ h => Eq.rec (motive := fun v _ => S.Post ρ h v) (good ρ h) (agree ⟨ρ, h⟩)

/-! ## Interpreting simultaneous substitutions -/

/-- Read the replacements for Γ using the environment on their joint support Δ. -/
def Sub.env : {Γ Δ : Ctx L.Base} → Sub L Γ Δ → Env L Δ → Env L Γ
  | [], _, _, _ => ⟨⟩
  | _ :: _, _, s, ρ =>
    let r := Split.partition s.sep ρ
    ⟨Producer.run s.px r.1, Sub.env s.qx r.2⟩

namespace Sub

private theorem envLift (x : Ty L.Base) (s : Sub L Γ Δ) (a : Val L x) (ρ : Env L Δ) :
    env (lift x s) ⟨a, ρ⟩ = (a, env s ρ) :=
  congrArg (fun r : _ × _ => (a, env s r.2)) (Split.partitionAllRight ρ)

theorem envIdentity : {Γ : Ctx L.Base} → (ρ : Env L Γ) → env (identity Γ) ρ = ρ
  | [], _ => rfl
  | x :: Γ, ρ => (envLift x (identity Γ) ρ.1 ρ.2).trans
    (congrArg (fun τ => (ρ.1, τ)) (envIdentity ρ.2))

private theorem runTransport {x : Ty L.Base} (t : Producer L x Γ) (e : Γ = Δ)
    (ρ : Env L Γ) :
    Producer.run (Eq.rec (motive := fun Λ _ => Producer L x Λ) t e)
      (Eq.rec (motive := fun Λ _ => Env L Λ) ρ e) = t.run ρ := by
  cases e
  rfl

private theorem envSingle {x : Ty L.Base} (s : Sub L [x] Γ) (ρ : Env L Γ) :
    s.single.run ρ = (env s ρ).1 := by
  cases s with
  | @mk a b t w e =>
    obtain ⟨⟨e⟩⟩ := e
    change b = [] at e
    cases e
    exact (congrArg (Producer.run (Eq.rec (motive := fun Λ _ => Producer L x Λ) t
      (Split.disjoint.idRightInv w))) (Split.partitionEmptyRight w ρ).symm).trans
      (runTransport (x := x) t _ _)

private def both (r : (Sub L Γ ∗ Sub L Δ) Ω) (ρ : Env L Ω) : Env L Γ × Env L Δ :=
  let z := Split.partition r.sep ρ
  (env r.px z.1, env r.qx z.2)

private theorem bothComm (r : (Sub L Γ ∗ Sub L Δ) Ω) (ρ : Env L Ω) :
    both r.comm ρ = (both r ρ).swap :=
  congrArg (fun z : _ × _ => (env r.qx z.1, env r.px z.2)) (Split.partitionFlip r.sep ρ)

private theorem bothCons {x : Ty L.Base} {Ξ : Ctx L.Base} (p : Producer L x Ξ) (w : Split Ξ Θ Ω)
    (r : (Sub L Γ ∗ Sub L Δ) Θ) (ρ : Env L Ω) :
    let a := w.partition ρ
    let b := both r a.2
    ((p.run a.1, b.1), b.2) =
      both (Γ := x :: Γ) (PRSA.Star.assocLeft (P := Producer L x) ⟨p, w, r⟩) ρ :=
  congrArg (fun z : Env L Ξ × Env L r.left × Env L r.right =>
    ((p.run z.1, env r.px z.2.1), env r.qx z.2.2))
    (Split.partitionAssocLeft w r.sep ρ)

/-- Dividing a substitution gives each child the same environment as partitioning
the values of the replacements at the original split. -/
private theorem envDivide : {Γ Δ Θ : Ctx L.Base} → (w : Split Γ Δ Θ) →
    {Ω : Ctx L.Base} → (s : Sub L Θ Ω) → (ρ : Env L Ω) →
    w.partition (env s ρ) = both (divide w s) ρ
  | _, _, _, .nil, _, s, ρ =>
    congrArg (fun z : _ × _ => (All.nil (P := Val L), env s z.2))
      (Split.partitionAllRight ρ).symm
  | _, _, _, .left (x := x) w, _, s, ρ =>
    let a := Split.partition s.sep ρ
    let v := Producer.run s.px a.1
    (congrArg (fun z : _ × _ => ((v, z.1), z.2)) (envDivide w s.qx a.2)).trans
      (bothCons (x := x) s.px s.sep (divide w s.qx) ρ)
  | Γ, _ :: Δ, _, .right (x := x) w, _, s, ρ =>
    let a := Split.partition s.sep ρ
    let v := Producer.run s.px a.1
    let r := divide w s.qx
    let ih := (congrArg Prod.swap (envDivide w s.qx a.2)).trans
      (bothComm r a.2).symm
    let step := (congrArg (fun z : _ × _ => ((v, z.1), z.2)) ih).trans
      (bothCons (x := x) s.px s.sep r.comm ρ)
    (congrArg Prod.swap step).trans
      (bothComm (Γ := x :: Δ) (Δ := Γ) (PRSA.Star.assocLeft (P := Producer L x)
        ⟨s.px, s.sep, r.comm⟩) ρ).symm

end Sub

/-- The two fresh inputs of a split remain in their binding order. -/
private theorem Sub.envPair (s : Sub L Γ Δ) (x : Val L A) (y : Val L B) (ρ : Env L Δ) :
    Sub.env ((s.lift B).lift A) ⟨x, y, ρ⟩ = (x, y, Sub.env s ρ) :=
  (Sub.envLift A (s.lift B) x ⟨y, ρ⟩).trans
    (congrArg (fun τ => (x, τ)) (Sub.envLift B s y ρ))

/-! ## Semantic substitution -/

/-- Pointwise agreement on every reply avoids equality of functions. -/
def Agree (L : Sig) {D : Ctx L.Base} : (m : Mode) → Answer L m D → Answer L m D → Prop
  | .pure, x, y => x = y
  | .eff, x, y => Container.Free.Agreement x y

private theorem agreeRefl (x : Answer L m D) : Agree L m x x := by
  cases m
  · exact Eq.refl _
  · exact Container.Free.Agreement.refl _

private theorem dispatchAgree {X : Type u} {P : X → X → Prop}
    (z : ExitVal L (A :: D)) {k l : Val L A → X} {f : ExitVal L D → X}
    (h : ∀ a, P (k a) (l a)) (r : ∀ x, P x x) :
    P (z.dispatch k f) (z.dispatch l f) := by
  cases z with
  | mk i v =>
    cases i
    · exact h v
    · exact r _

private theorem resumeAgree {x y : Answer L m (A :: D)} {k l : Val L A → Answer L m D}
    (e : Agree L m x y) (h : ∀ v, Agree L m (k v) (l v)) :
    Agree L m (resume m x k) (resume m y l) := by
  cases m with
  | pure =>
    change x = y at e
    cases e
    exact dispatchAgree x (P := Eq) h (fun _ => rfl)
  | eff =>
    exact Container.Free.Agreement.bind e (fun z =>
      dispatchAgree z (P := Container.Free.Agreement) h Container.Free.Agreement.refl)

mutual
  theorem Producer.substSound : {A : Ty L.Base} → {Γ Δ : Ctx L.Base} → (p : Producer L A Γ) →
      (s : Sub L Γ Δ) → (ρ : Env L Δ) → p.run (s.env ρ) = (p.subst s).run ρ
    | _, _, _, .var, s, ρ => (Sub.envSingle s ρ).symm
    | _, _, _, .mu body, s, ρ => congrArg ExitVal.get (body.evalSubst s ρ)
    | _, _, _, .lit _, ⟨⟨rfl⟩⟩, _ => rfl
    | _, _, _, .unit, ⟨⟨rfl⟩⟩, _ => rfl
    | _, _, _, .inl p, s, ρ => congrArg Sum.inl (p.substSound s ρ)
    | _, _, _, .inr q, s, ρ => congrArg Sum.inr (q.substSound s ρ)
    | _, _, _, .pair p w q, s, ρ =>
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      (congrArg (fun z : _ × _ => (p.run z.1, q.run z.2)) (Sub.envDivide w s ρ)).trans
        (Prod.ext (p.substSound r.px a.1) (q.substSound r.qx a.2))

  theorem Consumer.evalSubst : {m : Mode} → {A : Ty L.Base} → {D Γ Δ : Ctx L.Base} →
      (c : Consumer L m A D Γ) → (s : Sub L Γ Δ) → (ρ : Env L Δ) → (x : Val L A) →
      Agree L m (c.eval (s.env ρ) x) ((c.subst s).eval ρ x)
    | _, _, _, _, _, .covar _, ⟨⟨rfl⟩⟩, _, _ => agreeRefl _
    | _, A, _, _, _, .muTilde body, s, ρ, x => by
      change Agree L _ (body.eval ⟨x, s.env ρ⟩) _
      rw [← Sub.envLift]
      exact body.evalSubst (s.lift A) ⟨x, ρ⟩
    | _, A, _, _, _, .dup d, s, ρ, x => by
      change Agree L _ (d.eval ⟨x, x, s.env ρ⟩) _
      erw [← Sub.envPair (A := A) (B := A) s x x ρ]
      exact d.evalSubst ((s.lift A).lift A) ⟨x, x, ρ⟩
    | _, _, _, _, _, .drop d, s, ρ, _ => d.evalSubst s ρ
    | _, _, _, _, _, .caseSum l r, s, ρ, x =>
      match x with
      | .inl a => l.evalSubst s ρ a
      | .inr b => r.evalSubst s ρ b
    | _, .tensor A B, _, _, _, .split body, s, ρ, x => by
      change Agree L _ (body.eval ⟨x.1, x.2, s.env ρ⟩) _
      erw [← Sub.envPair (A := A) (B := B) s x.1 x.2 ρ]
      exact body.evalSubst ((s.lift B).lift A) ⟨x.1, x.2, ρ⟩

  theorem Command.evalSubst : {m : Mode} → {D Γ Δ : Ctx L.Base} →
      (d : Command L m D Γ) → (s : Sub L Γ Δ) → (ρ : Env L Δ) →
      Agree L m (d.eval (s.env ρ)) ((d.subst s).eval ρ)
    | _, _, _, _, .cut p w c, s, ρ => by
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      dsimp only [Sub.both]
      dsimp only [← Producer.run.eq_def]
      rw [Producer.substSound]
      exact c.evalSubst r.qx a.2 _
    | _, _, _, _, .join d w c, s, ρ => by
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      exact resumeAgree (d.evalSubst r.px a.1) (c.evalSubst r.qx a.2)
    | _, _, _, _, .perform op p w c, s, ρ => by
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      dsimp only [Sub.both]
      dsimp only [← Producer.run.eq_def]
      rw [Producer.substSound]
      exact Container.Free.Agreement.request _ (c.evalSubst r.qx a.2)
end

theorem Consumer.substSound (c : Consumer L .pure A [R] Γ) (s : Sub L Γ Δ)
    (ρ : Env L Δ) (x : Val L A) : c.run (s.env ρ) x = (c.subst s).run ρ x :=
  congrArg ExitVal.get (c.evalSubst s ρ x)

theorem Command.substSound (d : Command L .pure [R] Γ) (s : Sub L Γ Δ)
    (ρ : Env L Δ) : d.run (s.env ρ) = (d.subst s).run ρ :=
  congrArg ExitVal.get (d.evalSubst s ρ)

/-! ## Soundness of principal cuts -/

private theorem unitSound (d : Command L .pure [R] Γ) (e : Γ = Δ) (ρ : Env L Γ) (σ : Env L Δ)
    (h : Eq.rec (motive := fun Λ _ => Env L Λ) ρ e = σ) :
    d.run ρ = (Eq.rec (motive := fun Γ _ => Command L .pure [R] Γ) d e).run σ := by
  cases e
  cases h
  rfl

private theorem tensorSound {Ξ : Ctx L.Base} (p : Producer L A Γ) (w : Split Γ Δ Θ) (q : Producer L B Δ)
    (z : Split Θ Ξ Ω) (body : Command L .pure [R] (A :: B :: Ξ)) (ρ : Env L Ω) :
    let d := Command.cut (.pair p w q) z (.split body)
    d.run ρ = d.reduce.run ρ :=
  let parts : ((Producer L A ∗ Producer L B) ∗ Sub L Ξ) Ω := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
  let a := z.partition ρ
  let b := w.partition a.1
  let applyBody := fun r : Env L Γ × Env L Δ × Env L Ξ =>
    body.run ⟨p.run r.1, q.run r.2.1, Sub.env (Sub.identity Ξ) r.2.2⟩
  calc
    _ = applyBody (b.1, b.2, a.2) :=
      congrArg (fun τ => body.run ⟨p.run b.1, q.run b.2, τ⟩) (Sub.envIdentity a.2).symm
    _ = body.run (Sub.env (Γ := A :: B :: Ξ) parts.assoc ρ) :=
      congrArg applyBody (Split.partitionAssoc w z ρ)
    _ = _ := body.substSound parts.assoc ρ

/-- A root reduction preserves the result for every environment. -/
theorem Command.reduceSound (d : Command L .pure [R] Γ) (ρ : Env L Γ) :
    d.run ρ = d.reduce.run ρ := by
  cases d with
  | join => rfl
  | cut p z k =>
    cases p with
    | unit =>
      cases k with
      | drop d => exact unitSound d _ _ ρ (Split.partitionEmptyLeft z ρ)
      | covar | dup | muTilde => rfl
    | inl | inr => cases k <;> rfl
    | pair p w q =>
      cases k with
      | split d => exact tensorSound p w q z d ρ
      | covar | dup | muTilde | drop => rfl
    | var | lit | mu => rfl

/-- Carry the postcondition through reduction at the original admission. -/
def Command.reduceVerified (d : Command L .pure [R] Γ)
    {S : Container.DepPoly.{_, _, a, b} (interaction L R Γ)}
    (good : Container.Evidence S d.run) :
    Container.Evidence S d.reduce.run :=
  Container.Evidence.reindex d.reduceSound good

/-! ## Verifying a pure cut -/

/-- The split sends the producer its inputs. The consumer decodes its answer
with the retained inputs. The interpreter shares the partition across both. -/
def Consumer.lens (c : Consumer L .pure A [R] Δ) (w : Split Γ Δ Θ) :
    Container.Hom (interaction L R Θ) (interaction L A Γ) where
  shape ρ := (w.partition ρ).1
  position ρ := c.run (w.partition ρ).2

theorem Consumer.runCut (c : Consumer L .pure A [R] Δ) (w : Split Γ Δ Θ) (p : Producer L A Γ) :
    (c.lens w).run p.run = (Command.cut p w c).run := rfl

/-- One action at each admitted input of the enclosing command. -/
abbrev Consumer.Accepts (c : Consumer L .pure A [R] Δ) (w : Split Γ Δ Θ)
    (P : Container.DepPoly.{_, _, i, j} (interaction L A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction L R Θ)) :=
  (c.lens w).Lift S P

/-- At any compatible consumer extension, the premise and conclusion use the
exact same split. The consumer's obligation mentions the producer's contract
and is independent of the choice of implementation satisfying it. -/
def Producer.verifyCut (p : Producer L A Γ) :
    PRSA.DWand (fun Θ (s : (Producer L A ∗ (fun Δ => Consumer L .pure A [R] Δ)) Θ) =>
      {P : Container.DepPoly.{_, _, i, j} (interaction L A s.left)} →
      {S : Container.DepPoly.{_, _, a, b} (interaction L R Θ)} →
      Container.Evidence P s.px.run →
      s.qx.Accepts s.sep P S →
      Container.Evidence S (cut s).run) p :=
  fun {_ _} _ _ {_ _} good accept ρ h => (accept ρ h).eval good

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

def Route.send (r : Route L D E) (z : ExitVal L D) : ExitVal L E :=
  let a := r z.ty z.index
  ⟨a.2.2, a.2.1.run ⟨z.value, ⟨⟩⟩⟩

def mapExit : (m : Mode) → Route L D E → Answer L m D → Answer L m E
  | .pure, r, z => r.send z
  | .eff, r, t => t.map r.send

mutual
  def Consumer.route : {m : Mode} → {A : Ty L.Base} → {D Γ E : Ctx L.Base} →
      Consumer L m A D Γ → Route L D E → Consumer L m A E Γ
    | _, A, _, _, _, .covar i, r =>
      let a := r A i
      .muTilde (.cut a.2.1 (.left .nil) (.covar a.2.2))
    | _, _, _, _, _, .muTilde d, r => .muTilde (d.route r)
    | _, _, _, _, _, .dup d, r => .dup (d.route r)
    | _, _, _, _, _, .drop d, r => .drop (d.route r)
    | _, _, _, _, _, .caseSum l h, r => .caseSum (l.route r) (h.route r)
    | _, _, _, _, _, .split d, r => .split (d.route r)

  def Command.route : {m : Mode} → {D Γ E : Ctx L.Base} →
      Command L m D Γ → Route L D E → Command L m E Γ
    | _, _, _, _, .cut p w c, r => .cut p w (c.route r)
    | _, _, _, _, .join d w c, r => .join (d.route (r.lift _)) w (c.route r)
    | _, _, _, _, .perform op p w c, r => .perform op p w (c.route r)
end

private theorem resumeRoute (r : Route L D E)
    {x : Answer L m (A :: D)} {y : Answer L m (A :: E)}
    {k : Val L A → Answer L m D} {l : Val L A → Answer L m E}
    (h : Agree L m y (mapExit m (r.lift A) x))
    (next : ∀ v, Agree L m (l v) (mapExit m r (k v))) :
    Agree L m (resume m y l) (mapExit m r (resume m x k)) := by
  cases m with
  | pure =>
    change y = _ at h
    subst y
    cases x with
    | mk i v =>
      cases i
      · exact next v
      · rfl
  | eff =>
    change Container.Free.Agreement y (Container.Free.map (r.lift A).send x) at h
    induction x generalizing y with
    | pure z =>
      cases h with
      | pure eq =>
        cases eq
        cases z with
        | mk i v =>
          cases i
          · exact next v
          · exact Container.Free.Agreement.pure rfl
    | request a _ ih =>
      cases h with
      | request _ h' => exact Container.Free.Agreement.request a (fun v => ih v (h' v))

mutual
  theorem Consumer.evalRoute : {m : Mode} → {A : Ty L.Base} → {D Γ E : Ctx L.Base} →
      (c : Consumer L m A D Γ) → (r : Route L D E) → (ρ : Env L Γ) → (x : Val L A) →
      Agree L m ((c.route r).eval ρ x) (mapExit m r (c.eval ρ x))
    | m, _, _, _, _, .covar _, _, _, _ => by
      cases m
      · rfl
      · exact Container.Free.Agreement.pure rfl
    | _, _, _, _, _, .muTilde d, r, ρ, x => d.evalRoute r ⟨x, ρ⟩
    | _, _, _, _, _, .dup d, r, ρ, x => d.evalRoute r ⟨x, x, ρ⟩
    | _, _, _, _, _, .drop d, r, ρ, _ => d.evalRoute r ρ
    | _, _, _, _, _, .caseSum l h, r, ρ, x =>
      match x with
      | .inl a => l.evalRoute r ρ a
      | .inr b => h.evalRoute r ρ b
    | _, _, _, _, _, .split d, r, ρ, x => d.evalRoute r ⟨x.1, x.2, ρ⟩

  theorem Command.evalRoute : {m : Mode} → {D Γ E : Ctx L.Base} →
      (d : Command L m D Γ) → (r : Route L D E) → (ρ : Env L Γ) →
      Agree L m ((d.route r).eval ρ) (mapExit m r (d.eval ρ))
    | _, _, _, _, .cut p w c, r, ρ =>
      let e := w.partition ρ
      c.evalRoute r e.2 (p.run e.1)
    | _, _, _, _, .join d w c, r, ρ =>
      let e := w.partition ρ
      resumeRoute r (d.evalRoute (r.lift _) e.1) (c.evalRoute r e.2)
    | _, _, _, _, .perform op p w c, r, ρ =>
      let e := w.partition ρ
      Container.Free.Agreement.request (C := Eff L) ⟨op, p.run e.1⟩ (c.evalRoute r e.2)
end

/-! ## Binding and sharing local exits -/

variable {Ξ : Ctx L.Base}

/-- Remove a cut's empty consumer support from the following split. -/
def splice {Base : Type s} {X Y Z W : Ctx Base} (w : Split X [] Y) (z : Split Y Z W) :
    Split X Z W :=
  Eq.rec (motive := fun Γ _ => Split Γ Z W) z (Split.disjoint.idRightInv w).symm

private theorem splicePartition (w : Split Γ [] Θ) (z : Split Θ Δ Ω) (ρ : Env L Ω) :
    ((w.partition (z.partition ρ).1).1, (z.partition ρ).2) = (splice w z).partition ρ := by
  have h := Split.partitionEmptyRight w (z.partition ρ).1
  unfold splice
  generalize Split.disjoint.idRightInv w = e at *
  cases e
  exact congrArg (fun v => (v, (z.partition ρ).2)) h

/-- Resuming at the bound exit feeds the producer directly to the handler. -/
theorem Command.joinBeta (p : Producer L A Γ) (w : Split Γ [] Θ) (z : Split Θ Δ Ω)
    (k : Consumer L m A D Δ) (ρ : Env L Ω) :
    Agree L m ((Command.join (.cut p w (.covar .here)) z k).eval ρ)
      ((Command.cut p (splice w z) k).eval ρ) := by
  let applyK := fun r : Env L Γ × Env L Δ => k.eval r.2 (p.run r.1)
  have h := congrArg applyK (splicePartition w z ρ)
  cases m
  · exact h
  · exact Container.Free.Agreement.ofEq h

/-- An outer exit bypasses a handler. Here it has no reserved inputs to discard. -/
theorem Command.joinBypass (p : Producer L B Γ) (i : Elem B D)
    (w : Split Γ [] Θ) (z : Split Θ [] Ω) (k : Consumer L m A D [])
    (ρ : Env L Ω) :
    Agree L m ((Command.join (.cut p w (.covar (.there i))) z k).eval ρ)
      ((Command.cut p (splice w z) (.covar i)).eval ρ) := by
  let send := fun r : Env L Γ × Env L [] => ExitVal.mk (L := L) i (p.run r.1)
  have h := congrArg send (splicePartition w z ρ)
  cases m
  · exact h
  · exact Container.Free.Agreement.ofEq (congrArg Container.Free.pure h)

/-- Bind the head exit of a consumer, retaining the inputs of both handlers. -/
def Consumer.follow (k : Consumer L m A (B :: D) Γ) (w : Split Γ Δ Θ)
    (h : Consumer L m B D Δ) : Consumer L m A D Θ :=
  .muTilde (.join (.cut .var (.left (Split.allRight Γ)) k) (.left w) h)

theorem Consumer.evalFollow (k : Consumer L m A (B :: D) Γ) (w : Split Γ Δ Θ)
    (h : Consumer L m B D Δ) (ρ : Env L Θ) (a : Val L A) :
    (k.follow w h).eval ρ a =
      resume m (k.eval (w.partition ρ).1 a) (h.eval (w.partition ρ).2) := by
  dsimp only [follow, Consumer.eval, Command.eval, Split.partition]
  rw [Split.partitionAllRight]
  rfl

/-- Splitting a shared tail across both alternatives preserves every exit
and request. The split among the three input contexts is reassociated once. -/
theorem Command.joinCase (p : Producer L (.sum A B) Γ) (w : Split Γ Δ Θ)
    (l : Consumer L m A (R :: D) Δ) (r : Consumer L m B (R :: D) Δ)
    (z : Split Θ Ξ Ω) (k : Consumer L m R D Ξ) (ρ : Env L Ω) :
    let a := Split.disjoint.assoc w z
    Agree L m ((Command.join (.cut p w (.caseSum l r)) z k).eval ρ)
      ((Command.cut p a.2.1 (.caseSum (l.follow a.2.2 k) (r.follow a.2.2 k))).eval ρ) := by
  let a := Split.disjoint.assoc w z
  let b := a.2.1.partition ρ
  let execute := fun x : Env L Γ × Env L Δ × Env L Ξ =>
    resume m ((l.caseSum r).eval x.2.1 (p.run x.1)) (k.eval x.2.2)
  have e : execute ((w.partition (z.partition ρ).1).1, (w.partition (z.partition ρ).1).2,
      (z.partition ρ).2) = execute (b.1, (a.2.2.partition b.2).1, (a.2.2.partition b.2).2) :=
    congrArg execute (Split.partitionAssoc w z ρ)
  change Agree L m (execute ((w.partition (z.partition ρ).1).1, (w.partition (z.partition ρ).1).2,
      (z.partition ρ).2)) ((Consumer.caseSum (l.follow a.2.2 k)
    (r.follow a.2.2 k)).eval b.2 (p.run b.1))
  rw [e]
  dsimp only [execute]
  cases p.run b.1 <;> dsimp only [Consumer.eval] <;> rw [Consumer.evalFollow] <;> exact agreeRefl _

/-- Tag the two exits handled by successive joins. Later exits stay distinct. -/
def Route.pack : Route L (A :: B :: D) (.sum A B :: D)
  | _, .here => ⟨_, .inl .var, .here⟩
  | _, .there .here => ⟨_, .inr .var, .here⟩
  | _, .there (.there i) => ⟨_, .var, .there i⟩

/-- Consume unused inputs explicitly on the bypass path. -/
private def dispose (L : Sig) : (Γ : Ctx L.Base) → Command L .pure [.one] Γ
  | [] => .cut .unit .nil (.covar .here)
  | _ :: Γ => .cut .var (.left (Split.allRight Γ)) (.drop (dispose L Γ))

private def bypass (w : Split Γ Δ Θ) (k : Consumer L m B D Δ) : Consumer L m B D Θ :=
  .muTilde (.cut (.mu (dispose L Γ)) (.right w)
    (.drop (.cut .var (.left (Split.allRight Δ)) k)))

private theorem bypassEval (w : Split Γ Δ Θ) (k : Consumer L m B D Δ)
    (ρ : Env L Θ) (x : Val L B) :
    (bypass w k).eval ρ x = k.eval (w.partition ρ).2 x := by
  dsimp only [bypass, Consumer.eval, Command.eval, Split.partition]
  rw [Split.partitionAllRight]
  rfl

/-- Dispatch both local exits. A direct jump to the second one must reach h
even when k never executes. -/
def Consumer.cascade (k : Consumer L m A (B :: D) Γ) (w : Split Γ Δ Θ)
    (h : Consumer L m B D Δ) : Consumer L m (.sum A B) D Θ :=
  .caseSum (k.follow w h) (bypass w h)

private theorem cascadeExit (k : Consumer L m A (B :: D) Γ) (w : Split Γ Δ Θ)
    (h : Consumer L m B D Δ) (ρ : Env L Θ) (v : ExitVal L (A :: B :: D)) :
    resume m (resume m (deliver m v) (k.eval (w.partition ρ).1)) (h.eval (w.partition ρ).2) =
      resume m (deliver m (Route.pack.send v)) ((k.cascade w h).eval ρ) := by
  cases v with
  | mk i x =>
    cases i with
    | here => cases m <;> exact (Consumer.evalFollow k w h ρ x).symm
    | there i =>
      cases i with
      | here => cases m <;> exact (bypassEval w h ρ x).symm
      | there => cases m <;> rfl

private theorem cascadeRun (k : Consumer L m A (B :: D) Γ) (w : Split Γ Δ Θ)
    (h : Consumer L m B D Δ) (ρ : Env L Θ) (x : Answer L m (A :: B :: D))
    {y : Answer L m (.sum A B :: D)} (e : Agree L m y (mapExit m Route.pack x)) :
    Agree L m (resume m (resume m x (k.eval (w.partition ρ).1)) (h.eval (w.partition ρ).2))
      (resume m y ((k.cascade w h).eval ρ)) := by
  cases m with
  | pure =>
    change y = _ at e
    subst y
    exact cascadeExit k w h ρ x
  | eff =>
    change Container.Free.Agreement y (Container.Free.map Route.pack.send x) at e
    induction x generalizing y with
    | pure v =>
      cases e with
      | pure eq =>
        cases eq
        exact Container.Free.Agreement.ofEq (cascadeExit k w h ρ v)
    | request a _ ih =>
      cases e with
      | request _ e => exact Container.Free.Agreement.request a (fun v => ih v (e v))

/-- Reassociate two joins by moving the second inside the first handler.
The tagged bypass arm accounts for direct jumps from d to the second handler. -/
theorem Command.joinAssoc (d : Command L m (A :: B :: D) Γ) (w : Split Γ Δ Θ)
    (k : Consumer L m A (B :: D) Δ) (z : Split Θ Ξ Ω) (h : Consumer L m B D Ξ) (ρ : Env L Ω) :
    let a := Split.disjoint.assoc w z
    Agree L m ((Command.join (.join d w k) z h).eval ρ)
      ((Command.join (d.route Route.pack) a.2.1 (k.cascade a.2.2 h)).eval ρ) := by
  let a := Split.disjoint.assoc w z
  let b := a.2.1.partition ρ
  let execute := fun x : Env L Γ × Env L Δ × Env L Ξ =>
    resume m (resume m (d.eval x.1) (k.eval x.2.1)) (h.eval x.2.2)
  change Agree L m (execute ((w.partition (z.partition ρ).1).1, (w.partition (z.partition ρ).1).2,
      (z.partition ρ).2)) _
  rw [Split.partitionAssoc w z ρ]
  exact cascadeRun k a.2.2 h b.2 (d.eval b.1) (d.evalRoute Route.pack b.1)

end Sonatina.Sequent
