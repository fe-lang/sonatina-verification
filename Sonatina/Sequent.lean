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

universe u x a b i j

namespace Sonatina.Sequent
open Prelude Sonatina.Binding

inductive Ty where
  | one
  | tensor : Ty → Ty → Ty
  | sum : Ty → Ty → Ty

abbrev Ctx := List Ty
abbrev Pred (X : Type u) := X → Type u

scoped instance : PRSA Ctx := Split.disjoint
local infixr:65 " ∗ " => PRSA.Star

inductive Mode where
  | pure
  | eff

/-- Primitives exchange values. A missing key traps at the heap machine.
A present cell of a different type yields the right (unit) response. -/
inductive Op : Ty → Ty → Type where
  | load (A : Ty) (key : Nat) : Op .one (.sum A .one)
  | store {A} (key : Nat) : Op A .one
  | publish {A} : Op A .one

-- Split only the free input occurrences. The return interface is shared
-- by alternatives. Only a pure, single-return command can become a value.
mutual
  inductive Producer : Ty → Pred Ctx where
    | var {A} : Producer A [A]
    | mu {A Γ} : Command .pure [A] Γ → Producer A Γ
    | unit : Producer .one []
    | inl {A B Γ} : Producer A Γ → Producer (.sum A B) Γ
    | inr {A B Γ} : Producer B Γ → Producer (.sum A B) Γ
    | pair {A B Γ Δ Θ} : Producer A Γ → Split Γ Δ Θ → Producer B Δ →
        Producer (.tensor A B) Θ

  inductive Consumer : Mode → Ty → Ctx → Pred Ctx where
    | covar {m A D} : Elem A D → Consumer m A D []
    | muTilde {m A D Γ} : Command m D (A :: Γ) → Consumer m A D Γ
    | drop {m A D Γ} : Command m D Γ → Consumer m A D Γ
    | caseSum {m A B D Γ} : Consumer m A D Γ → Consumer m B D Γ →
        Consumer m (.sum A B) D Γ
    | split {m A B D Γ} : Command m D (A :: B :: Γ) → Consumer m (.tensor A B) D Γ

  inductive Command : Mode → Ctx → Pred Ctx where
    | cut {m A D Γ Δ Θ} : Producer A Γ → Split Γ Δ Θ → Consumer m A D Δ → Command m D Θ
    | join {m A D Γ Δ Θ} : Command m (A :: D) Γ → Split Γ Δ Θ →
        Consumer m A D Δ → Command m D Θ
    | perform {A B D Γ Δ Θ} : Op A B → Producer A Γ → Split Γ Δ Θ →
        Consumer .eff B D Δ → Command .eff D Θ
end

variable {A B R : Ty} {Γ Δ Θ Ω D : Ctx} {m : Mode}

def pair (s : (Producer A ∗ Producer B) Γ) : Producer (.tensor A B) Γ :=
  .pair s.px s.sep s.qx

def cut (s : (Producer A ∗ Consumer m A D) Γ) : Command m D Γ :=
  .cut s.px s.sep s.qx

/-- One producer per free input, with disjoint supports. -/
abbrev Sub : Ctx → Pred Ctx := Stars Producer

/-- Cross a value binder by routing the fresh occurrence to itself. -/
def Sub.lift (A : Ty) (s : Sub Γ Δ) : Sub (A :: Γ) (A :: Δ) :=
  ⟨.var, Split.left (Split.allRight Δ), s⟩

def Sub.identity : (Γ : Ctx) → Sub Γ Γ
  | [] => ⟨⟨rfl⟩⟩
  | x :: Γ => lift x (identity Γ)

/-- Distribute a simultaneous substitution using exactly the split at this node. -/
def Sub.divide : {Γ Δ Θ : Ctx} → Split Γ Δ Θ →
    {Ω : Ctx} → Sub Θ Ω → (Sub Γ ∗ Sub Δ) Ω
  | _, _, _, .nil, Ω, s => ⟨identity [], Split.allRight Ω, s⟩
  | _, _, _, .left w, _, s =>
    PRSA.Star.assocLeft (PRSA.Star.map (fun t => t) (fun r => divide w r) s)
  | _, _, _, .right w, _, s =>
    (PRSA.Star.assocLeft (PRSA.Star.map (fun t => t) (fun r => (divide w r).comm) s)).comm

def Sub.single {x : Ty} (s : Sub [x] Γ) : Producer x Γ :=
  PRSA.Star.elimEmpRight (fun h t => Eq.rec (motive := fun L _ => Producer x L) t h)
    ⟨s.px, s.sep, s.qx.down⟩

mutual
  def Producer.subst : {A : Ty} → {Γ Δ : Ctx} → Producer A Γ → Sub Γ Δ → Producer A Δ
    | _, _, _, .var, s => s.single
    | _, _, _, .mu body, s => .mu (body.subst s)
    | _, _, _, .unit, ⟨⟨rfl⟩⟩ => .unit
    | _, _, _, .inl p, s => .inl (p.subst s)
    | _, _, _, .inr q, s => .inr (q.subst s)
    | _, _, _, .pair p w q, s =>
      let r := Sub.divide w s
      pair ⟨p.subst r.px, r.sep, q.subst r.qx⟩

  def Consumer.subst : {m : Mode} → {A : Ty} → {D Γ Δ : Ctx} →
      Consumer m A D Γ → Sub Γ Δ → Consumer m A D Δ
    | _, _, _, _, _, .covar i, ⟨⟨rfl⟩⟩ => .covar i
    | _, _, _, _, _, .muTilde body, s => .muTilde (body.subst (s.lift _))
    | _, _, _, _, _, .drop d, s => .drop (d.subst s)
    | _, _, _, _, _, .caseSum l r, s => .caseSum (l.subst s) (r.subst s)
    | _, _, _, _, _, .split body, s => .split (body.subst ((s.lift _).lift _))

  def Command.subst : {m : Mode} → {D Γ Δ : Ctx} →
      Command m D Γ → Sub Γ Δ → Command m D Δ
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
def Command.reduce : Command .pure [R] Γ → Command .pure [R] Γ
  | @Command.cut _ _ _ _ Ξ _ (.pair (A := A) (B := B) p w q) z (.split body) =>
    let parts : ((Producer A ∗ Producer B) ∗ Sub Ξ) Γ := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
    body.subst parts.assoc
  | .cut .unit w (.drop d) =>
    Eq.rec (motive := fun Γ _ => Command .pure [R] Γ) d (Split.disjoint.idLeftInv w)
  | .cut (.inl p) w (.caseSum l _) => .cut p w l
  | .cut (.inr q) w (.caseSum _ r) => .cut q w r
  | d => d

/-- Unit, pairs and alternatives are interpreted structurally. -/
def Val : Ty → Type
  | .one => Unit
  | .tensor A B => Val A × Val B
  | .sum A B => Sum (Val A) (Val B)

abbrev Env := All Val

abbrev Cell := Sigma Val

/-- The occurrence is part of the answer, even for equal payload types. -/
structure ExitVal (D : Ctx) where
  {ty : Ty}
  index : Elem ty D
  value : Val ty

def ExitVal.dispatch {X : Type u} (z : ExitVal (A :: D)) (here : Val A → X)
    (there : ExitVal D → X) : X :=
  z.index.consCases (motive := fun B _ => Val B → X) here
    (fun _ i v => there ⟨i, v⟩) z.value

def ExitVal.get (z : ExitVal [A]) : Val A :=
  z.dispatch id (fun e => e.index.ofNil)

structure Request where
  {input output : Ty}
  op : Op input output
  arg : Val input

abbrev Eff : Container where
  Shape := Request
  Pos q := Val q.output

def Answer : Mode → Ctx → Type
  | .pure, D => ExitVal D
  | .eff, D => Container.Free Eff (ExitVal D)

def deliver : (m : Mode) → ExitVal D → Answer m D
  | .pure, z => z
  | .eff, z => .pure z

/-- Only the new head is bound. A tail exit forwards the same occurrence
and payload to the outer interface, skipping the local handler. -/
def resume : (m : Mode) → Answer m (A :: D) → (Val A → Answer m D) → Answer m D
  | .pure, z, k => z.dispatch k id
  | .eff, x, k => x.bind fun z => z.dispatch k .pure

mutual
  def Producer.run : {A : Ty} → {Γ : Ctx} → Producer A Γ → Env Γ → Val A
    | _, _, .var, ρ => ρ.1
    | _, _, .mu d, ρ => ExitVal.get (d.eval ρ)
    | _, _, .unit, _ => ()
    | _, _, .inl p, ρ => Sum.inl (p.run ρ)
    | _, _, .inr q, ρ => Sum.inr (q.run ρ)
    | _, _, .pair p w q, ρ =>
      let r := w.partition ρ
      (p.run r.1, q.run r.2)

  def Consumer.eval : {m : Mode} → {A : Ty} → {D Γ : Ctx} →
      Consumer m A D Γ → Env Γ → Val A → Answer m D
    | m, _, _, _, .covar i, _, x => deliver m ⟨i, x⟩
    | _, _, _, _, .muTilde d, ρ, x => d.eval ⟨x, ρ⟩
    | _, _, _, _, .drop d, ρ, _ => d.eval ρ
    | _, _, _, _, .caseSum l r, ρ, x =>
      match x with
      | .inl a => l.eval ρ a
      | .inr b => r.eval ρ b
    | _, _, _, _, .split d, ρ, x => d.eval ⟨x.1, x.2, ρ⟩

  def Command.eval : {m : Mode} → {D Γ : Ctx} → Command m D Γ → Env Γ → Answer m D
    | _, _, _, .cut p w c, ρ =>
      let r := w.partition ρ
      c.eval r.2 (p.run r.1)
    | m, _, _, .join d w c, ρ =>
      let r := w.partition ρ
      resume m (d.eval r.1) (c.eval r.2)
    | .eff, _, _, .perform op p w c, ρ =>
      let r := w.partition ρ
      Container.Free.request (C := Eff) ⟨op, p.run r.1⟩ (c.eval r.2)
end

def Consumer.run (c : Consumer .pure A [R] Γ) (ρ : Env Γ) (x : Val A) : Val R :=
  ExitVal.get (c.eval ρ x)

def Command.run (d : Command .pure [R] Γ) (ρ : Env Γ) : Val R :=
  ExitVal.get (d.eval ρ)

/-- A pure interaction takes the free inputs and delivers one result. -/
abbrev interaction (R : Ty) (Γ : Ctx) : Container where
  Shape := Env Γ
  Pos _ := Val R

/-- Reuse a command's verification at a hole. The context closes both
fillers under the same admission, which can restrict the environments
where the two commands must agree. -/
def Command.refill {X : Type x} {K : X → Command .pure [R] Γ} {d : Command .pure [R] Γ}
    (S : Container.DepPoly.{_, _, a, b} (interaction R Γ))
    (f : Hole.Factor K d) (replacement : X)
    (same : ∀ ρ : Env Γ, S.Pre ρ → (K f.original).run ρ = (K replacement).run ρ)
    (good : Container.Evidence S d.run) :
    Container.Evidence S (K replacement).run :=
  let tests : Contextual.Tests (Command .pure [R] Γ) (Val R) :=
    ⟨(ρ : Env Γ) × S.Pre ρ, fun i c => c.run i.1⟩
  let agree := f.refill (Δ := tests) (x := replacement) (fun i => same i.1 i.2)
  fun ρ h => Eq.rec (motive := fun v _ => S.Post ρ h v) (good ρ h) (agree ⟨ρ, h⟩)

/-! ## Interpreting simultaneous substitutions -/

/-- Read the replacements for Γ using the environment on their joint support Δ. -/
def Sub.env : {Γ Δ : Ctx} → Sub Γ Δ → Env Δ → Env Γ
  | [], _, _, _ => ⟨⟩
  | _ :: _, _, s, ρ =>
    let r := Split.partition s.sep ρ
    ⟨Producer.run s.px r.1, Sub.env s.qx r.2⟩

namespace Sub

private theorem envLift (x : Ty) (s : Sub Γ Δ) (a : Val x) (ρ : Env Δ) :
    env (lift x s) ⟨a, ρ⟩ = (a, env s ρ) :=
  congrArg (fun r : _ × _ => (a, env s r.2)) (Split.partitionAllRight ρ)

theorem envIdentity : {Γ : Ctx} → (ρ : Env Γ) → env (identity Γ) ρ = ρ
  | [], _ => rfl
  | x :: Γ, ρ => (envLift x (identity Γ) ρ.1 ρ.2).trans
    (congrArg (fun τ => (ρ.1, τ)) (envIdentity ρ.2))

private theorem runTransport {x : Ty} (t : Producer x Γ) (e : Γ = Δ)
    (ρ : Env Γ) :
    Producer.run (Eq.rec (motive := fun L _ => Producer x L) t e)
      (Eq.rec (motive := fun L _ => Env L) ρ e) = t.run ρ := by
  cases e
  rfl

private theorem envSingle {x : Ty} (s : Sub [x] Γ) (ρ : Env Γ) :
    s.single.run ρ = (env s ρ).1 := by
  cases s with
  | @mk a b t w e =>
    obtain ⟨⟨e⟩⟩ := e
    change b = [] at e
    cases e
    exact (congrArg (Producer.run (Eq.rec (motive := fun L _ => Producer x L) t
      (Split.disjoint.idRightInv w))) (Split.partitionEmptyRight w ρ).symm).trans
      (runTransport (x := x) t _ _)

private def both (r : (Sub Γ ∗ Sub Δ) Ω) (ρ : Env Ω) : Env Γ × Env Δ :=
  let z := Split.partition r.sep ρ
  (env r.px z.1, env r.qx z.2)

private theorem bothComm (r : (Sub Γ ∗ Sub Δ) Ω) (ρ : Env Ω) :
    both r.comm ρ = (both r ρ).swap :=
  congrArg (fun z : _ × _ => (env r.qx z.1, env r.px z.2)) (Split.partitionFlip r.sep ρ)

private theorem bothCons {x : Ty} {Ξ : Ctx} (p : Producer x Ξ) (w : Split Ξ Θ Ω)
    (r : (Sub Γ ∗ Sub Δ) Θ) (ρ : Env Ω) :
    let a := w.partition ρ
    let b := both r a.2
    ((p.run a.1, b.1), b.2) =
      both (Γ := x :: Γ) (PRSA.Star.assocLeft (P := Producer x) ⟨p, w, r⟩) ρ :=
  congrArg (fun z : Env Ξ × Env r.left × Env r.right =>
    ((p.run z.1, env r.px z.2.1), env r.qx z.2.2))
    (Split.partitionAssocLeft w r.sep ρ)

/-- Dividing a substitution gives each child the same environment as partitioning
the values of the replacements at the original split. -/
private theorem envDivide : {Γ Δ Θ : Ctx} → (w : Split Γ Δ Θ) →
    {Ω : Ctx} → (s : Sub Θ Ω) → (ρ : Env Ω) →
    w.partition (env s ρ) = both (divide w s) ρ
  | _, _, _, .nil, _, s, ρ =>
    congrArg (fun z : _ × _ => (All.nil (P := Val), env s z.2))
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
      (bothComm (Γ := x :: Δ) (Δ := Γ) (PRSA.Star.assocLeft (P := Producer x)
        ⟨s.px, s.sep, r.comm⟩) ρ).symm

end Sub

/-- The two fresh inputs of a split remain in their binding order. -/
private theorem Sub.envPair (s : Sub Γ Δ) (x : Val A) (y : Val B) (ρ : Env Δ) :
    Sub.env ((s.lift B).lift A) ⟨x, y, ρ⟩ = (x, y, Sub.env s ρ) :=
  (Sub.envLift A (s.lift B) x ⟨y, ρ⟩).trans
    (congrArg (fun τ => (x, τ)) (Sub.envLift B s y ρ))

/-! ## Semantic substitution -/

/-- Pointwise agreement on every reply avoids equality of functions. -/
def Agree : (m : Mode) → Answer m D → Answer m D → Prop
  | .pure, x, y => x = y
  | .eff, x, y => Container.Free.Agreement x y

private theorem agreeRefl (x : Answer m D) : Agree m x x := by
  cases m
  · exact Eq.refl _
  · exact Container.Free.Agreement.refl _

private theorem dispatchAgree {X : Type} {P : X → X → Prop}
    (z : ExitVal (A :: D)) {k l : Val A → X} {f : ExitVal D → X}
    (h : ∀ a, P (k a) (l a)) (r : ∀ x, P x x) :
    P (z.dispatch k f) (z.dispatch l f) := by
  cases z with
  | mk i v =>
    cases i
    · exact h v
    · exact r _

private theorem resumeAgree {x y : Answer m (A :: D)} {k l : Val A → Answer m D}
    (e : Agree m x y) (h : ∀ v, Agree m (k v) (l v)) :
    Agree m (resume m x k) (resume m y l) := by
  cases m with
  | pure =>
    change x = y at e
    cases e
    exact dispatchAgree x (P := Eq) h (fun _ => rfl)
  | eff =>
    exact Container.Free.Agreement.bind e (fun z =>
      dispatchAgree z (P := Container.Free.Agreement) h Container.Free.Agreement.refl)

mutual
  theorem Producer.substSound : {A : Ty} → {Γ Δ : Ctx} → (p : Producer A Γ) →
      (s : Sub Γ Δ) → (ρ : Env Δ) → p.run (s.env ρ) = (p.subst s).run ρ
    | _, _, _, .var, s, ρ => (Sub.envSingle s ρ).symm
    | _, _, _, .mu body, s, ρ => congrArg ExitVal.get (body.evalSubst s ρ)
    | _, _, _, .unit, ⟨⟨rfl⟩⟩, _ => rfl
    | _, _, _, .inl p, s, ρ => congrArg Sum.inl (p.substSound s ρ)
    | _, _, _, .inr q, s, ρ => congrArg Sum.inr (q.substSound s ρ)
    | _, _, _, .pair p w q, s, ρ =>
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      (congrArg (fun z : _ × _ => (p.run z.1, q.run z.2)) (Sub.envDivide w s ρ)).trans
        (Prod.ext (p.substSound r.px a.1) (q.substSound r.qx a.2))

  theorem Consumer.evalSubst : {m : Mode} → {A : Ty} → {D Γ Δ : Ctx} →
      (c : Consumer m A D Γ) → (s : Sub Γ Δ) → (ρ : Env Δ) → (x : Val A) →
      Agree m (c.eval (s.env ρ) x) ((c.subst s).eval ρ x)
    | _, _, _, _, _, .covar _, ⟨⟨rfl⟩⟩, _, _ => agreeRefl _
    | _, A, _, _, _, .muTilde body, s, ρ, x => by
      change Agree _ (body.eval ⟨x, s.env ρ⟩) _
      rw [← Sub.envLift]
      exact body.evalSubst (s.lift A) ⟨x, ρ⟩
    | _, _, _, _, _, .drop d, s, ρ, _ => d.evalSubst s ρ
    | _, _, _, _, _, .caseSum l r, s, ρ, x =>
      match x with
      | .inl a => l.evalSubst s ρ a
      | .inr b => r.evalSubst s ρ b
    | _, .tensor A B, _, _, _, .split body, s, ρ, x => by
      change Agree _ (body.eval ⟨x.1, x.2, s.env ρ⟩) _
      erw [← Sub.envPair (A := A) (B := B) s x.1 x.2 ρ]
      exact body.evalSubst ((s.lift B).lift A) ⟨x.1, x.2, ρ⟩

  theorem Command.evalSubst : {m : Mode} → {D Γ Δ : Ctx} →
      (d : Command m D Γ) → (s : Sub Γ Δ) → (ρ : Env Δ) →
      Agree m (d.eval (s.env ρ)) ((d.subst s).eval ρ)
    | _, _, _, _, .cut p w c, s, ρ => by
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      dsimp only [Command.eval]
      rw [Sub.envDivide]
      dsimp only [Sub.both]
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
      rw [Producer.substSound]
      exact Container.Free.Agreement.request _ (c.evalSubst r.qx a.2)
end

theorem Consumer.substSound (c : Consumer .pure A [R] Γ) (s : Sub Γ Δ)
    (ρ : Env Δ) (x : Val A) : c.run (s.env ρ) x = (c.subst s).run ρ x :=
  congrArg ExitVal.get (c.evalSubst s ρ x)

theorem Command.substSound (d : Command .pure [R] Γ) (s : Sub Γ Δ)
    (ρ : Env Δ) : d.run (s.env ρ) = (d.subst s).run ρ :=
  congrArg ExitVal.get (d.evalSubst s ρ)

/-! ## Soundness of principal cuts -/

private theorem unitSound (d : Command .pure [R] Γ) (e : Γ = Δ) (ρ : Env Γ) (σ : Env Δ)
    (h : Eq.rec (motive := fun L _ => Env L) ρ e = σ) :
    d.run ρ = (Eq.rec (motive := fun Γ _ => Command .pure [R] Γ) d e).run σ := by
  cases e
  cases h
  rfl

private theorem tensorSound {Ξ : Ctx} (p : Producer A Γ) (w : Split Γ Δ Θ) (q : Producer B Δ)
    (z : Split Θ Ξ Ω) (body : Command .pure [R] (A :: B :: Ξ)) (ρ : Env Ω) :
    let d := Command.cut (.pair p w q) z (.split body)
    d.run ρ = d.reduce.run ρ :=
  let parts : ((Producer A ∗ Producer B) ∗ Sub Ξ) Ω := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
  let a := z.partition ρ
  let b := w.partition a.1
  let applyBody := fun r : Env Γ × Env Δ × Env Ξ =>
    body.run ⟨p.run r.1, q.run r.2.1, Sub.env (Sub.identity Ξ) r.2.2⟩
  calc
    _ = applyBody (b.1, b.2, a.2) :=
      congrArg (fun τ => body.run ⟨p.run b.1, q.run b.2, τ⟩) (Sub.envIdentity a.2).symm
    _ = body.run (Sub.env (Γ := A :: B :: Ξ) parts.assoc ρ) :=
      congrArg applyBody (Split.partitionAssoc w z ρ)
    _ = _ := body.substSound parts.assoc ρ

/-- A root reduction preserves the result for every environment. -/
theorem Command.reduceSound (d : Command .pure [R] Γ) (ρ : Env Γ) :
    d.run ρ = d.reduce.run ρ := by
  cases d with
  | join => rfl
  | cut p z k =>
    cases p with
    | unit =>
      cases k with
      | drop d => exact unitSound d _ _ ρ (Split.partitionEmptyLeft z ρ)
      | covar | muTilde => rfl
    | inl | inr => cases k <;> rfl
    | pair p w q =>
      cases k with
      | split d => exact tensorSound p w q z d ρ
      | covar | muTilde | drop => rfl
    | var | mu => rfl

/-- Carry the postcondition through reduction at the original admission. -/
def Command.reduceVerified (d : Command .pure [R] Γ)
    {S : Container.DepPoly.{_, _, a, b} (interaction R Γ)}
    (good : Container.Evidence S d.run) :
    Container.Evidence S d.reduce.run :=
  Container.Evidence.reindex d.reduceSound good

/-! ## Verifying a pure cut -/

/-- The split sends the producer its inputs. The consumer decodes its answer
with the retained inputs. The interpreter shares the partition across both. -/
def Consumer.lens (c : Consumer .pure A [R] Δ) (w : Split Γ Δ Θ) :
    Container.Hom (interaction R Θ) (interaction A Γ) where
  shape ρ := (w.partition ρ).1
  position ρ := c.run (w.partition ρ).2

theorem Consumer.runCut (c : Consumer .pure A [R] Δ) (w : Split Γ Δ Θ) (p : Producer A Γ) :
    (c.lens w).run p.run = (Command.cut p w c).run := rfl

/-- One action at each admitted input of the enclosing command. -/
abbrev Consumer.Accepts (c : Consumer .pure A [R] Δ) (w : Split Γ Δ Θ)
    (P : Container.DepPoly.{_, _, i, j} (interaction A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction R Θ)) :=
  (c.lens w).Lift S P

/-- At any compatible consumer extension, the premise and conclusion use the
exact same split. The consumer's obligation mentions the producer's contract
and is independent of the choice of implementation satisfying it. -/
def Producer.verifyCut (p : Producer A Γ) :
    PRSA.DWand (fun Θ (s : (Producer A ∗ (fun Δ => Consumer .pure A [R] Δ)) Θ) =>
      {P : Container.DepPoly.{_, _, i, j} (interaction A s.left)} →
      {S : Container.DepPoly.{_, _, a, b} (interaction R Θ)} →
      Container.Evidence P s.px.run →
      s.qx.Accepts s.sep P S →
      Container.Evidence S (cut s).run) p :=
  fun {_ _} _ _ {_ _} good accept ρ h => (accept ρ h).eval good

end Sonatina.Sequent
