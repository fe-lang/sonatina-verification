import Sonatina.Binding
import Sonatina.Core.Hole
import Sonatina.Resources.IteratedSeparation

/-!
# Linear sequents over a single context of free occurrences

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
open scoped Prelude

inductive Ty where
  | one
  | tensor : Ty → Ty → Ty
  | sum : Ty → Ty → Ty

abbrev Ctx := List Ty
abbrev Pred (X : Type u) := X → Type u

scoped instance : PRSA Ctx := Split.disjoint
local infixr:65 " ∗ " => PRSA.Star

-- Producers use their whole context for inputs. Consumers and commands
-- reserve the head for the result and split only the input tail.
-- Pair and cut store the two terms and the witness of ∗ separately
-- to keep locally bound indices out of nested inductive occurrences.
mutual
  inductive Producer : Ty → Pred Ctx where
    | var {A} : Producer A [A]
    | mu {A Γ} : Command (A :: Γ) → Producer A Γ
    | unit : Producer .one []
    | inl {A B Γ} : Producer A Γ → Producer (.sum A B) Γ
    | inr {A B Γ} : Producer B Γ → Producer (.sum A B) Γ
    | pair {A B Γ Δ Θ} : Producer A Γ → Split Γ Δ Θ → Producer B Δ →
        Producer (.tensor A B) Θ

  inductive Consumer : Ty → Pred Ctx where
    | covar {A} : Consumer A [A]
    | muTilde {A R Γ} : Command (R :: A :: Γ) → Consumer A (R :: Γ)
    | dropUnit {R Γ} : Command (R :: Γ) → Consumer .one (R :: Γ)
    | caseSum {A B R Γ} : Consumer A (R :: Γ) → Consumer B (R :: Γ) →
        Consumer (.sum A B) (R :: Γ)
    | split {A B R Γ} : Command (R :: A :: B :: Γ) → Consumer (.tensor A B) (R :: Γ)

  inductive Command : Pred Ctx where
    | cut {A R Γ Δ Θ} : Producer A Γ → Split Γ Δ Θ → Consumer A (R :: Δ) → Command (R :: Θ)
end

variable {A B R : Ty} {Γ Δ Θ Ω : Ctx}

def pair (s : (Producer A ∗ Producer B) Γ) : Producer (.tensor A B) Γ :=
  .pair s.px s.sep s.qx

def cut (s : (Producer A ∗ (fun Δ => Consumer A (R :: Δ))) Γ) : Command (R :: Γ) :=
  .cut s.px s.sep s.qx

/-- One producer per free input, with disjoint supports. -/
abbrev Sub : Ctx → Pred Ctx := Stars Producer

/-- Cross a value binder by routing the fresh occurrence to itself. -/
def Sub.lift (A : Ty) (s : Sub Γ Δ) : Sub (A :: Γ) (A :: Δ) :=
  ⟨.var, Split.left (Split.allRight Δ), s⟩

def Sub.identity : (Γ : Ctx) → Sub Γ Γ
  | [] => ⟨.refl⟩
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
  PRSA.Star.elimEmpRight (fun h t => Identity.transport (Producer x) h t) ⟨s.px, s.sep, s.qx.down⟩

/-- Structural recursion needs a variable list index. This motive exposes
the head and tail in each constructor case. No consumer or command has
an empty context. -/
abbrev Ctx.withResult {X : Ctx → Type u} {Ω : Ctx} (t : X Ω)
    (P : (R : Ty) → (Γ : Ctx) → X (R :: Γ) → Type x) : Type x :=
  match Ω, t with
  | [], _ => PEmpty
  | R :: Γ, t => P R Γ t

mutual
  def Producer.subst : {A : Ty} → {Γ Δ : Ctx} → Producer A Γ → Sub Γ Δ → Producer A Δ
    | _, _, _, .var, s => s.single
    | _, _, _, .mu body, s => .mu (body.subst s)
    | _, _, _, .unit, ⟨.refl⟩ => .unit
    | _, _, _, .inl p, s => .inl (p.subst s)
    | _, _, _, .inr q, s => .inr (q.subst s)
    | _, _, _, .pair p w q, s =>
      let r := Sub.divide w s
      pair ⟨p.subst r.px, r.sep, q.subst r.qx⟩

  def Consumer.subst : {A : Ty} → {Ω Δ : Ctx} → (c : Consumer A Ω) →
      Ctx.withResult c (fun R Γ _ => Sub Γ Δ → Consumer A (R :: Δ))
    | _, _, Δ, .covar => fun s => match Δ, s with | _, ⟨.refl⟩ => .covar
    | _, _, _, .muTilde body => fun s => .muTilde (body.subst (s.lift _))
    | _, _, _, .dropUnit d => fun s => .dropUnit (d.subst s)
    | _, _, _, .caseSum l r => fun s => .caseSum (l.subst s) (r.subst s)
    | _, _, _, .split body => fun s => .split (body.subst ((s.lift _).lift _))

  def Command.subst : {Ω Δ : Ctx} → (d : Command Ω) →
      Ctx.withResult d (fun R Γ _ => Sub Γ Δ → Command (R :: Δ))
    | _, _, .cut p w c => fun s =>
      let r := Sub.divide w s
      cut ⟨p.subst r.px, r.sep, c.subst r.qx⟩
end

-- Split the cases by producer first. Enumerating the compatible consumers
-- keeps the dependent match free of propositional extensionality.
private def meet : {A : Ty} → {Γ Δ : Ctx} →
    Producer A Γ → Split Γ Δ Θ → Consumer A (R :: Δ) → Command (R :: Θ)
  | _, _, _, .var, w, k => .cut .var w k
  | _, _, _, .mu d, w, k => .cut (.mu d) w k
  | _, _, Ξ, .pair (A := A) (B := B) p w q, z, k =>
    match k with
    | .split body =>
      let parts : ((Producer A ∗ Producer B) ∗ Sub Ξ) Θ := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
      body.subst parts.assoc
    | .covar => .cut (.pair p w q) z .covar
    | .muTilde d => .cut (.pair p w q) z (.muTilde d)
  | _, _, _, .unit, w, k =>
    match k with
    | .dropUnit d => Identity.transport (fun Γ => Command (R :: Γ)) (Split.disjoint.idLeftInv w) d
    | .covar => .cut .unit w .covar
    | .muTilde d => .cut .unit w (.muTilde d)
  | _, _, _, .inl p, w, k =>
    match k with
    | .caseSum l _ => .cut p w l
    | .covar => .cut (.inl p) w .covar
    | .muTilde d => .cut (.inl p) w (.muTilde d)
  | _, _, _, .inr q, w, k =>
    match k with
    | .caseSum _ r => .cut q w r
    | .covar => .cut (.inr q) w .covar
    | .muTilde d => .cut (.inr q) w (.muTilde d)

/-- One principal reduction. Other roots are unchanged. -/
def Command.reduce : {Ω : Ctx} → Command (R :: Ω) → Command (R :: Ω)
  | _, .cut p w c => meet p w c

/-- Unit, pairs and alternatives are interpreted structurally. -/
def Val : Ty → Type
  | .one => Unit
  | .tensor A B => Val A × Val B
  | .sum A B => Sum (Val A) (Val B)

abbrev Env := All Val

mutual
  def Producer.run : {A : Ty} → {Γ : Ctx} → Producer A Γ → Env Γ → Val A
    | _, _, .var, ρ => ρ.1
    | _, _, .mu d, ρ => d.run ρ
    | _, _, .unit, _ => ()
    | _, _, .inl p, ρ => Sum.inl (p.run ρ)
    | _, _, .inr q, ρ => Sum.inr (q.run ρ)
    | _, _, .pair p w q, ρ =>
      let r := w.partition ρ
      (p.run r.1, q.run r.2)

  def Consumer.run : {A : Ty} → {Ω : Ctx} → (c : Consumer A Ω) →
      Ctx.withResult c (fun R Γ _ => Env Γ → Val A → Val R)
    | _, _, .covar => fun _ x => x
    | _, _, .muTilde d => fun ρ x => d.run ⟨x, ρ⟩
    | _, _, .dropUnit d => fun ρ _ => d.run ρ
    | _, _, .caseSum l r => fun ρ x =>
      match x with
      | .inl a => l.run ρ a
      | .inr b => r.run ρ b
    | _, _, .split d => fun ρ x => d.run ⟨x.1, x.2, ρ⟩

  def Command.run : {Ω : Ctx} → (d : Command Ω) →
      Ctx.withResult d (fun R Γ _ => Env Γ → Val R)
    | _, .cut p w c => fun ρ =>
      let r := w.partition ρ
      c.run r.2 (p.run r.1)
end

/-- A pure interaction takes the free inputs and delivers one result. -/
abbrev interaction (R : Ty) (Γ : Ctx) : Container where
  Shape := Env Γ
  Pos _ := Val R

/-- Reuse a command's verification at a hole. The context closes both
fillers under the same admission, which can restrict the environments
where the two commands must agree. -/
def Command.refill {X : Type x} {K : X → Command (R :: Γ)} {d : Command (R :: Γ)}
    (S : Container.DepPoly.{_, _, a, b} (interaction R Γ))
    (f : Hole.Factor K d) (replacement : X)
    (same : (ρ : Env Γ) → S.Pre ρ →
      (K f.original).run ρ ≡ (K replacement).run ρ)
    (good : Container.Evidence S d.run) :
    Container.Evidence S (K replacement).run :=
  let tests : Contextual.Tests (Command (R :: Γ)) (Val R) :=
    ⟨(ρ : Env Γ) × S.Pre ρ, fun i c => c.run i.1⟩
  let agree := f.refill (Δ := tests) (x := replacement) (fun i => same i.1 i.2)
  fun ρ h => Identity.transport (S.Post ρ h) (agree ⟨ρ, h⟩) (good ρ h)

/-! ## Interpreting simultaneous substitutions -/

/-- Read the replacements for Γ using the environment on their joint support Δ. -/
def Sub.env : {Γ Δ : Ctx} → Sub Γ Δ → Env Δ → Env Γ
  | [], _, _, _ => ⟨⟩
  | _ :: _, _, s, ρ =>
    let r := Split.partition s.sep ρ
    ⟨Producer.run s.px r.1, Sub.env s.qx r.2⟩

namespace Sub

private def envLift (x : Ty) (s : Sub Γ Δ) (a : Val x) (ρ : Env Δ) :
    env (lift x s) ⟨a, ρ⟩ ≡ (a, env s ρ) :=
  Identity.cong (fun r : _ × _ => (a, env s r.2)) (Split.partitionAllRight ρ)

def envIdentity : {Γ : Ctx} → (ρ : Env Γ) → env (identity Γ) ρ ≡ ρ
  | [], _ => .refl
  | x :: Γ, ρ => (envLift x (identity Γ) ρ.1 ρ.2).trans
    (Identity.cong (fun τ => (ρ.1, τ)) (envIdentity ρ.2))

private def runTransport {x : Ty} (t : Producer x Γ) (e : Γ ≡ Δ)
    (ρ : Env Γ) :
    Producer.run (Identity.transport (Producer x) e t)
      (Identity.transport Env e ρ) ≡ t.run ρ := by
  cases e
  exact .refl

private def envSingle {x : Ty} (s : Sub [x] Γ) (ρ : Env Γ) :
    s.single.run ρ ≡ (env s ρ).1 := by
  cases s with
  | @mk a b t w e =>
    obtain ⟨e⟩ := e
    change b ≡ [] at e
    cases e
    exact (Identity.cong (Producer.run (Identity.transport (Producer x)
      (Split.disjoint.idRightInv w) t)) (Split.partitionEmptyRight w ρ).symm).trans
      (runTransport (x := x) t _ _)

private def both (r : (Sub Γ ∗ Sub Δ) Ω) (ρ : Env Ω) : Env Γ × Env Δ :=
  let z := Split.partition r.sep ρ
  (env r.px z.1, env r.qx z.2)

private def bothComm (r : (Sub Γ ∗ Sub Δ) Ω) (ρ : Env Ω) :
    both r.comm ρ ≡ (both r ρ).swap :=
  Identity.cong (fun z : _ × _ => (env r.qx z.1, env r.px z.2)) (Split.partitionFlip r.sep ρ)

private def bothCons {x : Ty} {Ξ : Ctx} (p : Producer x Ξ) (w : Split Ξ Θ Ω)
    (r : (Sub Γ ∗ Sub Δ) Θ) (ρ : Env Ω) :
    let a := w.partition ρ
    let b := both r a.2
    ((p.run a.1, b.1), b.2) ≡
      both (Γ := x :: Γ) (PRSA.Star.assocLeft (P := Producer x) ⟨p, w, r⟩) ρ :=
  Identity.cong (fun z : Env Ξ × Env r.left × Env r.right =>
    ((p.run z.1, env r.px z.2.1), env r.qx z.2.2))
    (Split.partitionAssocLeft w r.sep ρ)

/-- Dividing a substitution gives each child the same environment as partitioning
the values of the replacements at the original split. -/
private def envDivide : {Γ Δ Θ : Ctx} → (w : Split Γ Δ Θ) →
    {Ω : Ctx} → (s : Sub Θ Ω) → (ρ : Env Ω) →
    w.partition (env s ρ) ≡ both (divide w s) ρ
  | _, _, _, .nil, _, s, ρ =>
    Identity.cong (fun z : _ × _ => (All.nil (P := Val), env s z.2))
      (Split.partitionAllRight ρ).symm
  | _, _, _, .left (x := x) w, _, s, ρ =>
    let a := Split.partition s.sep ρ
    let v := Producer.run s.px a.1
    (Identity.cong (fun z : _ × _ => ((v, z.1), z.2)) (envDivide w s.qx a.2)).trans
      (bothCons (x := x) s.px s.sep (divide w s.qx) ρ)
  | Γ, _ :: Δ, _, .right (x := x) w, _, s, ρ =>
    let a := Split.partition s.sep ρ
    let v := Producer.run s.px a.1
    let r := divide w s.qx
    let ih := (Identity.cong Prod.swap (envDivide w s.qx a.2)).trans
      (bothComm r a.2).symm
    let step := (Identity.cong (fun z : _ × _ => ((v, z.1), z.2)) ih).trans
      (bothCons (x := x) s.px s.sep r.comm ρ)
    (Identity.cong Prod.swap step).trans
      (bothComm (Γ := x :: Δ) (Δ := Γ) (PRSA.Star.assocLeft (P := Producer x)
        ⟨s.px, s.sep, r.comm⟩) ρ).symm

end Sub

/-- The two fresh inputs of a split remain in their binding order. -/
private def Sub.envPair (s : Sub Γ Δ) (x : Val A) (y : Val B) (ρ : Env Δ) :
    Sub.env ((s.lift B).lift A) ⟨x, y, ρ⟩ ≡ (x, y, Sub.env s ρ) :=
  (Sub.envLift A (s.lift B) x ⟨y, ρ⟩).trans
    (Identity.cong (fun τ => (x, τ)) (Sub.envLift B s y ρ))

/-! ## Semantic substitution -/

mutual
  def Producer.substSound : {A : Ty} → {Γ Δ : Ctx} → (p : Producer A Γ) →
      (s : Sub Γ Δ) → (ρ : Env Δ) → p.run (s.env ρ) ≡ (p.subst s).run ρ
    | _, _, _, .var, s, ρ => (Sub.envSingle s ρ).symm
    | _, _, _, .mu body, s, ρ => body.substSound s ρ
    | _, _, _, .unit, ⟨.refl⟩, _ => .refl
    | _, _, _, .inl p, s, ρ => Identity.cong Sum.inl (p.substSound s ρ)
    | _, _, _, .inr q, s, ρ => Identity.cong Sum.inr (q.substSound s ρ)
    | _, _, _, .pair p w q, s, ρ =>
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      (Identity.cong (fun z : _ × _ => (p.run z.1, q.run z.2)) (Sub.envDivide w s ρ)).trans
        (Identity.cong₂ Prod.mk (p.substSound r.px a.1) (q.substSound r.qx a.2))

  def Consumer.substSound : {A : Ty} → {Ω Δ : Ctx} → (c : Consumer A Ω) →
      Ctx.withResult c (fun _ Γ c => (s : Sub Γ Δ) → (ρ : Env Δ) → (x : Val A) →
        c.run (s.env ρ) x ≡ (c.subst s).run ρ x)
    | _, _, Δ, .covar => fun s => match Δ, s with | _, ⟨.refl⟩ => fun _ _ => .refl
    | A, _, _, .muTilde body => fun s ρ x =>
      (Identity.cong body.run (Sub.envLift A s x ρ).symm).trans
        (body.substSound (s.lift A) ⟨x, ρ⟩)
    | _, _, _, .dropUnit d => fun s ρ _ => d.substSound s ρ
    | _, _, _, .caseSum l r => fun s ρ x =>
      match x with
      | .inl a => l.substSound s ρ a
      | .inr b => r.substSound s ρ b
    | .tensor A B, _, _, .split body => fun s ρ x =>
      (Identity.cong body.run (Sub.envPair s x.1 x.2 ρ).symm).trans
        (body.substSound ((s.lift B).lift A) ⟨x.1, x.2, ρ⟩)

  def Command.substSound : {Ω Δ : Ctx} → (d : Command Ω) →
      Ctx.withResult d (fun _ Γ d => (s : Sub Γ Δ) → (ρ : Env Δ) →
        d.run (s.env ρ) ≡ (d.subst s).run ρ)
    | _, _, .cut p w c => fun s ρ =>
      let r := Sub.divide w s
      let a := Split.partition r.sep ρ
      (Identity.cong (fun z : _ × _ => c.run z.2 (p.run z.1)) (Sub.envDivide w s ρ)).trans
        ((Identity.cong (c.run (Sub.env r.qx a.2)) (p.substSound r.px a.1)).trans
          (c.substSound r.qx a.2 _))
end

/-! ## Soundness of principal cuts -/

private def unitSound (d : Command (R :: Γ)) (e : Γ ≡ Δ) (ρ : Env Γ) (σ : Env Δ)
    (h : Identity.transport Env e ρ ≡ σ) :
    d.run ρ ≡ (Identity.transport (fun Γ => Command (R :: Γ)) e d).run σ := by
  cases e
  cases h
  exact .refl

private def tensorSound {Ξ : Ctx} (p : Producer A Γ) (w : Split Γ Δ Θ) (q : Producer B Δ)
    (z : Split Θ Ξ Ω) (body : Command (R :: A :: B :: Ξ)) (ρ : Env Ω) :
    let d := Command.cut (.pair p w q) z (.split body)
    d.run ρ ≡ d.reduce.run ρ :=
  let parts : ((Producer A ∗ Producer B) ∗ Sub Ξ) Ω := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
  let a := z.partition ρ
  let b := w.partition a.1
  let applyBody := fun r : Env Γ × Env Δ × Env Ξ =>
    body.run ⟨p.run r.1, q.run r.2.1, Sub.env (Sub.identity Ξ) r.2.2⟩
  calc
    _ ≡ applyBody (b.1, b.2, a.2) :=
      Identity.cong (fun τ => body.run ⟨p.run b.1, q.run b.2, τ⟩) (Sub.envIdentity a.2).symm
    _ ≡ body.run (Sub.env (Γ := A :: B :: Ξ) parts.assoc ρ) :=
      Identity.cong applyBody (Split.partitionAssoc w z ρ)
    _ ≡ _ := body.substSound parts.assoc ρ

/-- A root reduction preserves the result for every environment. -/
def Command.reduceSound (d : Command (R :: Γ)) (ρ : Env Γ) :
    d.run ρ ≡ d.reduce.run ρ := by
  cases d with
  | cut p z k =>
    cases p with
    | unit =>
      cases k with
      | dropUnit d => exact unitSound d _ _ ρ (Split.partitionEmptyLeft z ρ)
      | covar | muTilde => exact .refl
    | inl | inr => cases k <;> exact .refl
    | pair p w q =>
      cases k with
      | split d => exact tensorSound p w q z d ρ
      | covar | muTilde => exact .refl
    | var | mu => exact .refl

/-- Carry the postcondition through reduction at the original admission. -/
def Command.reduceVerified (d : Command (R :: Γ))
    {S : Container.DepPoly.{_, _, a, b} (interaction R Γ)}
    (good : Container.Evidence S d.run) :
    Container.Evidence S d.reduce.run :=
  Container.Evidence.reindex d.reduceSound good

/-! ## Verifying a pure cut -/

/-- The split sends the producer its inputs. The consumer decodes its answer
with the retained inputs. The interpreter shares the partition across both. -/
def Consumer.lens (c : Consumer A (R :: Δ)) (w : Split Γ Δ Θ) :
    Container.Hom (interaction R Θ) (interaction A Γ) where
  shape ρ := (w.partition ρ).1
  position ρ := c.run (w.partition ρ).2

def Consumer.runCut (c : Consumer A (R :: Δ)) (w : Split Γ Δ Θ) (p : Producer A Γ) :
    (c.lens w).run p.run ≡ (Command.cut p w c).run := .refl

/-- One action at each admitted input of the enclosing command. -/
abbrev Consumer.Accepts (c : Consumer A (R :: Δ)) (w : Split Γ Δ Θ)
    (P : Container.DepPoly.{_, _, i, j} (interaction A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction R Θ)) :=
  (c.lens w).Lift S P

/-- At any compatible consumer extension, the premise and conclusion use the
exact same split. The consumer's obligation mentions the producer's contract
and is independent of the choice of implementation satisfying it. -/
def Producer.verifyCut (p : Producer A Γ) :
    PRSA.DWand (fun Θ (s : (Producer A ∗ (fun Δ => Consumer A (R :: Δ))) Θ) =>
      {P : Container.DepPoly.{_, _, i, j} (interaction A s.left)} →
      {S : Container.DepPoly.{_, _, a, b} (interaction R Θ)} →
      Container.Evidence P s.px.run →
      s.qx.Accepts s.sep P S →
      Container.Evidence S (cut s).run) p :=
  fun {_ _} _ _ {_ _} good accept ρ h => (accept ρ h).eval good

end Sonatina.Sequent
