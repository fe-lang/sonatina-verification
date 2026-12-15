import Sonatina.Binding
import Sonatina.Core.Hole

/-!
# Linear sequents over a single context of free occurrences

The co-de Bruijn rules follow A. J. Rouvoet, *Correct by Construction Language
Implementations* (TU Delft, 2021), §§4.2 and 4.5. The three judgments adapt
Schuster et al., *Compiling Classical Sequent Calculus to Stock Hardware*
(OOPSLA 2025, extended report, §2.1). See docs/architecture/sequents.md.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v o x a b

namespace Sonatina.Sequent
open Prelude Sonatina.Binding
open scoped Prelude

inductive Ty (Atom : Type u) where
  | atom : Atom → Ty Atom
  | tensor : Ty Atom → Ty Atom → Ty Atom

inductive Port (Atom : Type u) where
  | prd : Ty Atom → Port Atom
  | cns : Ty Atom → Port Atom

open Port
variable {Atom : Type u}
abbrev Ctx (Atom : Type u) := List (Port Atom)
-- The syntax stores type codes and splits in the universe of the context.
-- Values, answers, admissions and postconditions have independent levels.
abbrev Pred (R : Type u) := R → Type u

scoped instance : PRSA (Ctx Atom) := Split.disjoint
local infixr:65 " ∗ " => PRSA.Star

-- The fields of ∗ occur separately in recursive constructors (§4.2, p. 73).
-- Lean rejects the nested inductive with locally bound A and B inside Star.
-- The introduction rules below take the conjunction itself (§4.5, p. 82).
mutual
  inductive Producer : Ty Atom → Pred (Ctx Atom) where
    | var {A} : Producer A [prd A]
    | mu {A Γ} : Command (cns A :: Γ) → Producer A Γ
    | pair {A B Γ Δ Θ} : Producer A Γ → Split Γ Δ Θ → Producer B Δ →
        Producer (.tensor A B) Θ

  inductive Consumer : Ty Atom → Pred (Ctx Atom) where
    | covar {A} : Consumer A [cns A]
    | muTilde {A Γ} : Command (prd A :: Γ) → Consumer A Γ
    | split {A B Γ} : Command (prd A :: prd B :: Γ) → Consumer (.tensor A B) Γ

  inductive Command : Pred (Ctx Atom) where
    | cut {A : Ty Atom} {Γ Δ Θ} : Producer A Γ → Split Γ Δ Θ → Consumer A Δ → Command Θ
end

variable {A B : Ty Atom} {Γ Δ Θ : Ctx Atom}

def pair (s : (Producer A ∗ Producer B) Γ) : Producer (.tensor A B) Γ :=
  .pair s.px s.sep s.qx

def cut (s : (Producer A ∗ Consumer A) Γ) : Command Γ :=
  .cut s.px s.sep s.qx

def Term : Port Atom → Pred (Ctx Atom)
  | prd A => Producer A
  | cns A => Consumer A

def variableAt : (x : Port Atom) → Term x [x]
  | prd _ => Producer.var
  | cns _ => Consumer.covar

/-- One term per free occurrence, with disjoint supports. -/
def Sub : Ctx Atom → Pred (Ctx Atom)
  | [] => PRSA.Emp
  | x :: xs => Term x ∗ Sub xs

/-- Cross a binder by routing the fresh occurrence to itself. -/
def Sub.lift (x : Port Atom) (s : Sub Γ Δ) : Sub (x :: Γ) (x :: Δ) :=
  ⟨variableAt x, Split.left (Split.allRight Δ), s⟩

def Sub.identity : (Γ : Ctx Atom) → Sub Γ Γ
  | [] => .refl
  | x :: Γ => lift x (identity Γ)

/-- Distribute a simultaneous substitution using exactly the split at this node. -/
def Sub.divide : {Γ Δ Θ : Ctx Atom} → Split Γ Δ Θ →
    {Ω : Ctx Atom} → Sub Θ Ω → (Sub Γ ∗ Sub Δ) Ω
  | _, _, _, .nil, _, s => PRSA.Star.introEmpLeft s
  | _, _, _, .left w, _, s =>
    PRSA.Star.assocLeft (PRSA.Star.map (fun t => t) (fun r => divide w r) s)
  | _, _, _, .right w, _, s =>
    (PRSA.Star.assocLeft (PRSA.Star.map (fun t => t) (fun r => (divide w r).comm) s)).comm

def Sub.single {x : Port Atom} (s : Sub [x] Γ) : Term x Γ :=
  PRSA.Star.elimEmpRight (fun h t => Identity.transport (Term x) h t) s

mutual
  def Producer.subst : {A : Ty Atom} → {Γ Δ : Ctx Atom} → Producer A Γ → Sub Γ Δ → Producer A Δ
    | _, _, _, .var, s => s.single
    | _, _, _, .mu body, s => .mu (body.subst (s.lift _))
    | _, _, _, .pair p w q, s =>
      let r := Sub.divide w s
      pair ⟨p.subst r.px, r.sep, q.subst r.qx⟩

  def Consumer.subst : {A : Ty Atom} → {Γ Δ : Ctx Atom} → Consumer A Γ → Sub Γ Δ → Consumer A Δ
    | _, _, _, .covar, s => s.single
    | _, _, _, .muTilde body, s => .muTilde (body.subst (s.lift _))
    | _, _, _, .split body, s => .split (body.subst ((s.lift _).lift _))

  def Command.subst : {Γ Δ : Ctx Atom} → Command Γ → Sub Γ Δ → Command Δ
    | _, _, .cut p w c, s =>
      let r := Sub.divide w s
      cut ⟨p.subst r.px, r.sep, c.subst r.qx⟩
end

-- Reassociate (p ∗ q) ∗ id into p ∗ (q ∗ id) to fill both bound occurrences.
private def matchPair (p : Producer A Γ) (w : Split Γ Δ Θ) (q : Producer B Δ)
    {Ω : Ctx Atom} : {Ξ : Ctx Atom} → Split Θ Ξ Ω → Consumer (.tensor A B) Ξ → Command Ω
  | Ξ, z, .split body =>
    let parts : ((Producer A ∗ Producer B) ∗ Sub Ξ) Ω := ⟨⟨p, w, q⟩, z, Sub.identity Ξ⟩
    body.subst parts.assoc
  | _, z, .covar => .cut (.pair p w q) z .covar
  | _, z, .muTilde c => .cut (.pair p w q) z (.muTilde c)

private def meet : {A : Ty Atom} → {Γ Δ : Ctx Atom} →
    Producer A Γ → Split Γ Δ Θ → Consumer A Δ → Command Θ
  | _, _, _, .pair p w q, z, c => matchPair p w q z c
  | _, _, _, .var, z, c => .cut .var z c
  | _, _, _, .mu b, z, c => .cut (.mu b) z c

/-- One principal tensor cut. Other roots are unchanged. -/
def Command.reduce : {Ω : Ctx Atom} → Command Ω → Command Ω
  | _, .cut p w c => meet p w c

variable (V : Atom → Type v) (O : Type o)

def Val : Ty Atom → Type v
  | .atom a => V a
  | .tensor A B => Val A × Val B

def Meaning : Port Atom → Type (max v o)
  | prd A => ULift.{o} (Val V A)
  | cns A => Val V A → O

abbrev Env := All (Meaning V O)

-- Pure call-by-value observation. A pair evaluates its left producer first.
mutual
  def Producer.run : {A : Ty Atom} → {Γ : Ctx Atom} →
      Producer A Γ → Env V O Γ → (Val V A → O) → O
    | _, _, .var, ρ, k => k ρ.1.down
    | _, _, .mu c, ρ, k => c.run ⟨k, ρ⟩
    | _, _, .pair p w q, ρ, k =>
      let r := w.partition ρ
      p.run r.1 fun x => q.run r.2 fun y => k (x, y)

  def Consumer.run : {A : Ty Atom} → {Γ : Ctx Atom} →
      Consumer A Γ → Env V O Γ → Val V A → O
    | _, _, .covar, ρ, x => ρ.1 x
    | _, _, .muTilde c, ρ, x => c.run ⟨⟨x⟩, ρ⟩
    | _, _, .split c, ρ, x => c.run ⟨⟨x.1⟩, ⟨x.2⟩, ρ⟩

  def Command.run : {Γ : Ctx Atom} → Command Γ → Env V O Γ → O
    | _, .cut p w c, ρ =>
      let r := w.partition ρ
      p.run r.1 (c.run r.2)
end

/-- An observer supplies a value or continuation at each free occurrence.
Its answer is the response of this interaction. -/
abbrev interaction (Γ : Ctx Atom) : Container where
  Shape := Env V O Γ
  Pos _ := O

/-- Reuse a command's verification at a hole. The context closes both
fillers under the same admission, which can restrict the environments
where the two commands must agree. -/
def Command.refill {X : Type x} {K : X → Command Γ} {d : Command Γ}
    (S : Container.DepPoly.{max v o, o, a, b} (interaction V O Γ))
    (f : Hole.Factor K d) (replacement : X)
    (same : (ρ : Env V O Γ) → S.Pre ρ →
      (K f.original).run V O ρ ≡ (K replacement).run V O ρ)
    (good : Container.Evidence S (d.run V O)) :
    Container.Evidence S ((K replacement).run V O) :=
  let tests : Contextual.Tests (Command Γ) O :=
    ⟨(ρ : Env V O Γ) × S.Pre ρ, fun i c => c.run V O i.1⟩
  let agree := f.refill (Δ := tests) (x := replacement) (fun i => same i.1 i.2)
  fun ρ h => Identity.transport (S.Post ρ h) (agree ⟨ρ, h⟩) (good ρ h)

end Sonatina.Sequent
