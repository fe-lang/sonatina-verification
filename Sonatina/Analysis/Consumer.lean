import Sonatina.Sequent

/-!
# Deriving the obligations of a consumer

A relation Q specifies what must hold between an offered value and the
consumer's result. Traverse the consumer to expose the separate cases.
At a binder the body runs with the supplied fields and retained inputs.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u i j a b

namespace Sonatina.Sequent.Consumer

open Prelude Sonatina.Binding
open scoped Prelude

/-- A case requires both arms. A tensor exposes the two fields separately.
Unit discharges the input quantifier, leaving just the goal for the body. -/
def Obligation : {A : Ty} → {Ω : Ctx} → (k : Consumer A Ω) →
    Ctx.withResult k (fun R Γ _ => Env Γ →
      (Val A → Val R → Type u) → Type u)
  | A, _, .covar => fun _ Q => (x : Val A) → Q x x
  | A, _, .muTilde d => fun ρ Q => (x : Val A) → Q x (d.run ⟨x, ρ⟩)
  | _, _, .dropUnit d => fun ρ Q => Q () (d.run ρ)
  | _, _, .caseSum l r => fun ρ Q =>
    l.Obligation ρ (fun x => Q (.inl x)) × r.Obligation ρ (fun y => Q (.inr y))
  | .tensor A B, _, .split d => fun ρ Q =>
    (x : Val A) → (y : Val B) → Q (x, y) (d.run ⟨x, y, ρ⟩)

/-- Use the generated evidence on the execution selected by the input. -/
def atInput : {A : Ty} → {Ω : Ctx} → (k : Consumer A Ω) →
    Ctx.withResult k (fun R Γ k => (ρ : Env Γ) →
      (Q : Val A → Val R → Type u) → k.Obligation ρ Q →
      (x : Val A) → Q x (k.run ρ x))
  | _, _, .covar => fun _ _ h x => h x
  | _, _, .muTilde _ => fun _ _ h x => h x
  | _, _, .dropUnit _ => fun _ _ h () => h
  | _, _, .caseSum l r => fun ρ Q h x =>
    match x with
    | .inl a => l.atInput ρ (fun y => Q (.inl y)) h.1 a
    | .inr b => r.atInput ρ (fun y => Q (.inr y)) h.2 b
  | _, _, .split _ => fun _ _ h x => h x.1 x.2

/-- Any proof for all executions supplies every generated obligation. -/
def ofInputs : {A : Ty} → {Ω : Ctx} → (k : Consumer A Ω) →
    Ctx.withResult k (fun R Γ k => (ρ : Env Γ) →
      (Q : Val A → Val R → Type u) → ((x : Val A) → Q x (k.run ρ x)) →
      k.Obligation ρ Q)
  | _, _, .covar => fun _ _ h => h
  | _, _, .muTilde _ => fun _ _ h => h
  | _, _, .dropUnit _ => fun _ _ h => h ()
  | _, _, .caseSum l r => fun ρ Q h =>
    ⟨l.ofInputs ρ (fun x => Q (.inl x)) (fun x => h (.inl x)),
      r.ofInputs ρ (fun y => Q (.inr y)) (fun y => h (.inr y))⟩
  | _, _, .split _ => fun _ _ h x y => h (x, y)

/-- Compiling a pointwise proof into obligations and selecting an input
recovers the original evidence at that input. -/
def atInput_ofInputs : {A : Ty} → {Ω : Ctx} → (k : Consumer A Ω) →
    Ctx.withResult k (fun R Γ k => (ρ : Env Γ) →
      (Q : Val A → Val R → Type u) → (h : (x : Val A) → Q x (k.run ρ x)) →
      (x : Val A) → k.atInput ρ Q (k.ofInputs ρ Q h) x ≡ h x)
  | _, _, .covar => fun _ _ _ _ => .refl
  | _, _, .muTilde _ => fun _ _ _ _ => .refl
  | _, _, .dropUnit _ => fun _ _ _ () => .refl
  | _, _, .caseSum l r => fun ρ Q h x =>
    match x with
    | .inl a => l.atInput_ofInputs ρ (fun y => Q (.inl y)) (fun y => h (.inl y)) a
    | .inr b => r.atInput_ofInputs ρ (fun y => Q (.inr y)) (fun y => h (.inr y)) b
  | _, _, .split _ => fun _ _ _ _ => .refl

variable {A R : Ty} {Γ Δ Θ : Ctx} (k : Consumer A (R :: Δ)) (w : Split Γ Δ Θ)
    (P : Container.DepPoly.{_, _, i, j} (interaction A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction R Θ))

/-- Choose the producer admission for each environment ρ and admission h.
All arms of this consumer must handle responses under that same admission. -/
def Requirements :=
  (ρ : Env Θ) → (h : S.Pre ρ) →
    let r := w.partition ρ
    (a : P.Pre r.1) × k.Obligation r.2 (fun x y => P.Post r.1 a x → S.Post ρ h y)

def toAccepts (derive : k.Requirements w P S) : k.Accepts w P S :=
  fun ρ h =>
    let r := w.partition ρ
    let step := derive ρ h
    ⟨step.1, k.atInput r.2 (fun x y => P.Post r.1 step.1 x → S.Post ρ h y) step.2⟩

def ofAccepts (accept : k.Accepts w P S) : k.Requirements w P S :=
  fun ρ h =>
    let r := w.partition ρ
    let step := accept ρ h
    ⟨step.admit, k.ofInputs r.2 (fun x y => P.Post r.1 step.admit x → S.Post ρ h y) step.decode⟩

/-! ## Deciding obligations on small finite domains -/

-- Quantify over a single bound input, keeping the surrounding environment fixed.
private def allValues : (A : Ty) → (P : Val A → Type u) →
    ((x : Val A) → Dec (P x)) → Dec ((x : Val A) → P x)
  | .one, _, d => (d ()).map (fun h () => h) (fun h => h ())
  | .sum A B, P, d =>
    let l := allValues A (fun x => P (.inl x)) (fun x => d (.inl x))
    (l.andThen fun _ => allValues B (fun y => P (.inr y)) (fun y => d (.inr y))).map
      (fun h => fun | .inl x => h.1 x | .inr y => h.2 y)
      (fun h => ⟨fun x => h (.inl x), fun y => h (.inr y)⟩)
  | .tensor A B, P, d =>
    (allValues A (fun x => (y : Val B) → P (x, y)) fun x =>
      allValues B (fun y => P (x, y)) fun y => d (x, y)).map
      (fun h xy => h xy.1 xy.2) (fun h x y => h (x, y))

/-- Decide a generated obligation using a pointwise test. Cases short-circuit.
Only use this when the offered type is small. Unresolved field quantifiers
can require testing every combination of their values. -/
def decideFinite : {A : Ty} → {Ω : Ctx} → (k : Consumer A Ω) →
    Ctx.withResult k (fun R Γ k => (ρ : Env Γ) →
      (Q : Val A → Val R → Type u) → ((x : Val A) → (y : Val R) → Dec (Q x y)) →
      Dec (k.Obligation ρ Q))
  | A, _, .covar => fun _ Q test => allValues A (fun x => Q x x) (fun x => test x x)
  | A, _, .muTilde d => fun ρ Q test =>
    allValues A (fun x => Q x (d.run ⟨x, ρ⟩)) (fun x => test x (d.run ⟨x, ρ⟩))
  | _, _, .dropUnit d => fun ρ _ test => test () (d.run ρ)
  | _, _, .caseSum l r => fun ρ Q test =>
    (l.decideFinite ρ (fun x => Q (.inl x)) (fun x => test (.inl x))).andThen fun _ =>
      r.decideFinite ρ (fun y => Q (.inr y)) (fun y => test (.inr y))
  | .tensor A B, _, .split d => fun ρ Q test =>
    allValues A (fun x => (y : Val B) → Q (x, y) (d.run ⟨x, y, ρ⟩)) fun x =>
      allValues B (fun y => Q (x, y) (d.run ⟨x, y, ρ⟩)) fun y => test (x, y) (d.run ⟨x, y, ρ⟩)

end Sonatina.Sequent.Consumer
