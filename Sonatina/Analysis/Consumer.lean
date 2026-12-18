import Sonatina.Sequent

/-!
# Deriving the obligations of a consumer

A relation Q specifies what must hold between an offered value and the
consumer's result. Traverse the consumer to expose the separate cases.
At a binder the body runs with the selected fields and retained inputs.
-/

set_option autoImplicit false
universe u i j a b s p v o

namespace Sonatina.Sequent.Consumer

open Prelude Sonatina.Binding

variable {L : Sig.{s,p,o}}

/-- A case requires both arms. A tensor exposes the two fields separately.
Each arm receives its projected environment. A discarded value can still affect Q. -/
def ObligationIn (V : L.Base → Type v) (ops : PureOp L V) :
    {A : Ty L.Base} → {Γ Δ Ω : Ctx L.Base} → (j : Thin Δ Ω) → (k : Consumer L A Γ Δ) →
    k.isStraight → Env V Γ → (Val V A → ExitVal V Ω → Type u) → Type (max v u)
  | _, _, _, _, _, .absurd => fun _ _ _ => PUnit
  | A, _, _, _, j, .covar => fun _ _ Q => (x : Val V A) → Q x (j.injectExit (.inl x))
  | A, _, _, _, j, .muTilde d => fun hk ρ Q => (x : Val V A) → Q x (d.runPureIn V ops j hk ⟨x, ρ⟩)
  | A, _, _, _, j, .drop d => fun hk ρ Q => (x : Val V A) → Q x (d.runPureIn V ops j hk ρ)
  | _, _, _, _, j, .caseSum l w u r => fun hk ρ Q =>
    let env := w.split ρ
    l.ObligationIn V ops (u.thinLeft.comp j) hk.1 env.1 (fun x => Q (.inl x)) ×
      r.ObligationIn V ops (u.thinRight.comp j) hk.2 env.2 (fun y => Q (.inr y))
  | _, _, _, _, j, @Consumer.splitBoth _ A B _ _ d => fun hk ρ Q =>
    (x : Val V A) → (y : Val V B) → Q (x, y) (d.runPureIn V ops j hk (x, y, ρ))
  | _, _, _, _, j, @Consumer.splitFst _ A B _ _ d => fun hk ρ Q =>
    (x : Val V A) → (y : Val V B) → Q (x, y) (d.runPureIn V ops j hk (x, ρ))
  | _, _, _, _, j, @Consumer.splitSnd _ A B _ _ d => fun hk ρ Q =>
    (x : Val V A) → (y : Val V B) → Q (x, y) (d.runPureIn V ops j hk (y, ρ))
  | _, _, _, _, _, .loop _ => fun hk => False.elim hk

/-- Use the generated evidence on the execution selected by the input. -/
def atInputIn (V : L.Base → Type v) (ops : PureOp L V) :
    {A : Ty L.Base} → {Γ Δ Ω : Ctx L.Base} → (j : Thin Δ Ω) → (k : Consumer L A Γ Δ) → (hk : k.isStraight) →
    (ρ : Env V Γ) → (Q : Val V A → ExitVal V Ω → Type u) → k.ObligationIn V ops j hk ρ Q →
    (x : Val V A) → Q x (k.runPureIn V ops j hk ρ x)
  | _, _, _, _, _, .absurd => fun _ _ _ _ x => nomatch x
  | _, _, _, _, _, .covar | _, _, _, _, _, .muTilde _ | _, _, _, _, _, .drop _ =>
    fun _ _ _ h => h
  | _, _, _, _, j, .caseSum l w u r => fun hk ρ Q h x =>
    match x with
    | .inl a => l.atInputIn V ops (u.thinLeft.comp j) hk.1 (w.split ρ).1 (fun y => Q (.inl y)) h.1 a
    | .inr b => r.atInputIn V ops (u.thinRight.comp j) hk.2 (w.split ρ).2 (fun y => Q (.inr y)) h.2 b
  | _, _, _, _, _, .splitBoth _ => fun _ _ _ h x => h x.1 x.2
  | _, _, _, _, _, .splitFst _ => fun _ _ _ h x => h x.1 x.2
  | _, _, _, _, _, .splitSnd _ => fun _ _ _ h x => h x.1 x.2
  | _, _, _, _, _, .loop _ => fun hk => False.elim hk

/-- Any proof for all executions supplies every generated obligation. -/
def ofInputsIn (V : L.Base → Type v) (ops : PureOp L V) :
    {A : Ty L.Base} → {Γ Δ Ω : Ctx L.Base} → (j : Thin Δ Ω) → (k : Consumer L A Γ Δ) → (hk : k.isStraight) →
    (ρ : Env V Γ) → (Q : Val V A → ExitVal V Ω → Type u) →
    ((x : Val V A) → Q x (k.runPureIn V ops j hk ρ x)) → k.ObligationIn V ops j hk ρ Q
  | _, _, _, _, _, .absurd => fun _ _ _ _ => ⟨⟩
  | _, _, _, _, _, .covar | _, _, _, _, _, .muTilde _ | _, _, _, _, _, .drop _ =>
    fun _ _ _ h => h
  | _, _, _, _, j, .caseSum l w u r => fun hk ρ Q h =>
    let env := w.split ρ
    ⟨l.ofInputsIn V ops (u.thinLeft.comp j) hk.1 env.1 (fun x => Q (.inl x)) (fun x => h (.inl x)),
      r.ofInputsIn V ops (u.thinRight.comp j) hk.2 env.2 (fun y => Q (.inr y)) (fun y => h (.inr y))⟩
  | _, _, _, _, _, .splitBoth _ => fun _ _ _ h x y => h (x, y)
  | _, _, _, _, _, .splitFst _ => fun _ _ _ h x y => h (x, y)
  | _, _, _, _, _, .splitSnd _ => fun _ _ _ h x y => h (x, y)
  | _, _, _, _, _, .loop _ => fun hk => False.elim hk

/-- Compiling a pointwise proof into obligations and selecting an input
recovers the original evidence at that input. -/
theorem atInput_ofInputsIn (V : L.Base → Type v) (ops : PureOp L V) :
    {A : Ty L.Base} → {Γ Δ Ω : Ctx L.Base} → (j : Thin Δ Ω) → (k : Consumer L A Γ Δ) → (hk : k.isStraight) →
    (ρ : Env V Γ) → (Q : Val V A → ExitVal V Ω → Type u) →
    (h : (x : Val V A) → Q x (k.runPureIn V ops j hk ρ x)) →
    (x : Val V A) → k.atInputIn V ops j hk ρ Q (k.ofInputsIn V ops j hk ρ Q h) x = h x
  | _, _, _, _, _, .absurd => fun _ _ _ _ x => nomatch x
  | _, _, _, _, _, .covar | _, _, _, _, _, .muTilde _ | _, _, _, _, _, .drop _ =>
    fun _ _ _ _ _ => rfl
  | _, _, _, _, j, .caseSum l w u r => fun hk ρ Q h x =>
    match x with
    | .inl a => l.atInput_ofInputsIn V ops (u.thinLeft.comp j) hk.1 (w.split ρ).1 (fun y => Q (.inl y)) (fun y => h (.inl y)) a
    | .inr b => r.atInput_ofInputsIn V ops (u.thinRight.comp j) hk.2 (w.split ρ).2 (fun y => Q (.inr y)) (fun y => h (.inr y)) b
  | _, _, _, _, _, .splitBoth _ => fun _ _ _ _ _ => rfl
  | _, _, _, _, _, .splitFst _ => fun _ _ _ _ _ => rfl
  | _, _, _, _, _, .splitSnd _ => fun _ _ _ _ _ => rfl
  | _, _, _, _, _, .loop _ => fun hk => False.elim hk


section
variable (V : L.Base → Type v) (ops : PureOp L V) {A Δ Γ}
    (k : Consumer L A Γ Δ) (hk : k.isStraight) (ρ : Env V Γ)
    (Q : Val V A → ExitVal V Δ → Type u)

abbrev Obligation := k.ObligationIn V ops (.id _) hk ρ Q
abbrev atInput := k.atInputIn V ops (.id _) hk ρ Q
abbrev ofInputs := k.ofInputsIn V ops (.id _) hk ρ Q

theorem atInput_ofInputs (h : (x : Val V A) → Q x (k.runPure V ops hk ρ x)) (x : Val V A) :
    k.atInput V ops hk ρ Q (k.ofInputs V ops hk ρ Q h) x = h x :=
  k.atInput_ofInputsIn V ops (.id _) hk ρ Q h x
end

variable (V : L.Base → Type v) (ops : PureOp L V)
    {A : Ty L.Base} {Γ Γ₁ Θ Δ : Ctx L.Base} (k : Consumer L A Γ₁ Δ)
    (hk : k.isStraight) (w : Cover Γ Γ₁ Θ)
    (P : Container.DepPoly.{_, _, i, j} (valueInteraction V A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction V Θ Δ))

/-- Choose the producer admission for each environment ρ and admission h.
All arms of this consumer must handle responses under that same admission. -/
def Requirements :=
  (ρ : Env V Θ) → (h : S.Pre ρ) →
    let r := w.split ρ
    (a : P.Pre r.1) × k.Obligation V ops hk r.2 (fun x y => P.Post r.1 a x → S.Post ρ h y)

def toAccepts (derive : k.Requirements V ops hk w P S) : k.Accepts V ops hk w P S :=
  fun ρ h =>
    let r := w.split ρ
    let step := derive ρ h
    ⟨step.1, k.atInput V ops hk r.2 (fun x y => P.Post r.1 step.1 x → S.Post ρ h y) step.2⟩

def ofAccepts (accept : k.Accepts V ops hk w P S) : k.Requirements V ops hk w P S :=
  fun ρ h =>
    let r := w.split ρ
    let step := accept ρ h
    ⟨step.admit, k.ofInputs V ops hk r.2 (fun x y => P.Post r.1 step.admit x → S.Post ρ h y) step.decode⟩

/-! ## Deciding obligations on small finite domains -/

open Structural

-- Quantify over a single bound input, keeping the surrounding environment fixed.
private def allValues : (A : Ty Structural.Base) → (P : Val valBase A → Type u) →
    ((x : Val valBase A) → Dec (P x)) → Dec ((x : Val valBase A) → P x)
  | .base a, _, _ => nomatch a
  | .zero, _, _ => .yes fun x => nomatch x
  | .one, _, d => (d ()).map (fun h () => h) (fun h => h ())
  | .sum A B, P, d =>
    let l := allValues A (fun x => P (.inl x)) (fun x => d (.inl x))
    (l.andThen fun _ => allValues B (fun y => P (.inr y)) (fun y => d (.inr y))).map
      (fun h => fun | .inl x => h.1 x | .inr y => h.2 y)
      (fun h => ⟨fun x => h (.inl x), fun y => h (.inr y)⟩)
  | .tensor A B, P, d =>
    (allValues A (fun x => (y : Val valBase B) → P (x, y)) fun x =>
      allValues B (fun y => P (x, y)) fun y => d (x, y)).map
      (fun h xy => h xy.1 xy.2) (fun h x y => h (x, y))

/-- Decide a generated obligation using a pointwise test. Cases short-circuit.
Only use this for small structural types. Unresolved field quantifiers
can require testing every combination of their values. -/
def decideFinite {A : Ty Structural.Base} {Γ Δ : Ctx Structural.Base}
    (k : Consumer Structural A Γ Δ) (hk : k.isStraight) (ρ : Env valBase Γ)
    (Q : Val valBase A → ExitVal valBase Δ → Type u)
    (test : (x : Val valBase A) → (y : ExitVal valBase Δ) → Dec (Q x y)) :
    Dec (k.Obligation valBase pureOp hk ρ Q) :=
  let run := k.runPure valBase pureOp hk ρ
  (allValues A (fun x => Q x (run x)) (fun x => test x (run x))).map
    (k.ofInputs valBase pureOp hk ρ Q) (k.atInput valBase pureOp hk ρ Q)

end Sonatina.Sequent.Consumer
