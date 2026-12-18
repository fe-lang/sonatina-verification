import Frontend.Stele.Dialect

/-! # Verification rules for scalar guards and read-only environment requests -/

set_option autoImplicit false

namespace SonatinaExamples.Stele
open Sonatina Sonatina.Sequent Sonatina.Binding _root_.Frontend.Stele

/-- These symbolic fixtures prove reachable return values. Extract their
singleton support once, separately from checking their input guards. -/
def returning {S : Sig} {A : Sequent.Ty S.Base} {Γ : Ctx S.Base} :
    ScopedCmd S Γ [A] → Option (Command S Γ [A])
  | ⟨_, .keep .nil, d⟩ => some d
  | ⟨_, .skip .nil, _⟩ => none

def readField {s : State} {A Γ Γ₁ Θ Δ E} {i : Thin E Δ} {op : CallEnv () A W}
    {Q : Relational.Out State Unit (ExitVal V Δ) → Type}
    {ρ : Env V Θ} {p : Producer L A Γ} {c : Cover Γ Γ₁ Θ} {k : Consumer L W Γ₁ E}
    (next : Consumer.VerifyIn ops spec true i Q k (c.split ρ).2
       (CallEnv.read (V := V) s.fields op (p.evalVal V ops (c.split ρ).1)) s) :
    Command.VerifyIn ops spec true i Q (.perform (.inl op) p c k) ρ s :=
  .perform ⟨⟩ (fun _ h => nomatch h.down) (by
    intro b t h
    have eq : (CallEnv.read (V := V) s.fields op (p.evalVal V ops (c.split ρ).1),s) = (b,t) :=
      Sum.inr.inj h.down
    cases eq
    exact next)

def checked {s : State} {Γ Γ₁ Θ Δ U U₁ U₂} {P : Prop} [Decidable P]
    {Q : Relational.Out State Unit (ExitVal V Δ) → Type}
    {ρ : Env V Θ} {i : Thin U Δ} {e : Cover U₁ U₂ U}
    {l : Consumer L .one Γ U₁} {c : Cover Γ Γ₁ Θ} {r : Consumer L .one Γ₁ U₂}
    (yes : P → Consumer.VerifyIn ops spec true (e.thinRight.comp i) Q r (c.split ρ).2 () s)
    (no : ¬ P → Consumer.VerifyIn ops spec true (e.thinLeft.comp i) Q l (c.split ρ).1 () s) :
    Consumer.VerifyIn ops spec true i Q (.caseSum l c e r) ρ
      (if P then Sum.inr () else Sum.inl ()) s := by
  by_cases ok : P
  · rw [if_pos ok]
    exact .inr (yes ok)
  · rw [if_neg ok]
    exact .inl (no ok)

def fail {s : State} {Γ} {i : Thin [] [W]} {e : Option Nat} {ρ : Env V Γ}
    {c : Cover [] [] Γ} (h : e = none) : Consumer.VerifyIn ops spec true i (Result s e)
      (.drop (A := .one) (.perform (.inr (.inr .revert)) .unit c .absurd)) ρ () s :=
  .drop (.perform ⟨⟩ (fun _ _ => ⟨h⟩) (fun b => nomatch b))

end SonatinaExamples.Stele
