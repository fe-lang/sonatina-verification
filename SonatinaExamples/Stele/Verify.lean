import Frontend.Stele.Dialect

/-! # Verification rules for scalar guards and read-only environment requests -/

set_option autoImplicit false

namespace SonatinaExamples.Stele
open Sonatina Sonatina.Sequent Sonatina.Binding _root_.Frontend.Stele

def readField {s : State} {A Γ Δ Θ D} {op : CallEnv () A W}
    {Q : Relational.Out State Unit (ExitVal V D) → Type}
    {ρ : Env V Θ} {p : Producer L A Γ} {c : Cover Γ Δ Θ} {k : Consumer L W D Δ}
    (next : Consumer.Verify ops spec true Q k (c.split ρ).2
       (CallEnv.read (V := V) s.fields op (p.evalVal V ops (c.split ρ).1)) s) :
    Command.Verify ops spec true Q (.perform (.inl op) p c k) ρ s :=
  .perform ⟨⟩ (fun _ h => nomatch h.down) (by
    intro b t h
    have eq : (CallEnv.read (V := V) s.fields op (p.evalVal V ops (c.split ρ).1),s) = (b,t) :=
      Sum.inr.inj h.down
    cases eq
    exact next)

def checked {s : State} {Γ Δ Θ D} {P : Prop} [Decidable P]
    {Q : Relational.Out State Unit (ExitVal V D) → Type}
    {ρ : Env V Θ} {l : Consumer L .one D Γ} {c : Cover Γ Δ Θ} {r : Consumer L .one D Δ}
    (yes : P → Consumer.Verify ops spec true Q r (c.split ρ).2 () s)
    (no : ¬ P → Consumer.Verify ops spec true Q l (c.split ρ).1 () s) :
    Consumer.Verify ops spec true Q (.caseSum l c r) ρ
      (if P then Sum.inr () else Sum.inl ()) s := by
  by_cases ok : P
  · rw [if_pos ok]
    exact .inr (yes ok)
  · rw [if_neg ok]
    exact .inl (no ok)

def fail {s : State} {Γ} {e : Option Nat} {ρ : Env V Γ}
    {c : Cover [] [] Γ} (h : e = none) : Consumer.Verify ops spec true (Result s e)
      (.drop (A := .one) (.perform (.inr (.inr .revert)) .unit c .absurd)) ρ () s :=
  .drop (.perform ⟨⟩ (fun _ _ => ⟨h⟩) (fun b => nomatch b))

end SonatinaExamples.Stele
