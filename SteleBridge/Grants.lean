import Frontend.Stele.Dialect

/-! # Constructor verification with full storage permissions

The Stele specification checks permissions on every request. A constructor
starts with all permissions, preserved by steps and loop back-edges.
The proof uses that invariant directly, without a second compiler traversal. -/

set_option autoImplicit false
namespace SteleBridge.Grants
open Prelude Sonatina Sonatina.Sequent Sonatina.Binding Frontend.Stele

variable {A B : Sequent.Ty L.Base} {Γ Δ : Ctx L.Base}

def Caps (s : State) : Prop :=
  s.reads = (fun _ => true) ∧ s.writes = (fun _ => true) ∧ s.logs = true ∧ s.aux.enabled = true

private theorem pre {op : L.Eff A B} (x : Val V A) {s : State}
    (caps : Caps s) : Nonempty (grant s op x) := by
  cases op with
  | inl op => exact ⟨⟨⟩⟩
  | inr op =>
    cases op with
    | inr op => cases op with
      | revert => exact ⟨⟨⟩⟩
      | hash => exact ⟨⟨⟩⟩
      | extra f =>
        cases f <;> first | exact ⟨PUnit.unit⟩ | exact ⟨⟨caps.2.2.2⟩⟩
      | log => exact ⟨⟨caps.2.2.1⟩⟩
    | inl op =>
      cases op with
      | load => exact ⟨⟨(congrFun caps.1 _)⟩⟩
      | store => exact ⟨⟨(congrFun caps.2.1 _)⟩⟩

private theorem keeps {op : L.Eff A B} {x : Val V A} {s t : State} {b : Val V B}
    (caps : Caps s) (eq : step s op x = .inr (b,t)) : Caps t := by
  cases op with
  | inl op => cases eq; exact caps
  | inr op =>
    cases op with
    | inr op =>
      cases op
      case extra f =>
        cases f
        case call op =>
          cases op with
          | call i =>
            change Table.respond s.aux.procedures i x () s = _ at eq
            unfold Table.respond at eq
            split at eq
            · rename_i h
              unfold Procedure.respond at eq
              cases hr : (s.aux.procedures.get ⟨i.val,h⟩).code.result x <;> rw [hr] at eq <;> cases eq
              exact caps
            · cases eq
        all_goals have e := congrArg Prod.snd (Sum.inr.inj eq)
        all_goals dsimp only at e; rw [← e]; exact caps
      all_goals cases eq <;> exact caps
    | inl op => cases op <;> cases eq <;> exact caps

private abbrev Post (Δ : Ctx L.Base) := Relational.Out State Unit (ExitVal V Δ) → Type

private def Holds {Δ : Ctx L.Base} (Q : Post Δ) : Prop :=
  (∀ e, Nonempty (Q (.inl e))) ∧ ∀ z t, Caps t → Nonempty (Q (.inr (z,t)))

private theorem lift {Q : Post Δ} (ok : Holds Q) :
    Holds (Δ := A :: Δ) (StepPost (fun _ s => PLift (Caps s)) Q) := by
  refine ⟨ok.1, ?_⟩
  rintro (a|z) t cap
  · exact ⟨⟨cap⟩⟩
  · exact ok.2 z t cap

mutual
  private theorem consumer : {A : Sequent.Ty L.Base} → {Δ Γ Ω : Ctx L.Base} → (j : Thin Δ Ω) → {Q : Post Ω} →
      Holds Q → (k : Consumer L A Γ Δ) → (ρ : Env V Γ) → (x : Val V A) → (s : State) →
      Caps s → Nonempty (Consumer.VerifyIn ops spec false j Q k ρ x s)
    | _, _, _, _, _, _, _, .absurd, _, x, _, _ => x.elim
    | _, _, _, _, j, _, ok, .covar, ⟨⟩, x, s, caps =>
      ⟨.covar (Classical.choice (ok.2 (j.injectExit (.inl x)) s caps))⟩
    | _, _, _, _, j, _, ok, .muTilde d, ρ, x, s, caps =>
      ⟨.muTilde (Classical.choice (command j ok d (x,ρ) s caps))⟩
    | _, _, _, _, j, _, ok, .drop d, ρ, _, s, caps =>
      ⟨.drop (Classical.choice (command j ok d ρ s caps))⟩
    | _, _, _, _, j, _, ok, .splitBoth d, ρ, x, s, caps =>
      ⟨.splitBoth (Classical.choice (command j ok d (x.1,x.2,ρ) s caps))⟩
    | _, _, _, _, j, _, ok, .splitFst d, ρ, x, s, caps =>
      ⟨.splitFst (Classical.choice (command j ok d (x.1,ρ) s caps))⟩
    | _, _, _, _, j, _, ok, .splitSnd d, ρ, x, s, caps =>
      ⟨.splitSnd (Classical.choice (command j ok d (x.2,ρ) s caps))⟩
    | _, _, _, Ω, j, _, ok, .loop k, ρ, _, _, caps =>
      ⟨.loop (fun _ t => PLift (Caps t)) ⟨caps⟩ fun a t ht =>
        Classical.choice (consumer (Ω := _ :: Ω) (.keep j) (lift ok) k ρ a t ht.down)⟩
    | _, _, _, _, j, _, ok, .caseSum l c u k, ρ, x, s, caps => by
      cases x with
      | inl a => exact ⟨.inl (Classical.choice (consumer (u.thinLeft.comp j) ok l (c.split ρ).1 a s caps))⟩
      | inr a => exact ⟨.inr (Classical.choice (consumer (u.thinRight.comp j) ok k (c.split ρ).2 a s caps))⟩

  private theorem command : {Δ Γ Ω : Ctx L.Base} → (j : Thin Δ Ω) → {Q : Post Ω} → Holds Q →
      (d : Command L Γ Δ) → (ρ : Env V Γ) → (s : State) → Caps s →
      Nonempty (Command.VerifyIn ops spec false j Q d ρ s)
    | _, _, _, j, _, ok, .cut p c k, ρ, s, caps =>
      ⟨.cut (Classical.choice (consumer j ok k (c.split ρ).2 (p.evalVal V ops (c.split ρ).1) s caps))⟩
    | _, _, _, j, _, ok, .perform op p c k, ρ, s, caps => by
      let arg := p.evalVal V ops (c.split ρ).1
      obtain ⟨u⟩ := pre (op := op) arg caps
      refine ⟨.perform u (fun e _ => Classical.choice (ok.1 e)) ?_⟩
      intro b t post
      have eq : step s op arg = .inr (b,t) := post.down
      exact Classical.choice (consumer j ok k (c.split ρ).2 b t
        (keeps (op := op) (b := b) (x := arg) caps eq))
    | _, _, Δ, j, _, ok, .join d c u k, ρ, s, caps => by
      obtain ⟨v⟩ := command (Ω := _ :: Δ) (.keep (u.thinLeft.comp j)) (lift ok) d (c.split ρ).1 s caps
      exact ⟨.join _ v fun a t ht => Classical.choice (consumer (u.thinRight.comp j) ok k (c.split ρ).2 a t ht.down)⟩
end

theorem verify {Ω} (j : Thin Δ Ω) (d : Command L Γ Δ) (ρ : Env V Γ) (s : State) (caps : Caps s)
    : Nonempty (Command.VerifyIn ops spec false j (fun _ => Unit) d ρ s) :=
  command j ⟨fun _ => ⟨()⟩, fun _ _ _ => ⟨()⟩⟩ d ρ s caps

end SteleBridge.Grants
