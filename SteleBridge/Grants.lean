import Frontend.Stele.Dialect

/-! # Inferring access permissions without requiring termination

The two bits authorize loads and writes respectively. Events always require
their own permission, while slot hashing needs no storage access. The resulting
partial derivation covers every reachable exit, including stops. Loops need
only preserve these permissions, independently of the values they compute. -/

set_option autoImplicit false
namespace SteleBridge.Grants
open Prelude Sonatina Sonatina.Sequent Sonatina.Binding Frontend.Stele

variable {A B : Sequent.Ty L.Base} {Γ D : Ctx L.Base}

def allowed (r w : Bool) : L.Eff A B → Bool
  | .inl _ => true
  | .inr (.inl .load) => r
  | .inr (.inl .store) => w
  | .inr (.inr .revert) => true
  | .inr (.inr .hash) => true
  | .inr (.inr .log) => true
  | .inr (.inr (.extra _)) => true

mutual
  def accepts (r w : Bool) : {A : Sequent.Ty L.Base} → {D Γ : Ctx L.Base} → Consumer L A D Γ → Bool
    | _, _, _, .absurd => true
    | _, _, _, .covar => true
    | _, _, _, .muTilde d => safe r w d
    | _, _, _, .drop d => safe r w d
    | _, _, _, .split _ d => safe r w d
    | _, _, _, .caseSum l _ _ k => accepts r w l && accepts r w k

  def safe (r w : Bool) : {D Γ : Ctx L.Base} → Command L D Γ → Bool
    | _, _, .cut _ _ k => accepts r w k
    | _, _, .perform op _ _ k => allowed r w op && accepts r w k
    | _, _, .join d _ _ k => safe r w d && accepts r w k
    | _, _, .loop _ _ k => accepts r w k
end


variable {r w : Bool}

def Caps (r w : Bool) (s : State) : Prop :=
  s.reads = (fun _ => r) ∧ s.writes = (fun _ => w) ∧ s.logs = true ∧ s.aux.enabled = true

private theorem pre {op : L.Eff A B} (x : Val V A) {s : State}
    (h : allowed r w op = true) (caps : Caps r w s) : Nonempty (grant s op x) := by
  cases op with
  | inl op => exact ⟨⟨⟩⟩
  | inr op =>
    cases op with
    | inr op => cases op with
      | revert => exact ⟨⟨⟩⟩
      | hash => exact ⟨⟨⟩⟩
      | extra => exact ⟨⟨caps.2.2.2⟩⟩
      | log => exact ⟨⟨caps.2.2.1⟩⟩
    | inl op =>
      cases op with
      | load => exact ⟨⟨(congrFun caps.1 _).trans h⟩⟩
      | store => exact ⟨⟨(congrFun caps.2.1 _).trans h⟩⟩

private theorem keeps {op : L.Eff A B} {x : Val V A} {s t : State} {b : Val V B}
    (caps : Caps r w s) (eq : step s op x = .inr (b,t)) : Caps r w t := by
  cases op with
  | inl op => cases eq; exact caps
  | inr op =>
    cases op with
    | inr op =>
      cases op
      case extra f =>
        cases f
        case invoke p =>
          change p.respond x () s = _ at eq
          unfold Procedure.respond at eq
          cases ep : p.result x <;> rw [ep] at eq <;> cases eq
          exact caps
        all_goals have e := congrArg Prod.snd (Sum.inr.inj eq)
        all_goals dsimp only at e; rw [← e]; exact caps
      all_goals cases eq <;> exact caps
    | inl op => cases op <;> cases eq <;> exact caps

private abbrev Post (D : Ctx L.Base) := Relational.Out State Unit (ExitVal V D) → Type

private def Holds (r w : Bool) {D : Ctx L.Base} (Q : Post D) : Prop :=
  (∀ e, Nonempty (Q (.inl e))) ∧ ∀ z t, Caps r w t → Nonempty (Q (.inr (z,t)))

private theorem lift {Q : Post D} (ok : Holds r w Q) :
    Holds r w (D := A :: D) (StepPost (fun _ s => PLift (Caps r w s)) Q) := by
  refine ⟨ok.1, ?_⟩
  rintro (a|z) t cap
  · exact ⟨⟨cap⟩⟩
  · exact ok.2 z t cap

mutual
  private theorem consumer : {A : Sequent.Ty L.Base} → {D Γ Ω : Ctx L.Base} → (j : Thin D Ω) → {Q : Post Ω} →
      Holds r w Q → (k : Consumer L A D Γ) → (ρ : Env V Γ) → (x : Val V A) → (s : State) →
      Caps r w s → accepts r w k = true → Nonempty (Consumer.VerifyIn ops spec false j Q k ρ x s)
    | _, _, _, _, _, _, _, .absurd, _, x, _, _, _ => x.elim
    | _, _, _, _, j, _, ok, .covar, ⟨⟩, x, s, caps, _ =>
      ⟨.covar (Classical.choice (ok.2 (j.injectExit (.inl x)) s caps))⟩
    | _, _, _, _, j, _, ok, .muTilde d, ρ, x, s, caps, h =>
      ⟨.muTilde (Classical.choice (command j ok d (x,ρ) s caps h))⟩
    | _, _, _, _, j, _, ok, .drop d, ρ, _, s, caps, h =>
      ⟨.drop (Classical.choice (command j ok d ρ s caps h))⟩
    | _, _, _, _, j, _, ok, .split m d, ρ, x, s, caps, h =>
      ⟨.split (Classical.choice (command j ok d (All.append (m.select (x.1,x.2,⟨⟩)) ρ) s caps h))⟩
    | _, _, _, _, j, _, ok, .caseSum l u c k, ρ, x, s, caps, h => by
      obtain ⟨hl,hk⟩ := Bool.and_eq_true _ _ |>.mp h
      cases x with
      | inl a => exact ⟨.inl (Classical.choice (consumer (u.thinLeft.comp j) ok l (c.split ρ).1 a s caps hl))⟩
      | inr a => exact ⟨.inr (Classical.choice (consumer (u.thinRight.comp j) ok k (c.split ρ).2 a s caps hk))⟩

  private theorem command : {D Γ Ω : Ctx L.Base} → (j : Thin D Ω) → {Q : Post Ω} → Holds r w Q →
      (d : Command L D Γ) → (ρ : Env V Γ) → (s : State) → Caps r w s → safe r w d = true →
      Nonempty (Command.VerifyIn ops spec false j Q d ρ s)
    | _, _, _, j, _, ok, .cut p c k, ρ, s, caps, h =>
      ⟨.cut (Classical.choice (consumer j ok k (c.split ρ).2 (p.evalVal V ops (c.split ρ).1) s caps h))⟩
    | _, _, _, j, _, ok, .perform op p c k, ρ, s, caps, h => by
      obtain ⟨hp,hk⟩ := Bool.and_eq_true _ _ |>.mp h
      let arg := p.evalVal V ops (c.split ρ).1
      obtain ⟨u⟩ := pre (op := op) arg hp caps
      refine ⟨.perform u (fun e _ => Classical.choice (ok.1 e)) ?_⟩
      intro b t post
      have eq : step s op arg = .inr (b,t) := post.down
      exact Classical.choice (consumer j ok k (c.split ρ).2 b t
        (keeps (op := op) (b := b) (x := arg) caps eq) hk)
    | _, _, D, j, _, ok, .join d u c k, ρ, s, caps, h => by
      obtain ⟨hd,hk⟩ := Bool.and_eq_true _ _ |>.mp h
      obtain ⟨v⟩ := command (Ω := _ :: D) (.keep (u.thinLeft.comp j)) (lift ok) d (c.split ρ).1 s caps hd
      exact ⟨.join _ v fun a t ht => Classical.choice (consumer (u.thinRight.comp j) ok k (c.split ρ).2 a t ht.down hk)⟩
    | _, _, D, j, _, ok, .loop _ c k, ρ, _, caps, h =>
      ⟨.loop (fun _ t => PLift (Caps r w t)) ⟨caps⟩ fun a t ht =>
        Classical.choice (consumer (Ω := _ :: D) (.keep j) (lift ok) k (c.split ρ).2 a t ht.down h)⟩
end

theorem verify {Ω} (j : Thin D Ω) (d : Command L D Γ) (ρ : Env V Γ) (s : State) (caps : Caps r w s)
    (h : safe r w d = true) : Nonempty (Command.VerifyIn ops spec false j (fun _ => Unit) d ρ s) :=
  command j ⟨fun _ => ⟨()⟩, fun _ _ _ => ⟨()⟩⟩ d ρ s caps h

end SteleBridge.Grants
