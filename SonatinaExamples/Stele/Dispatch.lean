import SonatinaExamples.Stele.Reuse

/-! # The mixed ABI and its storage footprint

Only the forwarding selector can use the write permission. Slot zero
is the entire footprint, even at intermediate execution points. -/

set_option autoImplicit false
namespace SonatinaExamples.Stele.Reuse
open Sonatina Sonatina.Sequent Sonatina.Binding _root_.Frontend.Stele
open Sonatina.Typed.Lower (callFields)

def sel (s : State) := wrap256 (wrap256 (s.fields.calldataload 0) / 2^224)

abbrev fId := 0xb3de648b
abbrev gId := 0xe420264a

def resume (id : Nat) : Relational.Out State Unit Nat → Relational.Out State Unit (ExitVal V ABIExits)
  | .inl _ => .inl ()
  | .inr (r,s) => if id = fId then .inr (.inr (.inl r),s) else .inr (.inl (),s.put 0 r)

def valid (s : State) : Relational.Out State Unit (ExitVal V ABIExits) :=
  if 36 ≤ wrap256 s.fields.calldatasize ∧ wrap256 s.fields.calldatasize < 2^255+4 then resume (sel s) (invokeF (s.fields.calldataload 4) s)
  else .inl ()

def expected (s : State) : Relational.Out State Unit (ExitVal V ABIExits) :=
  if wrap256 s.fields.calldatasize < 4 then .inl ()
  else if sel s = fId then valid s
  else if sel s = gId then valid s else .inl ()

def Receipt (x : Relational.Out State Unit (ExitVal V ABIExits))
    (y : Relational.Out State Unit (ExitVal V ABIExits)) := PLift (x = y)

abbrev CV {Γ Δ} := Command.Verify (L := Lc) callOps (Table.spec table) true (Γ := Γ) (Δ := Δ)

private def read {s : State} {A Γ Γ₁ Θ Δ E} {i : Thin E Δ} {op : CallEnv () A W}
    {Q : Relational.Out State Unit (ExitVal V Δ) → Type}
    {ρ : Env V Θ} {p : Producer Lc A Γ} {c : Cover Γ Γ₁ Θ} {k : Consumer Lc W Γ₁ E}
    (next : Consumer.VerifyIn callOps (Table.spec table) true i Q k (c.split ρ).2
       (CallEnv.read (V := V) s.fields op (p.evalVal V callOps (c.split ρ).1)) s) :
    Command.VerifyIn callOps (Table.spec table) true i Q (.perform (.inl (.inl op)) p c k) ρ s :=
  .perform ⟨⟩ (fun _ h => nomatch h.down) (by
    intro b t h
    have eq : (CallEnv.read (V := V) s.fields op (p.evalVal V callOps (c.split ρ).1),s) = (b,t) :=
      Sum.inr.inj h.down
    cases eq
    exact next)

private def branch {s : State} {Γ Γ₁ Θ Δ U U₁ U₂} {P : Prop} [Decidable P]
    {Q : Relational.Out State Unit (ExitVal V Δ) → Type}
    {ρ : Env V Θ} {i : Thin U Δ} {e : Cover U₁ U₂ U}
    {l : Consumer Lc .one Γ U₁} {c : Cover Γ Γ₁ Θ} {r : Consumer Lc .one Γ₁ U₂}
    (yes : P → Consumer.VerifyIn callOps (Table.spec table) true (e.thinRight.comp i) Q r (c.split ρ).2 () s)
    (no : ¬ P → Consumer.VerifyIn callOps (Table.spec table) true (e.thinLeft.comp i) Q l (c.split ρ).1 () s) :
    Consumer.VerifyIn callOps (Table.spec table) true i Q (.caseSum l c e r) ρ (if P then Sum.inr () else Sum.inl ()) s := by
  by_cases ok : P
  · rw [if_pos ok]; exact .inr (yes ok)
  · rw [if_neg ok]; exact .inl (no ok)

private def stop {s : State} {Γ Δ} {i : Thin [] Δ} {ρ : Env V Γ}
    {Q : Relational.Out State Unit (ExitVal V Δ) → Type}
    {c : Cover [] [] Γ} (h : Q (.inl ())) :
    Consumer.VerifyIn callOps (Table.spec table) true i Q (.drop (A := .one) (.perform (.inl (.inr (.inr .revert))) .unit c .absurd)) ρ () s :=
  .drop (.perform ⟨⟩ (fun _ _ => h) (fun b => nomatch b))

def verify (s : State) (grant : sel s = gId → s.writes 0 = true) :
    CV (Receipt (expected s)) main ⟨⟩ s := by
  refine read (.muTilde (.cut (branch (P := wrap256 s.fields.calldatasize < 4)
    (fun h => stop ⟨if_pos h⟩) (fun hl => .drop ?_))))
  refine read (.muTilde (.cut (.muTilde ?_)))
  let mid := fun (_ : Unit) (t : State) => PLift ((sel s = fId ∨ sel s = gId) ∧ s = t)
  refine .join mid ?_ ?_
  · refine .cut (branch (P := sel s = fId)
      (fun h => .drop (.cut (.covar ⟨Or.inl h,rfl⟩))) (fun nf => .drop ?_))
    refine .cut (branch (P := sel s = gId)
      (fun h => .drop (.cut (.covar ⟨Or.inr h,rfl⟩))) (fun ng => stop ⟨?_⟩))
    rw [expected,if_neg hl,if_neg nf,if_neg ng]
  · rintro _ t ⟨hit,rfl⟩
    have eq : expected s = valid s := by
      rw [expected, if_neg hl]
      cases hit with
      | inl f => exact if_pos f
      | inr g => rw [if_pos g]; split <;> rfl
    refine .drop (.cut (branch (P := wrap256 s.fields.calldatasize < 36)
      (fun h => stop ⟨eq.trans (show valid s = .inl () from if_neg (fun ok => Nat.not_lt_of_ge ok.1 h))⟩) (fun lo => .drop ?_)))
    refine .cut (branch (P := wrap256 s.fields.calldatasize < 2^255+4)
      (fun hi => .drop ?_) (fun h => stop ⟨eq.trans (show valid s = .inl () from if_neg (fun ok => h ok.2))⟩))
    have decoded : expected s = resume (sel s) (invokeF (s.fields.calldataload 4) s) :=
      eq.trans (if_pos (And.intro (Nat.le_of_not_lt lo) hi))
    refine read (.muTilde (.perform ⟨⟩ ?_ ?_))
    · intro e post
      have h : invokeF (s.fields.calldataload 4) s = .inl e := post.down
      exact ⟨decoded.trans (congrArg (resume (sel s)) h)⟩
    · intro y t post
      have h : invokeF (s.fields.calldataload 4) s = .inr (y,t) := post.down
      have wr : s.writes = t.writes := (stable _ _ ⟨⟩ _ _ post).2.2.1
      have ret : expected s = (if sel s = fId then .inr (.inr (.inl y),t) else .inr (.inl (),t.put 0 y)) :=
        decoded.trans (congrArg (resume (sel s)) h)
      refine .muTilde (.cut (branch (P := sel s = fId)
        (fun hf => .drop (.cut (.covar ⟨ret.trans (if_pos hf)⟩))) (fun nf => .drop ?_)))
      have ok := grant (hit.resolve_left nf)
      rw [wr] at ok
      refine .perform ⟨ok⟩ (fun _ h => nomatch h.down) ?_
      intro b u same
      have put : ((), t.put 0 y) = (b,u) := Sum.inr.inj same.down
      cases put
      exact .drop (.cut (.covar ⟨ret.trans (if_neg nf)⟩))

end SonatinaExamples.Stele.Reuse
