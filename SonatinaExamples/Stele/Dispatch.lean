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

def resume (id : Nat) : Relational.Out State Unit Nat → Relational.Out State Unit (Nat × Nat)
  | .inl _ => .inl ()
  | .inr (r,s) => if id = fId then .inr ((32,r),s) else .inr ((0,0),s.put 0 r)

def valid (s : State) : Relational.Out State Unit (Nat × Nat) :=
  if 36 ≤ wrap256 s.fields.calldatasize ∧ wrap256 s.fields.calldatasize < 2^255+4 then resume (sel s) (invokeF (s.fields.calldataload 4) s)
  else .inl ()

def expected (s : State) : Relational.Out State Unit (Nat × Nat) :=
  if wrap256 s.fields.calldatasize < 4 then .inl ()
  else if sel s = fId then valid s
  else if sel s = gId then valid s else .inl ()

def Receipt (x : Relational.Out State Unit (Nat × Nat))
    (y : Relational.Out State Unit (ExitVal V [Pair])) := PLift (x = CallTable.reply y)

abbrev CV {D Γ} := @Command.Verify Lc V State Unit callOps (Table.spec table) true D Γ

private def read {s : State} {A Γ Δ Θ D E} {i : Thin E D} {op : CallEnv () A W}
    {Q : Relational.Out State Unit (ExitVal V D) → Type}
    {ρ : Env V Θ} {p : Producer Lc A Γ} {c : Cover Γ Δ Θ} {k : Consumer Lc W E Δ}
    (next : Consumer.VerifyIn callOps (Table.spec table) true i Q k (c.split ρ).2
       (CallEnv.read (V := V) s.fields op (p.evalVal V callOps (c.split ρ).1)) s) :
    Command.VerifyIn callOps (Table.spec table) true i Q (.perform (.inl (.inl op)) p c k) ρ s :=
  .perform ⟨⟩ (fun _ h => nomatch h.down) (by
    intro b t h
    have eq : (CallEnv.read (V := V) s.fields op (p.evalVal V callOps (c.split ρ).1),s) = (b,t) :=
      Sum.inr.inj h.down
    cases eq
    exact next)

private def branch {s : State} {Γ Δ Θ D U U₁ U₂} {P : Prop} [Decidable P]
    {Q : Relational.Out State Unit (ExitVal V D) → Type}
    {ρ : Env V Θ} {i : Thin U D} {e : Cover U₁ U₂ U}
    {l : Consumer Lc .one U₁ Γ} {c : Cover Γ Δ Θ} {r : Consumer Lc .one U₂ Δ}
    (yes : P → Consumer.VerifyIn callOps (Table.spec table) true (e.thinRight.comp i) Q r (c.split ρ).2 () s)
    (no : ¬ P → Consumer.VerifyIn callOps (Table.spec table) true (e.thinLeft.comp i) Q l (c.split ρ).1 () s) :
    Consumer.VerifyIn callOps (Table.spec table) true i Q (.caseSum l e c r) ρ (if P then Sum.inr () else Sum.inl ()) s := by
  by_cases ok : P
  · rw [if_pos ok]; exact .inr (yes ok)
  · rw [if_neg ok]; exact .inl (no ok)

private def stop {s : State} {Γ D} {i : Thin [] D} {ρ : Env V Γ}
    {Q : Relational.Out State Unit (ExitVal V D) → Type}
    {c : Cover [] [] Γ} (h : Q (.inl ())) :
    Consumer.VerifyIn callOps (Table.spec table) true i Q (.drop (A := .one) (.perform (.inl (.inr (.inr .revert))) .unit c .absurd)) ρ () s :=
  .drop (.perform ⟨⟩ (fun _ _ => h) (fun b => nomatch b))

def verify (s : State) (grant : sel s = gId → s.writes 0 = true) :
    CV (Receipt (expected s)) main ⟨⟩ s := by
  refine read (.muTilde (.cut (branch (P := wrap256 s.fields.calldatasize < 4)
    (fun h => stop ⟨if_pos h⟩) (fun hl => .drop ?_))))
  rw [expected, if_neg hl]
  refine read (.muTilde (.cut (.muTilde ?_)))
  let mid := fun (_ : Unit) (t : State) => PLift ((sel s = fId ∨ sel s = gId) ∧ s = t)
  refine .join mid ?_ ?_
  · refine .cut (branch (P := sel s = fId)
      (fun h => .drop (.cut (.covar ⟨Or.inl h,rfl⟩))) (fun nf => .drop ?_))
    refine .cut (branch (P := sel s = gId)
      (fun h => .drop (.cut (.covar ⟨Or.inr h,rfl⟩))) (fun ng => stop ⟨?_⟩))
    rw [if_neg nf,if_neg ng]; rfl
  · rintro _ t ⟨hit,rfl⟩
    have eq : (if sel s = fId then valid s else if sel s = gId then valid s else .inl ()) = valid s := by
      cases hit with
      | inl f => exact if_pos f
      | inr g => rw [if_pos g]; split <;> rfl
    rw [eq,valid]
    refine .drop (.cut (branch (P := wrap256 s.fields.calldatasize < 36)
      (fun h => stop ⟨if_neg (fun ok => Nat.not_lt_of_ge ok.1 h)⟩) (fun lo => .drop ?_)))
    refine .cut (branch (P := wrap256 s.fields.calldatasize < 2^255+4)
      (fun hi => .drop ?_) (fun h => stop ⟨if_neg (fun ok => h ok.2)⟩))
    rw [if_pos (And.intro (Nat.le_of_not_lt lo) hi)]
    refine read (.muTilde (.perform ⟨⟩ ?_ ?_))
    · intro e post
      have h : invokeF (s.fields.calldataload 4) s = .inl e := post.down
      refine ⟨?_⟩
      rw [h]; rfl
    · intro y t post
      have h : invokeF (s.fields.calldataload 4) s = .inr (y,t) := post.down
      have wr : s.writes = t.writes := (stable _ _ _ _ post).2.2.1
      rw [h,resume]
      refine .muTilde (.cut (branch (P := sel s = fId)
        (fun hf => .drop (.cut (.covar ⟨if_pos hf⟩))) (fun nf => .drop ?_)))
      rw [if_neg nf]
      have ok := grant (hit.resolve_left nf)
      rw [wr] at ok
      refine .perform ⟨ok⟩ (fun _ h => nomatch h.down) ?_
      intro b u same
      have put : ((), t.put 0 y) = (b,u) := Sum.inr.inj same.down
      cases put
      exact .drop (.cut (.covar ⟨rfl⟩))

end SonatinaExamples.Stele.Reuse
