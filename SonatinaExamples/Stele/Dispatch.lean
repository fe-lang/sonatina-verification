import SonatinaExamples.Stele.Reuse

/-! # The mixed ABI and its storage footprint

Only the forwarding selector can use the write permission. Slot zero
is the entire footprint, even at intermediate execution points. -/

set_option autoImplicit false
namespace SonatinaExamples.Stele.Reuse
open Sonatina Sonatina.Sequent Sonatina.Binding _root_.Frontend.Stele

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

abbrev CV {Γ Δ} := Command.Verify (L := L) ops spec true (Γ := Γ) (Δ := Δ)

private def stop {s : State} {Γ Δ} {i : Thin [] Δ} {ρ : Env V Γ}
    {Q : Relational.Out State Unit (ExitVal V Δ) → Type}
    {c : Cover [] [] Γ} (h : Q (.inl ())) :
    Consumer.VerifyIn ops spec true i Q (.drop (A := .one) (.perform (.inr (.inr .revert)) .unit c .absurd)) ρ () s :=
  .drop (.perform ⟨⟩ (fun _ _ => h) (fun b => nomatch b))

private def affine (x : Nat) := if wrap256 x < 2^255 then
    (Sum.inr (wrap256 (wrap256 (x * 2) + 1),())) else Sum.inl ()

private def verifyAffine (v : Nat) : Command.VerifyIn (L := Leaf) Procedure.ops Procedure.spec true
    routine.code.body.thinΔ (fun out => PLift (CallTable.exit (affine v) = out))
    routine.code.body.term (routine.code.body.thinΓ.select (v,⟨⟩)) () := by
  refine .cut (Consumer.VerifyIn.caseSum _ ?_ ?_)
  · intro _ h
    change (if wrap256 v < 2^255 then Sum.inr () else Sum.inl ()) = _ at h
    unfold affine
    split at h
    · cases h
    · rename_i nh
      rw [if_neg nh]
      exact .drop (.perform ⟨⟩ (fun _ _ => ⟨rfl⟩) (fun b => nomatch b))
  · intro _ h
    change (if wrap256 v < 2^255 then Sum.inr () else Sum.inl ()) = _ at h
    unfold affine
    split at h
    · rename_i hv
      rw [if_pos hv]
      exact .drop (.cut (.covar ⟨rfl⟩))
    · cases h

private theorem reply (v : Nat) (s : State) :
    routine.code.respond v () s = if wrap256 v < 2^255 then
      .inr (wrap256 (wrap256 (v * 2) + 1),s) else .inl () := by
  have h := ((verifyAffine v).run Procedure.evidence (routine.code.path v)).down
  have h' := congrArg CallTable.reply h
  have ha : affine v = routine.code.result v := (CallTable.reply_exit _).symm.trans (h'.trans (CallTable.reply_exit _))
  unfold Procedure.respond
  rw [← ha]
  unfold affine
  by_cases hv : wrap256 v < 2^255
  · rw [if_pos hv,if_pos hv]
  · rw [if_neg hv,if_neg hv]

private theorem response (s : State) (v : Nat) (hv : wrap256 s.fields.callvalue = 0)
    (table : s.aux.procedures = entries) :
    invokeF v s = Table.respond s.aux.procedures (⟨0,Nat.zero_lt_succ 0⟩ : Fin 1) v () s := by
  rw [invokeF,if_pos hv,table]
  exact (reply v s).symm

private theorem paid (s : State) (v : Nat) (h : ¬ wrap256 s.fields.callvalue = 0) :
    resume (sel s) (invokeF v s) = .inl () := by
  rw [invokeF,if_neg h]; rfl

private theorem preservesState (s : State) (v y : Nat) (t : State)
    (h : invokeF v s = .inr (y,t)) : t = s := by
  unfold invokeF at h
  split at h
  case isFalse => cases h
  split at h
  · cases h; rfl
  · cases h

private def abort : Command L [] [] :=
  .perform (.inr (.inr .revert)) .unit .nil .absurd

/-- Factor the common ABI checks at the two entry points. -/
private def unpaid {A} (k : Command L [W] [A]) : Command L [W] [A] :=
  .perform (.inl .callvalue) .unit (.right .nil) (.muTilde
    (.cut (.prim .eq (.pair .var (.left .nil) (.prim .zero .unit))) (.left (.right .nil))
      (.caseSum (.drop abort) (.right .nil) (.right .nil) (.drop k))))

private def decoded {A} (k : Command L [W] [A]) : Command L [W] [A] :=
  .cut (.prim .lt (.pair .var (.left .nil) (.prim (.literal 36) .unit))) (.both .nil)
    (.caseSum (.drop
      (.cut (.prim .lt (.pair .var (.left .nil) (.prim (.literal (2^255+4)) .unit))) (.left .nil)
        (.caseSum (.drop abort) .nil (.right .nil) (.drop
          (.perform (.inl .calldataload) (.prim (.literal 4) .unit) .nil (.muTilde (unpaid k)))))))
      (.left .nil) (.left .nil) (.drop abort))

private def decode {A} (s : State) (eq : expected s = valid s) (k : Command L [W] [A])
    (i : Thin [A] ABIExits)
    (next : wrap256 s.fields.callvalue = 0 →
      expected s = resume (sel s) (invokeF (s.fields.calldataload 4) s) →
      Command.VerifyIn ops spec true i (Receipt (expected s)) k (s.fields.calldataload 4,⟨⟩) s) :
    Command.VerifyIn ops spec true i (Receipt (expected s)) (decoded k) (s.fields.calldatasize,⟨⟩) s := by
  refine .cut (checked (P := wrap256 s.fields.calldatasize < 36)
    (fun h => stop ⟨eq.trans (show valid s = .inl () from if_neg (fun ok => Nat.not_lt_of_ge ok.1 h))⟩)
    (fun lo => .drop ?_))
  refine .cut (checked (P := wrap256 s.fields.calldatasize < 2^255+4)
    (fun hi => .drop ?_) (fun h => stop ⟨eq.trans (show valid s = .inl () from if_neg (fun ok => h ok.2))⟩))
  have dec : expected s = resume (sel s) (invokeF (s.fields.calldataload 4) s) :=
    eq.trans (if_pos (And.intro (Nat.le_of_not_lt lo) hi))
  refine readField (.muTilde (readField (.muTilde (.cut (checked (P := wrap256 s.fields.callvalue = 0)
    (fun hv => .drop ?_) (fun h => stop ⟨dec.trans (paid _ _ h)⟩))))))
  cases i with
  | skip i => cases i with | keep i => cases i; exact next hv dec | skip i => cases i
  | keep i => cases i with | skip i => cases i; exact next hv dec

private def invoke {A} (k : Command L [W] [A]) : Command L [W] [A] :=
  .perform (.inr (.inr (.extra (.call (.call (⟨0,Nat.zero_lt_succ 0⟩ : Fin 1)))))) .var (.left .nil) (.muTilde k)

private def f : Command L [W] [W] :=
  invoke (.cut .var (.left .nil) .covar)

private def g : Command L [W] [.one] :=
  unpaid (invoke (.perform (.inr (.inl .store)) (.pair (.prim .zero .unit) (.right .nil) .var)
    (.left .nil) (.drop (.cut .unit .nil .covar))))

private def matchesId (id : Nat) : Producer L Bit [W] :=
  .prim .eq (.pair (.prim .div (.pair .var (.left .nil) (.prim (.literal (2^224)) .unit)))
    (.left .nil) (.prim (.literal id) .unit))

/-- Expose the computed supports once so that reasoning about the two
method arms does not repeatedly unfold the complete elaborator. -/
private def dispatcher : Command L [] ABIExits :=
  .perform (.inl .calldatasize) .unit .nil (.muTilde
    (.cut (.prim .lt (.pair .var (.left .nil) (.prim (.literal 4) .unit))) (.both .nil)
      (.caseSum (.drop
        (.perform (.inl .calldataload) (.prim .zero .unit) (.right .nil) (.muTilde
          (.cut (matchesId fId) (.both (.right .nil))
            (.caseSum (.drop
              (.cut (matchesId gId) (.left (.right .nil))
                (.caseSum (.drop abort) (.right .nil) (.right .nil) (.drop (decoded g)))))
              (.left (.both .nil)) (.left (.right .nil)) (.drop (decoded f)))))))
        (.left .nil) (.left (.left .nil)) (.drop abort))))

/-- Expose the table spine separately from the command supports. -/
private def view : ExtendedDecl := {contract with procedures := [routine]}

private theorem contract_eq : contract = view := (rfl)

private theorem expanded : dispatcherOf view = some dispatcher := (rfl)

private theorem main_eq : main = dispatcher := by
  apply Option.some.inj
  unfold main
  rw [Option.some_get,contract_eq,expanded]

def verify (s : State) (table : s.aux.procedures = entries) (grant : sel s = gId → s.writes 0 = true) :
    CV (Receipt (expected s)) main ⟨⟩ s := by
  rw [main_eq]
  refine readField (.muTilde (.cut (checked (P := wrap256 s.fields.calldatasize < 4)
    (fun h => stop ⟨if_pos h⟩) (fun hl => .drop ?_))))
  refine readField (.muTilde (.cut (checked (P := sel s = fId)
    (fun hf => .drop ?_) (fun nf => .drop ?_))))
  · have eq : expected s = valid s := by rw [expected,if_neg hl,if_pos hf]
    refine decode s eq f (.skip (.keep .nil)) ?_
    intro hv decoded
    have h := response s (s.fields.calldataload 4) hv table
    refine .perform ⟨⟩ ?_ ?_
    · intro e post
      exact ⟨decoded.trans (congrArg (resume (sel s)) (h.trans post.down))⟩
    · intro y t post
      have ret := decoded.trans (congrArg (resume (sel s)) (h.trans post.down))
      exact .muTilde (.cut (.covar ⟨ret.trans (if_pos hf)⟩))
  · refine .cut (checked (P := sel s = gId) (fun hg => .drop ?_) (fun h => stop ⟨?_⟩))
    · have eq : expected s = valid s := by rw [expected,if_neg hl,if_neg nf,if_pos hg]
      refine decode s eq g (.keep (.skip .nil)) ?_
      intro hv decoded
      refine readField (.muTilde (.cut (checked (P := wrap256 s.fields.callvalue = 0)
        (fun _ => .drop ?_) (fun h => (h hv).elim))))
      have h := response s (s.fields.calldataload 4) hv table
      refine .perform ⟨⟩ ?_ ?_
      · intro e post
        exact ⟨decoded.trans (congrArg (resume (sel s)) (h.trans post.down))⟩
      · intro y t post
        have ret := decoded.trans (congrArg (resume (sel s)) (h.trans post.down))
        have wr := preservesState s (s.fields.calldataload 4) y t (h.trans post.down)
        have ok := grant hg
        rw [← wr] at ok
        refine .muTilde (.perform ⟨ok⟩ (fun _ h => nomatch h.down) ?_)
        intro b u same
        have put : ((), t.put 0 y) = (b,u) := Sum.inr.inj same.down
        cases put
        exact .drop (.cut (.covar ⟨ret.trans (if_neg nf)⟩))
    · rw [expected,if_neg hl,if_neg nf,if_neg h]

end SonatinaExamples.Stele.Reuse
