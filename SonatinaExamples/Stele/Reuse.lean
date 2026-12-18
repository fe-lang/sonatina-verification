import Frontend.Stele
import Frontend.Stele.Contracts
import SonatinaExamples.Stele.ABI
import SonatinaExamples.Stele.Verify
import SonatinaExamples.Stele.Link

/-! # Checked arithmetic shared between a public method and a storage update -/

set_option autoImplicit false
namespace SonatinaExamples.Stele.Reuse
open Sonatina Sonatina.Sequent Sonatina.Binding _root_.Frontend.Stele
open Sonatina.Typed.Lower (callFields)

def routine : Sonatina.Frontend.TCmd L [W] [W] :=
  (elaborateRoutine reuse "f").toOption.get (by decide +kernel)

set_option backward.match.sparseCases false in
private def both : ScopedCmd Lc [] ABIExits → Option (Command Lc [] ABIExits)
  | ⟨_,.keep (.keep .nil),d⟩ => some d
  | _ => none

def main : Command Lc [] ABIExits :=
  ((elaborateShared reuse "f").toOption.bind both).get (by decide +kernel)

theorem affineFits (v : Nat) : 2 * v + 1 < wordMod ↔ v < 2^255 := by
  constructor
  · intro ok
    apply Nat.lt_of_not_le
    intro large
    exact (Nat.not_le_of_lt ok) (Nat.le_trans (Nat.mul_le_mul_left 2 large)
      (Nat.le_add_right (2*v) 1))
  · intro small
    have h := Nat.mul_le_mul_left 2 small
    rw [Nat.mul_succ] at h
    exact h

def invokeF (v : Nat) (s : State) : Relational.Out State Unit Nat :=
  if wrap256 s.fields.callvalue = 0 then
    if wrap256 v < 2^255 then .inr (wrap256 (wrap256 (v * 2) + 1),s) else .inl ()
  else .inl ()

theorem correct (v : Nat) (h : v < 2^255) :
    wrap256 (wrap256 (v * 2) + 1) = 2 * v + 1 := by
  have fit := (affineFits _).mpr h
  rw [Nat.mul_comm, wrap256_of_lt (Nat.lt_of_succ_lt fit),wrap256_of_lt fit]

def verifyRoutine (v : Nat) (s : State) :
    Command.VerifyIn ops spec true routine.thinΔ (fun y => PLift (invokeF v s = CallTable.reply y))
      routine.term (routine.thinΓ.select (v,⟨⟩)) s := by
  refine readField (.muTilde (.cut (checked (P := wrap256 s.fields.callvalue = 0)
    (fun hv => .drop ?_) (fun hv => .drop ?_))))
  · refine .cut (checked (P := wrap256 v < 2^255) (fun ok => .drop ?_) (fun bad => .drop ?_))
    · refine .cut (.covar ⟨?_⟩)
      rw [invokeF, if_pos hv, if_pos ok]
      rfl
    · exact .perform ⟨⟩ (fun _ _ => ⟨by rw [invokeF, if_pos hv, if_neg bad]; rfl⟩) (fun b => nomatch b)
  · exact .perform ⟨⟩ (fun _ _ => ⟨by rw [invokeF, if_neg hv]; rfl⟩) (fun b => nomatch b)

def table : Table where
  calls := {
    body _ := routine
    pre _ _ _ := PUnit
    post _ v s _ out := PLift (invokeF v s = out)
    verify _ x s _ := verifyRoutine x s }
  all _ _ _ := ⟨⟩

theorem writesPreserved {v s y t} (post : table.calls.post () v s ⟨⟩ (.inr (y,t))) :
    s.writes = t.writes := by
  have h : invokeF v s = .inr (y,t) := post.down
  unfold invokeF at h
  split at h
  · split at h <;> cases h
    rfl
  · cases h

def compiler := sharedCompiler table

def artifact : {a : Driver.Artifact compiler.target // a.source = main} :=
  (compiler.target.prepare main).toOption.get (by decide +kernel)

end SonatinaExamples.Stele.Reuse
