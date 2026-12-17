import Frontend.Stele
import Frontend.Stele.Contracts
import SonatinaExamples.Stele.Compiler
import SonatinaExamples.Stele.Verify
import SonatinaExamples.Stele.ABI

/-! # Exact ABI and execution for the read-only truth transition -/

set_option autoImplicit false

namespace SonatinaExamples.Stele.Truth
open Sonatina Sonatina.Sequent _root_.Frontend.Stele
open Sonatina.Typed.Lower (callFields)

def truthTerm : Term := (elaborate truth).toOption.get (by decide +kernel)

def expected (f : CallEnv.Fields Nat) : Option Nat :=
  if wrap256 f.calldatasize < 4 then none else
  if wrap256 (wrap256 (f.calldataload 0) / 2^224) = 0x9e9f51d2 then
    if wrap256 f.calldatasize = 4 then
      if wrap256 f.callvalue = 0 then some 1 else none
    else none
  else none

def verify (s : State) :
    Command.Verify ops spec true (Result s (expected s.fields)) truthTerm ⟨⟩ s := by
  refine readField (.muTilde (.cut (checked (P := wrap256 s.fields.calldatasize < 4)
    (fun h => fail (if_pos h)) (fun hl => .drop ?_))))
  rw [expected, if_neg hl]
  refine readField (.muTilde (.cut (checked
    (P := wrap256 (wrap256 (s.fields.calldataload 0) / 2^224) = 0x9e9f51d2)
    (fun he => .drop ?_) (fun h => fail (if_neg h)))))
  rw [if_pos he]
  refine .cut (checked (P := wrap256 s.fields.calldatasize = 4)
    (fun he' => .drop ?_) (fun h => fail (if_neg h)))
  rw [if_pos he']
  refine readField (.muTilde (.cut (checked (P := wrap256 s.fields.callvalue = 0)
    (fun hv => .drop ?_) (fun h => fail (if_neg h)))))
  exact .cut (.covar ⟨if_pos hv, rfl⟩)

theorem expectedABI (cd : CallData) (h : cd.size < wordMod) :
    expected (callFields cd) =
      if cd.size = 4 ∧ readBE 4 cd.bytes = 0x9e9f51d2 ∧ wrap256 cd.callvalue = 0 then
        some 1 else none := by
  unfold expected
  rw [ABI.size cd h, ABI.pick, ABI.value]
  by_cases ok : cd.size = 4 ∧ readBE 4 cd.bytes = 0x9e9f51d2 ∧ wrap256 cd.callvalue = 0
  · have long : ¬ cd.size < 4 := ok.1.symm ▸ Nat.lt_irrefl _
    rw [if_pos ok, if_neg long, if_pos ok.2.1, if_pos ok.1, if_pos ok.2.2]
  · rw [if_neg ok]
    by_cases short : cd.size < 4
    · exact if_pos short
    rw [if_neg short]
    by_cases sel : readBE 4 cd.bytes = 0x9e9f51d2
    · rw [if_pos sel]
      by_cases len : cd.size = 4
      · rw [if_pos len]
        exact if_neg (fun paid => ok ⟨len,sel,paid⟩)
      · exact if_neg len
    · exact if_neg sel

def artifact : Artifact truthTerm := (compile truthTerm).toOption.get (by decide +kernel)

theorem run (cd : CallData) (w : World) :
    ∃ g, Backend.Within artifact.val.metrics.gas g ∧
      Machine.EndsIn cd artifact.val.code (fun _ => False) ⟨0,[],w⟩ g
        (outcome w (expected (callFields cd))) :=
  execute artifact cd w _ (verify (entry cd w))

/-- The return is the ABI word one exactly on a four-byte call carrying
the designated selector and zero value. Reverts also have empty access. -/
theorem runABI (cd : CallData) (w : World) (h : cd.size < wordMod) :
    ∃ g, Backend.Within artifact.val.metrics.gas g ∧
      Machine.EndsIn cd artifact.val.code (fun _ => False) ⟨0,[],w⟩ g
        (outcome w (if cd.size = 4 ∧ readBE 4 cd.bytes = 0x9e9f51d2 ∧
          wrap256 cd.callvalue = 0 then some 1 else none)) := by
  rw [← expectedABI cd h]
  exact run cd w

end SonatinaExamples.Stele.Truth
