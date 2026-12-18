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

def contract := (prepareContract reuse).toOption.get (by decide +kernel)

def entries := contract.procedures

def routine := entries.get ⟨0,by decide +kernel⟩

set_option backward.match.sparseCases false in
private def both : ScopedCmd L [] ABIExits → Option (Command L [] ABIExits)
  | ⟨_,.keep (.keep .nil),d⟩ => some d
  | _ => none

def dispatcherOf (c : ExtendedDecl) := (elaborateExtended c).toOption.bind both

def main : Command L [] ABIExits := (dispatcherOf contract).get (by decide +kernel)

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

def compiler := compilerFor (Δ := ABIExits) abiReturns entries (fixed := true)

def artifact : {a : Driver.Artifact compiler.target // a.source = main} :=
  (compiler.target.prepare main).toOption.get (by decide +kernel)

end SonatinaExamples.Stele.Reuse
