import SteleBridgeAuto.Constructor.Inputs
import SteleBridgeAuto.Constructor.Simulation
import SteleBridge.Relocation

/-! # Resolving the constructor's output tuple

Relocations are ordered by byte offset. A repeated immutable contributes
one copy for each occurrence, and unused declarations have no patch site.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Creation
open Frontend.Stele Frontend.Stele.Internal Frontend.Stele.Constructor
open Sonatina Sonatina.Sequent Sonatina.Typed.Lower
open Reasoning.Immutables Elab

def resultParam (imms : List Param) (slot : Nat × Nat × String) : Param :=
  let key := slot.2.2
  ⟨privateName key, ((imms.find? (·.name == key)).map Param.ty).getD .uint256⟩

def outputs (imms : List Param) (code : List Opcode) : List Param :=
  (Template.sites 0 code).map (resultParam imms)

def offsets (code : List Opcode) := (Template.sites 0 code).map Prod.fst

private theorem wordValue {ty n v} (r : Represents ty n v) :
    Stele.valueToWord v = some (Ethereum.UInt256.ofNat n) := by
  obtain ⟨lt,dec⟩ := r
  cases ty with
  | uint256 =>
    cases dec
    simp [Stele.valueToWord,EVM.wordOfInt,Int.not_lt.mpr (Int.natCast_nonneg n)]; rfl
  | bool =>
    rw [Decode.unpack] at dec
    split at dec
    · cases dec
      have casesN : n = 0 ∨ n = 1 := by omega
      rcases casesN with rfl|rfl <;> rfl
    · contradiction
  | address =>
    rw [Decode.unpack] at dec
    split at dec
    next small =>
      cases dec
      change some (Ethereum.UInt256.ofNat (n % 2^160)) = _
      rw [Nat.mod_eq_of_lt small]
    · contradiction

private theorem unpackField {imms site l x}
    (h : Field (resultParam imms site) l x) : x = (wordsOf l.imms site.2.2).toNat := by
  obtain ⟨v,look,rep⟩ := h
  change l.get? (privateName site.2.2) = _ at look
  rw [Data.private_get] at look
  rw [wordsOf_of_get look (wordValue rep)]
  exact (wrap256_of_lt rep.1).symm

private theorem encodeFrame (sites : List (Nat × Nat × String)) {imms l x}
    (h : Packed (sites.map (resultParam imms)) l x) :
    enc (frame (sites.map (resultParam imms))) x =
      sites.map (fun p => (wordsOf l.imms p.2.2).toNat) := by
  induction sites with
  | nil => rfl
  | cons p sites ih =>
    cases sites with
    | nil => exact congrArg (fun n => [n]) (unpackField h)
    | cons q sites =>
      change Field (resultParam imms p) l x.1 ∧ Packed ((q::sites).map (resultParam imms)) l x.2 at h
      exact congrArg₂ List.cons (unpackField h.1) (ih h.2)

theorem publishes {imms code l x}
    (h : Packed (outputs imms code) l x) :
    ∃ words : List (Nat × Ethereum.UInt256), offsets code = words.map Prod.fst ∧
      enc (frame (outputs imms code)) x = words.map (fun p => p.2.toNat) ∧
      Reasoning.Theory.writeCascade (Template.image code) words = runtimeCodeOf code l.imms := by
  refine ⟨(Template.relocations code).writes (wordsOf l.imms),?_,?_,?_⟩
  · simp [Reasoning.Immutables.Layout.writes,Template.relocations,offsets,List.map_map,Function.comp_def]
  · simpa [Reasoning.Immutables.Layout.writes,Template.relocations,outputs,List.map_map,Function.comp_def]
      using encodeFrame (Template.sites 0 code) h
  · exact Template.deployed code l.imms (CallData.basic 0 0 [] (fun _ => 0))

end SteleBridge.Creation
