import SteleBridge.Elab
import SteleBridge.Ingested

/-! # Exact return encoding for admitted scalar and void transitions -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab

open Sonatina SonatinaExamples.Stele Frontend.Stele
open private bytesBE from SteleBridge.ABI

private theorem result_ok {types t} (ing : Ingest.resultType Ingest.abi types = .ok t) :
    types = t.toList.map Decode.scalar := by
  rcases types with _ | ⟨ty,_|_⟩
  · cases ing; rfl
  · change (some <$> Ingest.abi ty) = Except.ok t at ing
    cases h : Ingest.abi ty <;> rw [h] at ing <;> cases ing
    rw [Ingest.abi_ok h]
    rfl
  · cases ing

private theorem encodeEmpty : ABI.encodeReturnValues? [] [] = some ⟨#[]⟩ := by
  rw [ABI.encodeReturnValues?, ABI.encodeABIValues?, ABI.abiTupleHeadSize?]
  dsimp only [bind, Option.bind]
  rw [ABI.encodeABIValuesFrom?.eq_def]
  rfl

theorem emptyABI {types} (ing : Ingest.resultType Ingest.abi types = .ok none) :
    Stele.returnDataEquiv ⟨(encodePair (0,0)).toArray⟩ (some []) (.abi types) := by
  rw [result_ok ing]
  exact .abi (.returned rfl encodeEmpty)

theorem fallthroughABI {types} (ing : Ingest.resultType Ingest.abi types = .ok none) :
    Stele.returnDataEquiv ⟨(encodePair (0,0)).toArray⟩ none (.abi types) := by
  rw [result_ok ing]
  exact .abi (.fallthrough rfl rfl encodeEmpty)

private theorem encodeScalar {ty n x} (r : Represents ty n x) :
    ABI.encodeABIValue? (Decode.scalar ty) x = some (beBytes 32 n) := by
  obtain ⟨lt,rep⟩ := r
  rw [← bytesBE n lt]
  cases ty with
  | uint256 =>
    cases rep
    rw [ABI.encodeABIValue?.eq_def]
    delta ABI.encodeABIWord?
    simp [Decode.scalar,Pow.uint256,show n < EVM.twoPow 256 from lt]
  | bool =>
    rw [Decode.unpack] at rep
    split at rep
    next small =>
      cases rep
      have casesN : n = 0 ∨ n = 1 := by omega
      rcases casesN with rfl|rfl <;> rw [ABI.encodeABIValue?.eq_def] <;> rfl
    next => cases rep
  | address =>
    rw [Decode.unpack] at rep
    split at rep
    next small =>
      cases rep
      rw [ABI.encodeABIValue?.eq_def]
      change some (EVM.Word.toBytesBE (EVM.word (n % 2^160))) = _
      rw [Nat.mod_eq_of_lt small]
    next => cases rep

theorem returnedABI {types ty n x} (ing : Ingest.resultType Ingest.abi types = .ok (some ty))
    (r : Represents ty n x) :
    Stele.returnDataEquiv ⟨(encodePair (32,n)).toArray⟩ (some [x]) (.abi types) := by
  rw [result_ok ing]
  refine .abi (.returned rfl ?_)
  change ABI.encodeReturnValues? [Decode.scalar ty] [x] = some ⟨(beBytes 32 n).toArray⟩
  have fixed : ABI.isDynamicABIType (Decode.scalar ty) = false := by cases ty <;> rfl
  have size : ABI.abiTupleHeadSize? [Decode.scalar ty] = some 32 := by
    rw [ABI.abiTupleHeadSize?, ABI.abiTupleHeadSize?]
    cases ty <;> rfl
  simp [ABI.encodeReturnValues?,ABI.encodeABIValues?,ABI.encodeABIValuesFrom?.eq_def,
    encodeScalar r,size,fixed]

end SteleBridge.Elab
