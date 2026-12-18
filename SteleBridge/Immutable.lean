import SteleBridge.Elab

/-! # Immutable words implement the declared scalar representations. -/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Frontend.Stele

private theorem wordRep {t : ABI.ElemType} {ty : Frontend.Stele.Ty} {v : Stele.Value}
    (kind : Ingest.scalar t = .ok ty) (ok : Stele.elemValueFits t v = true) :
    ∃ w, Stele.valueToWord v = some w ∧ Represents ty (wrap256 w.toNat) v := by
  cases t with
  | bool =>
    cases kind
    cases v <;> try cases ok
    rename_i b
    cases b <;> exact ⟨_,rfl,by decide,rfl⟩
  | address =>
    cases kind
    cases v <;> try cases ok
    rename_i a
    refine ⟨Ethereum.UInt256.ofNat a.val,rfl,?_⟩
    have lt : a.val < 2^160 := a.isLt
    have fit := lt.trans (by decide : 2^160 < wordMod)
    rw [Ethereum.UInt256.toNat_ofNat_of_lt fit,wrap256_of_lt fit]
    refine ⟨fit,?_⟩
    rw [Decode.unpack,if_pos lt]
    exact congrArg (fun b => some (Stele.Value.address b)) (Fin.ext (Nat.mod_eq_of_lt lt))
  | int i =>
    cases i with
    | sint => cases kind
    | uint bits =>
      change (if bits.val = 256 then Except.ok Frontend.Stele.Ty.uint256 else .error "expected uint256") = .ok ty at kind
      split at kind
      · rename_i bits256
        cases kind
        cases v <;> try cases ok
        rename_i i
        change decide (0 ≤ i ∧ i < 2 ^ bits.val) = true at ok
        rw [bits256] at ok
        obtain ⟨nn,lt⟩ := of_decide_eq_true ok
        have less : i.toNat < wordMod := by
          change i.toNat < 2^256
          exact Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg nn]; exact lt)
        refine ⟨EVM.wordOfInt i,rfl,?_⟩
        rw [EVM.wordOfInt,if_neg (not_lt.mpr nn)]
        change Represents .uint256 (wrap256 (Ethereum.UInt256.ofNat i.toNat).toNat) (.int i)
        rw [Ethereum.UInt256.toNat_ofNat_of_lt less,wrap256_of_lt less]
        exact ⟨less,by rw [Decode.unpack, Int.toNat_of_nonneg nn]⟩
      · cases kind
  | _ => cases kind

theorem immutableReads {b : Ingest.Bindings} {c : Stele.ContractDecl} {imms : Stele.Store}
    (fit : Stele.immutablesFit c imms)
    (decl : ∀ d ∈ b.immutables, ∃ t, Stele.immutableType? c d.name = some t ∧ Ingest.scalar t = .ok d.ty) :
    ImmutableReads b imms (valOf imms) := by
  intro _ d mem
  obtain ⟨t,found,kind⟩ := decl d mem
  unfold Stele.immutableType? at found
  cases h : c.immutables.find? (·.name == d.name) with
  | none => rw [h] at found; cases found
  | some a =>
    rw [h] at found
    cases found
    obtain ⟨v,get,ok⟩ := fit a (List.mem_of_find?_eq_some h)
    have test := List.find?_some h
    have name : a.name = d.name := eq_of_beq test
    rw [name] at get
    obtain ⟨w,hw,rep⟩ := wordRep kind ok
    exact ⟨v,get,by rw [valOf,Reasoning.Immutables.wordsOf_of_get get hw]; exact rep⟩

end SteleBridge.Elab
