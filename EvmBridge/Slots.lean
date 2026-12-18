import EvmBridge.Values
import Ethereum.Theory.OpcodeLemmas

/-!
# Lossless encoding of account storage

A total map of machine words alone cannot distinguish a missing cell from an
explicit zero. The backend accepts arbitrary naturals in initial storage and
normalizes every read. Reserve the representative `wordMod` for a present zero.
A write of zero produces raw zero, matching the oracle's deletion rule.
-/

namespace EvmBridge
open Sonatina Ethereum
open Ethereum.UInt256 (ofNat)

private noncomputable def rawSlot : Option UInt256 → Nat
  | none => 0
  | some v => if v.toNat = 0 then wordMod else v.toNat

noncomputable def slotEncoding (acc : Account) : Sonatina.Storage :=
  fun k => rawSlot acc.storage[ofNat k]?

noncomputable def stored (x : Nat) : Option UInt256 :=
  if x = 0 then none else some (ofNat x)

private theorem recover (x : UInt256) : ofNat x.toNat = x :=
  congrArg UInt256.mk (Fin.ext (wrap256_of_lt x.val.isLt))

private theorem stored_raw (v : Option UInt256) : stored (rawSlot v) = v := by
  rcases v with _ | v
  · rfl
  rw [rawSlot]
  split
  · rename_i zero
    change some (ofNat wordMod) = some v
    have h := recover v
    rw [zero] at h
    exact congrArg some h
  · rename_i nz
    rw [stored, if_neg nz, recover]

theorem slotEncoding_read (acc : Account) (k : Nat) :
    wrap256 (slotEncoding acc k) = accountStorage acc k := by
  unfold slotEncoding accountStorage
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases acc.storage[ofNat k]? with
  | none => rfl
  | some v =>
    change wrap256 (rawSlot (some v)) = v.toNat
    rw [rawSlot]
    split
    · rename_i zero
      rw [zero]
      rfl
    · exact wrap256_of_lt v.val.isLt

/-- The initial account map fixes all other accounts and every non-storage
field of the owner. Slot equality uses option-valued lookups. -/
def ExactStorage (owner : AccountAddress) (initial : AccountMap)
    (st : Sonatina.Storage) (σ : AccountMap) : Prop :=
  Others owner initial σ ∧ ∃ before acc, initial.get? owner = some before ∧
    σ.get? owner = some acc ∧ { acc with storage := before.storage } = before ∧
    ∀ q, q < wordMod → acc.storage[ofNat q]? = stored (st q)

namespace ExactStorage
variable {owner : AccountAddress} {σ τ υ : AccountMap} {acc : Account}
    {st : Sonatina.Storage}

theorem entry (present : σ.get? owner = some acc) :
    ExactStorage owner σ (slotEncoding acc) σ :=
  ⟨fun _ _ => rfl, acc, acc, present, present, rfl, fun _ _ => (stored_raw _).symm⟩

theorem toStorageRel (h : ExactStorage owner σ st τ) : StorageRel owner st τ := by
  obtain ⟨_, _, a, _, found, _, slot⟩ := h
  refine ⟨a, found, fun q small => ?_⟩
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, slot q small, stored]
  split
  · rename_i zero
    rw [zero]
    rfl
  · rfl

theorem unique (h : ExactStorage owner σ st τ) (i : ExactStorage owner σ st υ) : τ = υ := by
  obtain ⟨other, before, a, present, found, fields, slot⟩ := h
  obtain ⟨other', before', a', present', found', fields', slot'⟩ := i
  obtain rfl := Option.some.inj (present.symm.trans present')
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change τ.get? k = υ.get? k
  by_cases eq : k = owner
  · subst k
    rw [found, found']
    have stores : a.storage = a'.storage := by
      apply Std.ExtTreeMap.ext_getElem?
      intro q
      have e := (slot q.toNat q.val.isLt).trans (slot' q.toNat q.val.isLt).symm
      rw [recover] at e
      exact e
    have e := congrArg (fun x : Account => { x with storage := a.storage }) (fields.trans fields'.symm)
    change some a = some a'
    exact congrArg some (e.trans (by rw [stores]))
  · exact (other k eq).trans (other' k eq).symm

private theorem stored_wrap (v : Nat) : stored (wrap256 v) =
    if ofNat v == default then none else some (ofNat v) := by
  rw [stored, ofNat_wrap256]
  have same : wrap256 v = 0 ↔ ofNat v = default :=
    ⟨fun e => congrArg UInt256.mk (Fin.ext e), fun e => congrArg UInt256.toNat e⟩
  simp only [same, beq_iff_eq]

theorem write (h : ExactStorage owner σ st τ) (found : τ.get? owner = some acc)
    (k v : Nat) :
    ExactStorage owner σ (Machine.store st k v)
      (τ.insert owner (acc.updateStorage (ofNat k) (ofNat v))) := by
  obtain ⟨other, before, a, present, found', fields, slot⟩ := h
  obtain rfl := Option.some.inj (found'.symm.trans found)
  refine ⟨?_, before, _, present, Std.ExtTreeMap.getElem?_insert_self, ?_, ?_⟩
  · intro q ne
    have hc : compare owner q ≠ .eq := mt Std.LawfulEqCmp.eq_of_compare (Ne.symm ne)
    rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, if_neg hc]
    exact other q ne
  · unfold Account.updateStorage
    split <;> exact fields
  · intro q small
    by_cases same : q = wrap256 k
    · subst q
      rw [Machine.store_same, stored_wrap, ofNat_wrap256, Account.updateStorage]
      split
      · exact Std.ExtTreeMap.getElem?_erase_self
      · exact Std.ExtTreeMap.getElem?_insert_self
    · have ne : ofNat k ≠ ofNat q := by
        intro eq
        exact same ((wrap256_of_lt small).symm.trans (congrArg UInt256.toNat eq.symm))
      have hc : compare (ofNat k) (ofNat q) ≠ .eq := mt Std.LawfulEqCmp.eq_of_compare ne
      rw [Machine.store_other st same, ← slot q small, Account.updateStorage]
      split
      · change (a.storage.erase _)[_]? = _
        rw [Std.ExtTreeMap.getElem?_erase, if_neg hc]
      · change (a.storage.insert _ _)[_]? = _
        rw [Std.ExtTreeMap.getElem?_insert, if_neg hc]

end ExactStorage
end EvmBridge
