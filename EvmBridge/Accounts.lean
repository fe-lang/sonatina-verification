import EvmBridge.Slots

/-! Both key spaces use the lossless slot representation. A missing owner
reads as zero and writes leave the map unchanged. -/

namespace EvmBridge
open Sonatina Ethereum
open Ethereum.UInt256 (ofNat)
open private EvmBridge.rawSlot EvmBridge.stored_raw EvmBridge.recover
  EvmBridge.ExactStorage.stored_wrap from EvmBridge.Slots

noncomputable def persistentAt (σ : AccountMap) (owner : AccountAddress) : Sonatina.Storage :=
  (σ.get? owner).elim (fun _ => 0) slotEncoding

noncomputable def transientAt (σ : AccountMap) (owner : AccountAddress) : Sonatina.Storage :=
  (σ.get? owner).elim (fun _ => 0) (fun acc k => EvmBridge.rawSlot acc.tstorage[ofNat k]?)

def ExactSlots (st : Sonatina.Storage) (slots : Ethereum.Storage) :=
  ∀ k : Nat, k < wordMod → slots[ofNat k]? = stored (st k)

def ExactAccount (owner : AccountAddress) (initial : AccountMap) (present : Bool)
    (st tr : Sonatina.Storage) (σ : AccountMap) : Prop :=
  Others owner initial σ ∧
  if present then
    ∃ before acc, initial.get? owner = some before ∧ σ.get? owner = some acc ∧
      { acc with storage := before.storage, tstorage := before.tstorage } = before ∧
      ExactSlots st acc.storage ∧ ExactSlots tr acc.tstorage
  else initial.get? owner = none ∧ σ.get? owner = none ∧
    st = (fun _ => 0) ∧ tr = (fun _ => 0)

namespace ExactSlots
variable {st : Sonatina.Storage} {m m' : Ethereum.Storage}

theorem read (h : ExactSlots st m) (k : Nat) (small : k < wordMod) :
    m.getD (ofNat k) ⟨0⟩ = ofNat (st k) := by
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?, h k small, stored]
  split
  · rename_i zero; rw [zero]; rfl
  · rfl

theorem unique (h : ExactSlots st m) (i : ExactSlots st m') : m = m' := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  have eq := (h k.toNat k.val.isLt).trans (i k.toNat k.val.isLt).symm
  rw [EvmBridge.recover] at eq
  exact eq

theorem write (slot : ExactSlots st m) (k v : Nat) :
    ExactSlots (Machine.store st k v)
      (if ofNat v == default then m.erase (ofNat k) else m.insert (ofNat k) (ofNat v)) := by
  intro q small
  by_cases same : q = wrap256 k
  · subst q
    rw [Machine.store_same, EvmBridge.ExactStorage.stored_wrap, ofNat_wrap256]
    split
    · exact Std.ExtTreeMap.getElem?_erase_self
    · exact Std.ExtTreeMap.getElem?_insert_self
  · have ne : ofNat k ≠ ofNat q := by
      intro eq
      exact same ((wrap256_of_lt small).symm.trans (congrArg UInt256.toNat eq.symm))
    have hc : compare (ofNat k) (ofNat q) ≠ .eq := mt Std.LawfulEqCmp.eq_of_compare ne
    rw [Machine.store_other st same, ← slot q small]
    split
    · rw [Std.ExtTreeMap.getElem?_erase, if_neg hc]
    · rw [Std.ExtTreeMap.getElem?_insert, if_neg hc]

end ExactSlots

theorem Others.insert {owner : AccountAddress} {σ τ : AccountMap}
    (h : Others owner σ τ) (acc : Account) : Others owner σ (τ.insert owner acc) := by
  intro a ne
  have hc : compare owner a ≠ .eq := mt Std.LawfulEqCmp.eq_of_compare (Ne.symm ne)
  rw [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, if_neg hc]
  exact h a ne

namespace ExactAccount
variable {owner : AccountAddress} {σ τ υ : AccountMap} {p : Bool}
  {st tr : Sonatina.Storage}

theorem entry (owner : AccountAddress) (σ : AccountMap) :
    ExactAccount owner σ (σ.get? owner).isSome (persistentAt σ owner) (transientAt σ owner) σ := by
  refine ⟨fun _ _ => rfl, ?_⟩
  unfold persistentAt transientAt
  cases he : σ.get? owner with
  | none => exact ⟨rfl, rfl, rfl, rfl⟩
  | some a =>
    exact ⟨a, a, rfl, rfl, rfl,
      fun _ _ => (EvmBridge.stored_raw _).symm, fun _ _ => (EvmBridge.stored_raw _).symm⟩

theorem unique (h : ExactAccount owner σ p st tr τ) (i : ExactAccount owner σ p st tr υ) :
    τ = υ := by
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  change τ.get? k = υ.get? k
  by_cases eq : k = owner
  · subst k
    obtain ⟨_, h⟩ := h
    obtain ⟨_, i⟩ := i
    by_cases pp : p = true
    · rw [if_pos pp] at h i
      obtain ⟨b, a, prior, found, fields, r, t⟩ := h
      obtain ⟨b', a', prior', found', fields', r', t'⟩ := i
      obtain rfl := Option.some.inj (prior.symm.trans prior')
      rw [found, found']
      have e := congrArg (fun x : Account => { x with storage := a.storage, tstorage := a.tstorage })
        (fields.trans fields'.symm)
      exact congrArg some (e.trans (by rw [r.unique r', t.unique t']))
    · rw [if_neg pp] at h i; exact h.2.1.trans i.2.1.symm
  · exact (h.1 k eq).trans (i.1 k eq).symm

theorem read (h : ExactAccount owner σ p st tr τ) (k : Nat) (small : k < wordMod) :
    (τ.get? owner).option ⟨0⟩ (fun a => a.storage.getD (ofNat k) ⟨0⟩) = ofNat (st k) := by
  have e := h.2
  split at e
  · obtain ⟨_, _, _, found, _, r, _⟩ := e; rw [found]; exact r.read k small
  · rw [e.2.1, e.2.2.1]; rfl

theorem readTransient (h : ExactAccount owner σ p st tr τ) (k : Nat) (small : k < wordMod) :
    (τ.get? owner).option ⟨0⟩ (fun a => a.tstorage.getD (ofNat k) ⟨0⟩) = ofNat (tr k) := by
  have e := h.2
  split at e
  · obtain ⟨_, _, _, found, _, _, r⟩ := e; rw [found]; exact r.read k small
  · rw [e.2.1, e.2.2.2]; rfl

theorem balance (h : ExactAccount owner σ p st tr τ) :
    (τ.get? owner).elim (⟨0⟩ : UInt256) (·.balance) =
    (σ.get? owner).elim (⟨0⟩ : UInt256) (·.balance) := by
  have e := h.2
  split at e
  · obtain ⟨_, _, old, found, fields, _⟩ := e
    rw [old, found]
    have eq := congrArg (fun x : Account => x.balance) fields; exact eq
  · rw [e.1, e.2.1]

theorem write (h : ExactAccount owner σ p st tr τ) (k v : Nat) :
    ExactAccount owner σ p (if p then Machine.store st k v else st) tr
      ((τ.get? owner).option τ (fun a => τ.insert owner (a.updateStorage (ofNat k) (ofNat v)))) := by
  have e := h.2
  split at e
  · rename_i yes
    obtain ⟨b, a, old, found, fields, r, t⟩ := e
    rw [found, if_pos yes]
    refine ⟨h.1.insert _, ?_⟩
    rw [if_pos yes]
    refine ⟨b, a.updateStorage (ofNat k) (ofNat v), old, Std.ExtTreeMap.getElem?_insert_self, ?_⟩
    have step := r.write k v
    unfold Account.updateStorage
    split <;> split at step <;> first | contradiction | exact ⟨fields, step, t⟩
  · rename_i no
    rw [e.2.1, if_neg no]
    exact h

theorem writeTransient (h : ExactAccount owner σ p st tr τ) (k v : Nat) :
    ExactAccount owner σ p st (if p then Machine.store tr k v else tr)
      ((τ.get? owner).option τ (fun a => τ.insert owner (a.updateTransientStorage (ofNat k) (ofNat v)))) := by
  have e := h.2
  split at e
  · rename_i yes
    obtain ⟨b, a, old, found, fields, r, t⟩ := e
    rw [found, if_pos yes]
    refine ⟨h.1.insert _, ?_⟩
    rw [if_pos yes]
    refine ⟨b, a.updateTransientStorage (ofNat k) (ofNat v), old, Std.ExtTreeMap.getElem?_insert_self, ?_⟩
    have step := t.write k v
    unfold Account.updateTransientStorage
    split <;> split at step <;> first | contradiction | exact ⟨fields, r, step⟩
  · rename_i no
    rw [e.2.1, if_neg no]
    exact h

end ExactAccount
end EvmBridge

namespace EvmBridge.ExactAccount
open Sonatina Ethereum

theorem presence {owner σ p st tr τ} (h : ExactAccount owner σ p st tr τ) :
    p = (σ.get? owner).isSome := by
  have hh := h.2
  cases p with
  | true =>
    rw [if_pos rfl] at hh
    obtain ⟨_,_,e,_⟩ := hh
    rw [e]; rfl
  | false =>
    rw [if_neg (by decide : ¬ false = true)] at hh
    rw [hh.1]; rfl

theorem agree {owner σ st tr τ υ p q}
    (a : ExactAccount owner σ p st tr τ) (b : ExactAccount owner σ q st tr υ) : τ = υ := by
  rw [a.presence] at a
  rw [b.presence] at b
  exact a.unique b

end EvmBridge.ExactAccount
