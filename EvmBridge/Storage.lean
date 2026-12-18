import EvmBridge.FullState
import Ethereum.Theory.OpcodeLemmas

/-! Cancun storage reads and writes with warm/cold access charging.
A zero write erases the entry in the oracle's finite map. -/

namespace EvmBridge

open Sonatina Ethereum Ethereum.EVM
open Ethereum.UInt256 (ofNat)

private theorem loadCost (xs : List UInt256) (A : Substate) (I : ExecutionEnv) :
    0 < Csload xs A I ∧ Csload xs A I ≤ 2100 := by
  unfold Csload
  split <;> decide

private theorem storeCost (s : State) : 0 < Csstore s ∧ Csstore s ≤ 22100 := by
  unfold Csstore
  dsimp only
  split_ifs
  all_goals decide

private theorem readUpdate (acc : Account) (k v q : UInt256) :
    (acc.updateStorage k v).storage.getD q ⟨0⟩ =
      if k = q then v else acc.storage.getD q ⟨0⟩ := by
  unfold Account.updateStorage
  by_cases h : k = q
  · subst q
    rw [if_pos rfl]
    split
    · rename_i hu
      change (acc.storage.erase k).getD k ⟨0⟩ = v
      rw [Std.ExtTreeMap.getD_erase_self, beq_iff_eq.mp hu]
      rfl
    · exact Std.ExtTreeMap.getD_insert_self
  · rw [if_neg h]
    have hcmp : compare k q ≠ .eq := mt Std.LawfulEqCmp.eq_of_compare h
    split
    · change (acc.storage.erase k).getD q ⟨0⟩ = _
      rw [Std.ExtTreeMap.getD_erase, if_neg hcmp]
    · change (acc.storage.insert k v).getD q ⟨0⟩ = _
      rw [Std.ExtTreeMap.getD_insert, if_neg hcmp]

theorem storeUpdate {acc : Account} {st : Sonatina.Storage}
    (matchesSlot : ∀ q, q < wordMod → acc.storage.getD (ofNat q) ⟨0⟩ = ofNat (st q))
    (k v q : Nat) (hq : q < wordMod) :
    (acc.updateStorage (ofNat k) (ofNat v)).storage.getD (ofNat q) ⟨0⟩ =
      ofNat (Machine.store st k v q) := by
  rw [readUpdate]
  by_cases same : q = wrap256 k
  · subst q
    rw [ofNat_wrap256, if_pos rfl, Machine.store_same, ofNat_wrap256]
  · have ne : ofNat k ≠ ofNat q := by
      intro eq
      exact same ((wrap256_of_lt hq).symm.trans (congrArg UInt256.toNat eq.symm))
    rw [if_neg ne, Machine.store_other st same, matchesSlot q hq]

private theorem afterStore {acc : Account} {st : Sonatina.Storage} (owner : AccountAddress)
    (σ : AccountMap) (k v : Nat)
    (slots : ∀ q, q < wordMod → acc.storage.getD (ofNat q) ⟨0⟩ = ofNat (st q)) :
    StorageRel owner (Machine.store st k v)
      (σ.insert owner (acc.updateStorage (ofNat k) (ofNat v))) :=
  ⟨_, Std.ExtTreeMap.getElem?_insert_self, storeUpdate slots k v⟩

theorem AccountRel.write {view : Observation} {cd : CallData} {P : Access → Prop}
    {σ τ : AccountMap} {owner : AccountAddress} {st tr : Sonatina.Storage}
    (h : AccountRel view cd P σ owner st tr τ) (k v : Nat) :
    AccountRel view cd P σ owner (if cd.present then Machine.store st k v else st) tr
      ((τ.get? owner).option τ (fun a => τ.insert owner (a.updateStorage (ofNat k) (ofNat v)))) := by
  cases view with
  | account => exact ⟨h.1.write k v, h.2⟩
  | words =>
    obtain ⟨p, n, ⟨acc, found, slots⟩, other⟩ := h
    rw [found, if_pos p]
    exact ⟨p, n, afterStore _ _ k v slots, other.insert _⟩
  | slots =>
    obtain ⟨p, n, exactMap⟩ := h
    obtain ⟨acc, found, _⟩ := exactMap.toStorageRel
    rw [found, if_pos p]
    exact ⟨p, n, exactMap.write found k v⟩

variable {view : Observation} {P : Access → Prop} {σ : AccountMap} {cd : CallData} {code : List Opcode} {m : Machine} {s : State} {t : Sonatina.Step}

/-- A warm read charges less than the backend bound, and a cold read attains it. -/
theorem sload_sim (a : AtStep (suffix := cd.codeTail) cd code m s .sload t)
    (sr : AccountRel view (current cd m.world) P σ s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap)
    {init : Option LogSeries} (lr : Journal s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim view (current cd m.world) P σ init code s 2100 t := by
  have exec := a.exec
  rw [Machine.exec] at exec
  cases hm : m.stack with
  | nil => rw [hm] at exec; cases exec
  | cons k tail =>
    rw [hm] at exec
    cases exec
    have load : (s.accountMap.get? s.executionEnv.codeOwner).option ⟨0⟩
        (fun acc => acc.storage.getD (ofNat k) ⟨0⟩) =
        ofNat (wrap256 (m.world.storage (wrap256 k))) := by
      have val := sr.read (wrap256 k) (ofNat k).val.isLt
      rw [ofNat_wrap256] at val
      exact val.trans (ofNat_wrap256 _).symm
    have bound := a.rel.ranged.stack_len
    rw [hm, List.length_cons] at bound
    have hop := step_sload s a.decoded
    simp only [a.rel.stack, hm, List.map_cons, List.length_cons, List.length_map,
      Nat.succ_sub_succ_eq_sub, Nat.sub_zero, if_neg (Nat.not_lt.mpr bound), load] at hop
    have cost := loadCost (ofNat k :: tail.map ofNat) s.substate s.executionEnv
    split at hop
    · rename_i h; exact .inl ⟨Nat.lt_of_lt_of_le h cost.2, hop⟩
    · rename_i paid
      exact .inr ⟨_, _, _, hop, cost.2, Nat.sub_add_cancel (Nat.le_of_not_lt paid),
        rfl, rfl, cost.1, by have := cost.1; omega,
        ⟨a.ranged, a.rel.code_eq, a.advance rfl, rfl, a.rel.memory, a.rel.active⟩,
        sr, lr⟩

/-- The expiry of the call stipend is another out-of-gas case even if the
dynamic storage cost alone could be paid. The static charge covers both. -/
theorem sstore_sim (a : AtStep (suffix := cd.codeTail) cd code m s .sstore t)
    (sr : AccountRel view (current cd m.world) P σ s.executionEnv.codeOwner m.world.storage m.world.transient s.accountMap)
    (perm : s.executionEnv.perm = true)
    {init : Option LogSeries} (lr : Journal s.executionEnv.codeOwner init m.world.logs s.substate) :
    WorldSim view (current cd m.world) P σ init code s 22100 t := by
  have exec := a.exec
  rw [Machine.exec] at exec
  cases hm : m.stack with
  | nil => rw [hm] at exec; cases exec
  | cons k rest =>
    cases rest with
    | nil => rw [hm] at exec; cases exec
    | cons v tail =>
      rw [hm] at exec
      cases exec
      have bound : ¬ s.machineState.stack.length - 2 + 0 > 1024 := by
        rw [a.rel.stack, hm, List.length_map, List.length_cons, List.length_cons,
          Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.add_zero]
        exact Nat.not_lt.mpr a.ranged.stack_len
      have hop := step_sstore s a.decoded
      rw [a.rel.stack, hm] at bound hop
      rw [List.map_cons, List.map_cons] at bound hop
      dsimp only at hop
      have cost := storeCost s
      by_cases paid : s.machineState.gasAvailable.toNat < Csstore s
      · rw [if_pos paid] at hop
        exact .inl ⟨Nat.lt_of_lt_of_le paid cost.2, hop⟩
      · rw [if_neg paid, if_neg bound, if_neg (not_not_intro perm)] at hop
        by_cases h : s.machineState.gasAvailable.toNat ≤ GasConstants.Gcallstipend
        · rw [if_pos h] at hop
          exact .inl ⟨Nat.lt_of_le_of_lt h (by decide : GasConstants.Gcallstipend < 22100), hop⟩
        · rw [if_neg h] at hop
          refine .inr ⟨_, _, _, hop, cost.2, Nat.sub_add_cancel (Nat.le_of_not_lt paid),
            rfl, rfl, cost.1, by have := cost.1; omega,
            ⟨a.ranged, a.rel.code_eq, a.advance rfl, rfl, a.rel.memory, a.rel.active⟩,
            sr.write k v, ?_⟩
          cases owner : s.accountMap.get? s.executionEnv.codeOwner <;> exact lr

end EvmBridge
