import EvmBridge.Queries
import EvmBridge.Bridge
import Mathlib.Data.Nat.Pairing

/-! # Oracle-resolved message requests

A snapshot token keeps the account map at the last interaction. Local writes
since that point are recovered from the two lossless slot encodings. Only
the oracle interprets a token. Neither the machine nor the program inspects
it. The script supplies the gas and journal inputs to recursive evaluation.
-/
namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

private def pack {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | x :: xs => Nat.pair (f x) (pack f xs) + 1

private theorem pack_inj {A : Type} {f : A → Nat} (hf : Function.Injective f) :
    Function.Injective (pack f) := by
  intro xs
  induction xs with
  | nil => intro ys h; cases ys <;> first | rfl | cases h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => cases h
    | cons y ys =>
      obtain ⟨e,p⟩ := Nat.pair_eq_pair.mp (Nat.succ.inj h)
      exact congrArg₂ List.cons (hf e) (ih p)

private noncomputable def slotToken (slots : Ethereum.Storage) :=
  pack (fun p : UInt256 × UInt256 => Nat.pair p.1.toNat p.2.toNat) slots.toList

private theorem word_inj : Function.Injective UInt256.toNat := by
  rintro ⟨x⟩ ⟨y⟩ h
  exact congrArg UInt256.mk (Fin.ext h)

private theorem slotToken_inj : Function.Injective slotToken := by
  intro x y h
  apply Std.ExtTreeMap.toList_inj.mp
  refine pack_inj (f := fun p : UInt256 × UInt256 => Nat.pair p.1.toNat p.2.toNat) ?_ h
  intro a b eq
  obtain ⟨k,v⟩ := Nat.pair_eq_pair.mp eq
  exact Prod.ext (word_inj k) (word_inj v)

private noncomputable def accountToken (a : Account) : Nat :=
  Nat.pair a.nonce.toNat (Nat.pair a.balance.toNat (Nat.pair (slotToken a.storage)
    (Nat.pair (slotToken a.tstorage) (pack UInt8.toNat a.code.data.toList))))

private theorem accountToken_inj : Function.Injective accountToken := by
  rintro ⟨⟨n,b,s,⟨c⟩⟩,t⟩ ⟨⟨n',b',s',⟨c'⟩⟩,t'⟩ h
  simp only [accountToken, Nat.pair_eq_pair] at h
  obtain ⟨hn,hb,hs,ht,hc⟩ := h
  obtain rfl := word_inj hn
  obtain rfl := word_inj hb
  obtain rfl := slotToken_inj hs
  obtain rfl := slotToken_inj ht
  have e : c.toList = c'.toList := pack_inj (fun _ _ => UInt8.toNat_inj.mp) hc
  cases Array.toList_inj.mp e
  rfl

noncomputable def encodeToken (σ : AccountMap) (addr : Nat) : Nat :=
  (σ.get? (AccountAddress.ofNat addr)).elim 0 fun a => accountToken a + 1

private theorem token_inj : Function.Injective encodeToken := by
  intro σ τ e
  apply Std.ExtTreeMap.ext_getElem?
  intro k
  have he := congrFun e k.val
  have ke : AccountAddress.ofNat k.val = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  rw [encodeToken,encodeToken,ke] at he
  rw [← Std.ExtTreeMap.get?_eq_getElem?,← Std.ExtTreeMap.get?_eq_getElem?]
  cases a : σ.get? k <;> cases b : τ.get? k <;> rw [a,b] at he
  · cases he
  · cases he
  · exact congrArg some (accountToken_inj (Nat.succ.inj he))

noncomputable def decodeToken : (Nat → Nat) → AccountMap :=
  Function.invFun encodeToken

theorem decode_encodeToken (σ : AccountMap) : decodeToken (encodeToken σ) = σ :=
  Function.leftInverse_invFun token_inj σ

noncomputable def AccountViewMap (owner : AccountAddress) (v : AccountView) : AccountMap :=
  open Classical in
  if p : ∃ σ, ExactAccount owner (decodeToken v.token) v.present v.storage v.transient σ then
    p.choose
  else decodeToken v.token

theorem recoverMap {owner : AccountAddress} {v : AccountView} {σ : AccountMap}
    (h : ExactAccount owner (decodeToken v.token) v.present v.storage v.transient σ) :
    AccountViewMap owner v = σ := by
  unfold AccountViewMap
  split
  · rename_i found
    exact found.choose_spec.unique h
  · rename_i no; exact (no ⟨σ,h⟩).elim

structure ScriptData (Journal : Type) where
  gas : Nat → UInt256
  forwarded : Nat → UInt256
  substate : Nat → Journal

noncomputable abbrev Script := ScriptData Substate

noncomputable def reply (owner : AccountAddress) (σ : AccountMap) (ok : Bool) (data : ByteArray) :
    CallReply :=
  { storage := persistentAt σ owner
    transient := transientAt σ owner
    balance := (σ.get? owner).elim 0 (·.balance.toNat)
    present := (σ.get? owner).isSome
    token := encodeToken σ
    success := ok
    data := data.data.toList }

noncomputable def Script.send (t : Script) (σ₀ : AccountMap) (I : ExecutionEnv) (i : Nat)
    (op : HostOp) (m : Message) (σ : AccountMap) : CallReply :=
  let target := AccountAddress.ofUInt256 (.ofNat m.target)
  let value := UInt256.ofNat m.value
  if value ≤ (σ.get? I.codeOwner).elim ⟨0⟩ (·.balance) ∧ I.depth ≠ 1024 then
    let delegate := op == .delegatecall
    let result := Θ σ σ₀ (t.substate i)
      (if delegate then I.source else I.codeOwner) I.sender
      (if delegate then I.codeOwner else target) (toExecute σ target)
      (t.forwarded i) (.ofNat I.gasPrice) value (if delegate then I.weiValue else value)
      ⟨m.input.toArray⟩ (I.depth + 1) I.header I.blobVersionedHashes I.blocks
      (op != .staticcall && I.perm)
    reply I.codeOwner result.1 result.2.2.2.1 result.2.2.2.2
  else reply I.codeOwner σ false ByteArray.empty

noncomputable def Script.host (t : Script) (σ₀ : AccountMap) (I : ExecutionEnv) : CallHost where
  invoke i op m v := t.send σ₀ I i op m (AccountViewMap I.codeOwner v)
  query i op x v :=
    if op == .gas then (t.gas i).toNat
    else (queryAnswer (fresh (AccountViewMap I.codeOwner v) σ₀ (t.gas i) (t.substate i) I) op x).toNat

end EvmBridge
