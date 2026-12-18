import SteleBridge.Selectors
import Reasoning.Memory
import EvmBridge.Accounts
import EvmBridge.Code
import EvmBridge.Memory

/-! # Full Solidity words and exact account updates

Storage words are serialized in little-endian order by Stele. The byte
round trip also covers an absent cell and an explicitly stored zero.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Cells

open Stele EvmBridge

def loc (k : Ethereum.UInt256) : StorageLoc :=
  { slot := k, offset := ⟨0,by decide⟩, size := ⟨32,by decide⟩,
    hbound := by decide, type := .int Reuse.uint256Int }

/-- Solidity hashes each mapping key before proceeding to the next
dimension. Each hash preimage consists of two big-endian words. -/
noncomputable def dig (slot : Ethereum.UInt256) (k : KeyValue) : Ethereum.UInt256 :=
  Ethereum.uInt256OfByteArray (Ethereum.KEC ((keyValueToWord k).toByteArray ++ slot.toByteArray))

private theorem hash_word (arr : ByteArray) :
    Sonatina.wrap256 (Ethereum.fromByteArrayBigEndian arr) =
      (Ethereum.uInt256OfByteArray arr).toNat := by
  rw [Ethereum.uInt256OfByteArray,fromByteArray_readBE,fromBytes_readBE]
  rfl

theorem dig_eq (I : Ethereum.ExecutionEnv) (slot : Ethereum.UInt256) (k : KeyValue) :
    Sonatina.wrap256 ((frameData I).hash (Sonatina.beBytes 32 (keyValueToWord k).toNat ++
        Sonatina.beBytes 32 slot.toNat)) = (dig slot k).toNat := by
  have concat (a b : List UInt8) : ByteArray.mk (a ++ b).toArray =
      ByteArray.mk a.toArray ++ ByteArray.mk b.toArray := by
    apply ByteArray.ext
    rw [ByteArray.data_append]
    simp
  rw [(frameData_rel I).2.2.2.1 _, concat, ← word_bytes, ← word_bytes, hash_word]
  rfl

set_option backward.match.sparseCases false in
def depth : StorageType → Nat
  | .mapping _ val => depth val + 1
  | _ => 0

/-- Solidity reserves one base slot per full-width declaration. A mapping
layout must agree *pointwise*, for arbitrary keys of the declared depth.
No distinctness of hashes is required. Scalar leaves are checked directly
at ingestion. -/
def Covers (sl : StorageLayout) (decls : List StorageDecl) : Prop :=
  ∀ d ∈ decls.zipIdx, ∀ ks : List KeyValue, ks ≠ [] → ks.length = depth d.1.ty →
    sl ⟨d.1.name,ks.map EvaledStorageRefStep.mindex⟩ =
      some (.leaf (loc (ks.foldl dig (.ofNat d.2))))

private theorem bytesLE (v : Ethereum.UInt256) : (EVM.Word.toBytesLEWithSizeProof v).1 = (Sonatina.beBytes 32 v.toNat).reverse := by
    have h := congrArg (fun a : ByteArray => a.data.toList.reverse) (EvmBridge.word_bytes v)
    simpa [EVM.Word.toBytesLEWithSizeProof, Ethereum.UInt256.toByteArray, BE,
      Ethereum.toBytesBigEndian, ByteArray.zeroes] using h

/-- A full-width Solidity storage leaf replaces the whole little-endian word. -/
theorem write (evm : EVM.State) (slot : Ethereum.UInt256) (x : Nat) :
    storageLocStore evm (loc slot) (.int x) =
      some (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot (Ethereum.UInt256.ofNat x)) := by
  let v := Ethereum.UInt256.ofNat x
  have val : EVM.wordOfInt x = v := by
    rw [EVM.wordOfInt, if_neg (by omega)]
    rfl
  have bytes := bytesLE v
  unfold storageLocStore storageLocWriteWord loc
  simp only [valueToWord, val, bind, Option.bind, pure]
  congr 2
  apply congrArg Ethereum.UInt256.mk
  apply Fin.ext
  change Ethereum.fromBytes' (List.take (0 : Fin 32).val _ ++ List.take (32 : Fin 33).val _
        ++ List.drop ((0 : Fin 32).val + (32 : Fin 33).val) _) = v.toNat
  rw [show (0 : Fin 32).val = 0 from rfl, show (32 : Fin 33).val = 32 from rfl,
    List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by
      rw [(EVM.Word.toBytesLEWithSizeProof _).2]),
    List.append_nil, List.take_of_length_le (by rw [(EVM.Word.toBytesLEWithSizeProof v).2]),
    bytes, EvmBridge.fromBytes_readBE, Sonatina.length_beBytes, Sonatina.readBE_beBytes,
    Nat.mod_eq_of_lt (show v.toNat < 256 ^ 32 from v.val.isLt)]

variable {σ : Ethereum.AccountMap} {st : Sonatina.Storage}

private theorem recover (v : Ethereum.UInt256) : Ethereum.UInt256.ofNat v.toNat = v :=
  congrArg Ethereum.UInt256.mk (Fin.ext (Sonatina.wrap256_of_lt v.val.isLt))

variable {p : Bool} {tr : Sonatina.Storage}

theorem writeTransient (evm : EVM.State) (slot : Ethereum.UInt256) (x : Nat) :
    transientLocStore evm (loc slot) (.int x) =
      some (Stele.EVM.transientStore evm evm.executionEnv.codeOwner slot (Ethereum.UInt256.ofNat x)) := by
  let v := Ethereum.UInt256.ofNat x
  have val : EVM.wordOfInt x = v := by
    rw [EVM.wordOfInt, if_neg (by omega)]
    rfl
  have bytes := bytesLE v
  unfold transientLocStore storageLocWriteWord loc
  simp only [valueToWord, val, bind, Option.bind, pure]
  congr 2
  apply congrArg Ethereum.UInt256.mk
  apply Fin.ext
  change Ethereum.fromBytes' (List.take (0 : Fin 32).val _ ++ List.take (32 : Fin 33).val _
        ++ List.drop ((0 : Fin 32).val + (32 : Fin 33).val) _) = v.toNat
  rw [show (0 : Fin 32).val = 0 from rfl, show (32 : Fin 33).val = 32 from rfl,
    List.take_zero, List.nil_append, List.drop_eq_nil_of_le (by
      rw [(EVM.Word.toBytesLEWithSizeProof _).2]),
    List.append_nil, List.take_of_length_le (by rw [(EVM.Word.toBytesLEWithSizeProof v).2]),
    bytes, EvmBridge.fromBytes_readBE, Sonatina.length_beBytes, Sonatina.readBE_beBytes,
    Nat.mod_eq_of_lt (show v.toNat < 256 ^ 32 from v.val.isLt)]

private theorem fullWord (evm : EVM.State) (slot : Ethereum.UInt256) :
    storageLocLoad evm (loc slot) =
      .int (Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot).toNat := by
  let w := Stele.EVM.storageLoad evm evm.executionEnv.codeOwner slot
  have roundtrip : Ethereum.fromBytes' ((EVM.Word.toBytesLEWithSizeProof w).val.extract 0 32)
      = w.toNat := by
    simp only [List.extract, List.drop_zero, List.take_of_length_le
      ((EVM.Word.toBytesLEWithSizeProof w).property.le)]
    rw [bytesLE, EvmBridge.fromBytes_readBE, Sonatina.length_beBytes, Sonatina.readBE_beBytes,
      Nat.mod_eq_of_lt (show w.toNat < 256 ^ 32 from w.val.isLt)]
  unfold storageLocLoad loc
  simp only [wordToElem, Reuse.uint256Int, normalizeInt_uint256_word]
  exact congrArg (fun n : Nat => Value.int (Int.ofNat n)) roundtrip

theorem fullTransient (evm : EVM.State) (slot : Ethereum.UInt256) :
    transientLocLoad evm (loc slot) =
      .int (Stele.EVM.transientLoad evm evm.executionEnv.codeOwner slot).toNat := by
  let w := Stele.EVM.transientLoad evm evm.executionEnv.codeOwner slot
  have roundtrip : Ethereum.fromBytes' ((EVM.Word.toBytesLEWithSizeProof w).val.extract 0 32)
      = w.toNat := by
    simp only [List.extract, List.drop_zero, List.take_of_length_le
      ((EVM.Word.toBytesLEWithSizeProof w).property.le)]
    rw [bytesLE, EvmBridge.fromBytes_readBE, Sonatina.length_beBytes, Sonatina.readBE_beBytes,
      Nat.mod_eq_of_lt (show w.toNat < 256 ^ 32 from w.val.isLt)]
  unfold transientLocLoad loc
  simp only [wordToElem, Reuse.uint256Int, normalizeInt_uint256_word]
  exact congrArg (fun n : Nat => Value.int (Int.ofNat n)) roundtrip

theorem read (evm : EVM.State) (slot : Ethereum.UInt256)
    (h : ExactAccount evm.executionEnv.codeOwner σ p st tr evm.accountMap) :
    storageLocLoad evm (loc slot) = .int (Sonatina.wrap256 (st slot.toNat)) := by
  have value := h.read slot.toNat slot.val.isLt
  rw [recover] at value
  rw [fullWord, Stele.EVM.storageLoad]
  exact congrArg (fun w : Ethereum.UInt256 => Value.int w.toNat) value

theorem readTransient (evm : EVM.State) (slot : Ethereum.UInt256)
    (h : ExactAccount evm.executionEnv.codeOwner σ p st tr evm.accountMap) :
    transientLocLoad evm (loc slot) = .int (Sonatina.wrap256 (tr slot.toNat)) := by
  have value := h.readTransient slot.toNat slot.val.isLt
  rw [recover] at value
  rw [fullTransient, Stele.EVM.transientLoad]
  exact congrArg (fun w : Ethereum.UInt256 => Value.int w.toNat) value

theorem write_exact (evm : EVM.State) (slot : Ethereum.UInt256) (x : Nat)
    (h : ExactAccount evm.executionEnv.codeOwner σ p st tr evm.accountMap) :
    ExactAccount evm.executionEnv.codeOwner σ p
      (if p then Sonatina.Machine.store st slot.toNat x else st) tr
      (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot (Ethereum.UInt256.ofNat x)).accountMap := by
  have step := h.write slot.toNat x
  rw [recover] at step
  rw [Stele.EVM.storageStore]
  change ExactAccount _ _ _ _ _ (((evm.accountMap.get? _).option evm _).accountMap)
  cases lookup : evm.accountMap.get? evm.executionEnv.codeOwner <;> rw [lookup] at step <;> exact step

theorem writeTransient_exact (evm : EVM.State) (slot : Ethereum.UInt256) (x : Nat)
    (h : ExactAccount evm.executionEnv.codeOwner σ p st tr evm.accountMap) :
    ExactAccount evm.executionEnv.codeOwner σ p
      st (if p then Sonatina.Machine.store tr slot.toNat x else tr)
      (Stele.EVM.transientStore evm evm.executionEnv.codeOwner slot (Ethereum.UInt256.ofNat x)).accountMap := by
  have step := h.writeTransient slot.toNat x
  rw [recover] at step
  rw [Stele.EVM.transientStore]
  change ExactAccount _ _ _ _ _ (((evm.accountMap.get? _).option evm _).accountMap)
  cases lookup : evm.accountMap.get? evm.executionEnv.codeOwner <;> rw [lookup] at step <;> exact step

end SteleBridge.Cells
