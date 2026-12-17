import SteleBridge.Selectors
import EvmBridge.Slots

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

theorem write_exact (evm : EVM.State) (slot : Ethereum.UInt256) (x : Nat)
    (h : ExactStorage evm.executionEnv.codeOwner σ st evm.accountMap) :
    ExactStorage evm.executionEnv.codeOwner σ (Sonatina.Machine.store st slot.toNat x)
      (Stele.EVM.storageStore evm evm.executionEnv.codeOwner slot (Ethereum.UInt256.ofNat x)).accountMap := by
  obtain ⟨a, present, _⟩ := h.toStorageRel
  have lookup : evm.lookupAccount evm.executionEnv.codeOwner = some a := present
  rw [Stele.EVM.storageStore, lookup]
  have step := h.write present slot.toNat x
  rw [recover] at step
  exact step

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

theorem read (evm : EVM.State) (slot : Ethereum.UInt256)
    (h : ExactStorage evm.executionEnv.codeOwner σ st evm.accountMap) :
    storageLocLoad evm (loc slot) = .int (Sonatina.wrap256 (st slot.toNat)) := by
  obtain ⟨a, present, cells⟩ := h.toStorageRel
  have lookup : evm.lookupAccount evm.executionEnv.codeOwner = some a := present
  rw [fullWord, Stele.EVM.storageLoad, lookup]
  have value := cells slot.toNat slot.val.isLt
  rw [recover] at value
  exact congrArg (fun w : Ethereum.UInt256 => Value.int w.toNat) value

end SteleBridge.Cells
