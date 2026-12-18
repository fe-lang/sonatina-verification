import SteleBridge.Selectors
import Reasoning.Reach
import EvmBridge.Memory
import EvmBridge.FullState

/-! # Relating EquiVM's ABI and dispatch observations to byte-level reads -/

set_option autoImplicit false

namespace SteleBridge
open EvmBridge Sonatina

private theorem readTake (n : Nat) (bs : Bytes) :
    readBE n (bs.take n) = readBE n bs := by
  induction n generalizing bs with
  | zero => simp [readBE]
  | succ n ih => cases bs <;> simp [readBE, ih]

private theorem readInjective (n : Nat) (xs ys : Bytes)
    (x : xs.length = n) (y : ys.length = n) (eq : readBE n xs = readBE n ys) :
    xs = ys := by
  induction n generalizing xs ys with
  | zero => simp_all
  | succ n ih =>
    cases xs with
    | nil => cases x
    | cons a xs =>
      cases ys with
      | nil => cases y
      | cons b ys =>
        rw [readBE, readBE, Nat.mul_comm a.toNat, Nat.mul_comm b.toNat] at eq
        have hi := congrArg (· / 256 ^ n) eq
        have lo := congrArg (· % 256 ^ n) eq
        have pos : 256 ^ n > 0 := Nat.pow_pos (by decide)
        simp only [Nat.mul_add_div pos, Nat.div_eq_of_lt (readBE_lt n xs),
          Nat.div_eq_of_lt (readBE_lt n ys), Nat.add_zero, UInt8.toNat_inj] at hi
        simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt (readBE_lt n xs),
          Nat.mod_eq_of_lt (readBE_lt n ys)] at lo
        rw [hi, ih xs ys (Nat.succ.inj x) (Nat.succ.inj y) lo]

theorem selectorEq (I : Ethereum.ExecutionEnv) (sel : ByteArray) (n : Nat)
    (len : sel.data.toList.length = 4) (id : readBE 4 sel.data.toList = n) :
    (sel == I.calldata.extract 0 4) = true ↔
      4 ≤ (frameData I).size ∧ readBE 4 (frameData I).bytes = n := by
  change (sel.data == (I.calldata.extract 0 4).data) = true ↔ _
  rw [beq_iff_eq, ← Array.toList_inj, ByteArray.data_extract, Array.toList_extract]
  change sel.data.toList = (I.calldata.data.toList.drop 0).take 4 ↔
    4 ≤ I.calldata.data.toList.length ∧ readBE 4 I.calldata.data.toList = n
  rw [List.drop_zero]
  constructor
  · intro same
    rw [same, List.length_take] at len
    rw [same, readTake] at id
    exact ⟨by omega, id⟩
  · rintro ⟨enough, val⟩
    exact readInjective 4 _ _ len (by rw [List.length_take, Nat.min_eq_left enough])
      (by rw [readTake, id, val])

theorem dispatchTruth (I : Ethereum.ExecutionEnv) :
    Stele.dispatchMsg truthContract I.calldata =
      if 4 ≤ (frameData I).size ∧ readBE 4 (frameData I).bytes = 0x9e9f51d2
      then some truthTransition else none := by
  have sel := selectorEq I ⟨#[0x9e,0x9f,0x51,0xd2]⟩ 0x9e9f51d2 rfl rfl
  simp only [Stele.dispatchMsg, Stele.selectorDispatchMsg, truthContract,
    List.map_cons, List.map_nil, Prod.map_apply, id_eq, Function.comp_apply, truthSelector,
    List.find?_cons, List.find?_nil, Stele.receiveDispatchMsg, ite_self]
  cases hx : ((⟨#[0x9e,0x9f,0x51,0xd2]⟩ : ByteArray) == I.calldata.extract 0 4) <;> simp [← sel, hx]

theorem dispatchPow (I : Ethereum.ExecutionEnv) :
    Stele.dispatchMsg Pow.powContract I.calldata =
      if 4 ≤ (frameData I).size ∧ readBE 4 (frameData I).bytes = 0x442b7ffb
      then some Pow.powTransition else none := by
  have sel := selectorEq I ⟨#[0x44,0x2b,0x7f,0xfb]⟩ 0x442b7ffb rfl rfl
  simp only [Stele.dispatchMsg, Stele.selectorDispatchMsg, Pow.powContract,
    List.map_cons, List.map_nil, Prod.map_apply, id_eq, Function.comp_apply, powSelector,
    List.find?_cons, List.find?_nil, Stele.receiveDispatchMsg, ite_self]
  cases hx : ((⟨#[0x44,0x2b,0x7f,0xfb]⟩ : ByteArray) == I.calldata.extract 0 4) <;> simp [← sel, hx]

theorem dispatchReuse (I : Ethereum.ExecutionEnv) :
    Stele.dispatchMsg Reuse.cContract I.calldata =
      if 4 ≤ (frameData I).size ∧ readBE 4 (frameData I).bytes = 0xb3de648b
      then some Reuse.fTransition else
      if 4 ≤ (frameData I).size ∧ readBE 4 (frameData I).bytes = 0xe420264a
      then some Reuse.gTransition else none := by
  have f := selectorEq I ⟨#[0xb3,0xde,0x64,0x8b]⟩ 0xb3de648b rfl rfl
  have g := selectorEq I ⟨#[0xe4,0x20,0x26,0x4a]⟩ 0xe420264a rfl rfl
  simp only [Stele.dispatchMsg, Stele.selectorDispatchMsg, Reuse.cContract,
    List.map_cons, List.map_nil, Prod.map_apply, id_eq, Function.comp_apply, fSelector, gSelector,
    List.find?_cons, List.find?_nil, Stele.receiveDispatchMsg, ite_self]
  cases hx : ((⟨#[0xb3,0xde,0x64,0x8b]⟩ : ByteArray) == I.calldata.extract 0 4) <;>
    cases hy : ((⟨#[0xe4,0x20,0x26,0x4a]⟩ : ByteArray) == I.calldata.extract 0 4) <;> simp [← f, ← g, hx, hy]

theorem bytesWord (bs : Bytes) (h : 32 ≤ bs.length) :
    (ABI.bytesToWord (bs.take 32)).toNat = readBE 32 bs := by
  unfold ABI.bytesToWord
  rw [fromByteArray_readBE]
  simp only [List.length_take, Nat.min_eq_left h, readTake]
  exact wrap256_of_lt (readBE_lt 32 bs)

theorem decodeEmpty (I : Ethereum.ExecutionEnv) :
    ABI.decodeCalldata [] [] I.calldata = if 4 ≤ (frameData I).size then some ∅ else none := by
  change (if I.calldata.toList.length < 4 then none else some (∅ : Stele.Store)) = _
  rw [toList_data]
  change _ = if 4 ≤ I.calldata.data.toList.length then _ else _
  by_cases h : 4 ≤ I.calldata.data.toList.length
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h]

private theorem decodeValue (bs : Bytes) (h : 32 ≤ bs.length) :
    ABI.decodeABIValues? [Pow.uint256] bs 0 0 32 32 = some ([.int (readBE 32 bs)],32) := by
  have ok : ABI.decodeABIWord? Pow.uint256 (ABI.bytesToWord (bs.take 32)) =
      some (.int (readBE 32 bs)) := by
    change (if 256 = 0 then none else
        if (ABI.bytesToWord (bs.take 32)).toNat < EVM.twoPow 256 then
          some (Stele.Value.int (ABI.bytesToWord (bs.take 32)).toNat) else none) = _
    rw [bytesWord bs h, if_neg (by decide), if_pos (show readBE 32 bs < EVM.twoPow 256 from readBE_lt 32 bs)]
  have rd : ABI.readWord? bs 0 = some (ABI.bytesToWord (bs.take 32)) := by
    simp [ABI.readWord?, ABI.readBytes?, h]
  rw [ABI.decodeABIValues?]
  simp only [show ABI.isDynamicABIType Pow.uint256 = false by rfl,
    show ABI.staticABIEncodedSize? Pow.uint256 = some 32 by rfl, Bool.false_eq_true,
    ↓reduceIte, bind, Option.bind, ABI.decodeABIValues?.eq_1]
  unfold Pow.uint256 at *
  rw [ABI.decodeABIValue?.eq_def]
  simp only [Nat.zero_add, rd, bind, Option.bind, ok]
  rfl

private theorem wordHeadSize : ABI.abiTupleHeadSize? [Pow.uint256] = some 32 := by
  rw [ABI.abiTupleHeadSize?, ABI.abiTupleHeadSize?]
  rfl

theorem decodeWord (I : Ethereum.ExecutionEnv) (name : String) :
    ABI.decodeCalldata [name] [Pow.uint256] I.calldata =
      if 36 ≤ (frameData I).size ∧ (frameData I).size < 2^255 + 4 then
        some ((∅ : Stele.Store).insert name (.int ((frameData I).word 4))) else none := by
  delta ABI.decodeCalldata
  rw [toList_data]
  change _ = if 36 ≤ I.calldata.data.toList.length ∧ I.calldata.data.toList.length < 2^255 + 4 then
    some ((∅ : Stele.Store).insert name (.int (readBE 32 (I.calldata.data.toList.drop 4)))) else none
  by_cases tiny : I.calldata.data.toList.length < 4
  · rw [if_pos tiny, if_neg (by omega)]
  rw [if_neg tiny]
  rw [if_neg (fun h => Bool.false_ne_true h.1)]
  by_cases huge : 2^255 ≤ (I.calldata.data.toList.drop 4).length
  · rw [if_pos ⟨rfl,huge⟩, if_neg (by simp only [List.length_drop] at *; omega)]
  rw [if_neg (fun h => huge h.2), if_neg (fun h => Bool.false_ne_true h.1)]
  delta ABI.decodeCalldata.decodeArgs
  rw [wordHeadSize]
  dsimp only [bind, Option.bind]
  by_cases short : (I.calldata.data.toList.drop 4).length < 32
  · rw [if_pos short, if_neg (by simp only [List.length_drop] at *; omega)]
  rw [if_neg short, decodeValue _ (by omega), if_pos (by simp only [List.length_drop] at *; omega)]
  rfl

private theorem bytesBE (n : Nat) (h : n < wordMod) :
    EVM.Word.toBytesBE (EVM.word n) = beBytes 32 n := by
  have eq := congrArg (fun b => b.data.toList) (word_bytes (EVM.word n))
  rw [show (EVM.word n).toNat = n from wrap256_of_lt h] at eq
  simpa [EVM.Word.toBytesBE, Ethereum.UInt256.toByteArray, BE, ByteArray.zeroes] using eq

theorem encodeWord (n : Nat) (h : n < wordMod) :
    ABI.encodeReturnValues? [Pow.uint256] [.int n] = some ⟨(beBytes 32 n).toArray⟩ := by
  have one : ABI.encodeABIValue? Pow.uint256 (.int n) = some (beBytes 32 n) := by
    have lt : n < EVM.twoPow 256 := h
    rw [ABI.encodeABIValue?.eq_def]
    delta ABI.encodeABIWord?
    simp [Pow.uint256, lt, bytesBE n h]
  simp [ABI.encodeReturnValues?, ABI.encodeABIValues?, ABI.encodeABIValuesFrom?.eq_def, one,
    wordHeadSize,
    show ABI.isDynamicABIType Pow.uint256 = false by rfl]

theorem encodeTruth :
    ABI.encodeReturnValues? [.elem .bool] [.bool true] = some ⟨(beBytes 32 1).toArray⟩ := by
  simp [ABI.encodeReturnValues?, ABI.encodeABIValues?, ABI.encodeABIValuesFrom?.eq_def, ABI.encodeABIValue?.eq_def,
    show ABI.abiTupleHeadSize? [.elem .bool] = some 32 by rw [ABI.abiTupleHeadSize?, ABI.abiTupleHeadSize?]; rfl,
    show ABI.isDynamicABIType (.elem .bool) = false by rfl]
  change some (ByteArray.mk (EVM.Word.toBytesBE (EVM.word 1)).toArray) = _
  rw [bytesBE 1 (by decide)]


/-- The default external ABI expects a uint256 word and accepts trailing
bytes up to the signed-length guard. -/
theorem decodeResult (name : String) (bs : ByteArray) :
    Stele.defaultDecodeReturn? name bs =
      if 32 ≤ bs.size ∧ bs.size < 2^255 then some [.int (readBE 32 bs.data.toList)] else none := by
  change ABI.decodeReturnValues? [Pow.uint256] bs = _
  rw [ABI.decodeReturnValues?,toList_data]
  dsimp only
  have len : bs.data.toList.length = bs.size := by rw [Array.length_toList,ByteArray.size_data]
  by_cases huge : 2^255 ≤ bs.data.toList.length
  · rw [if_pos ⟨rfl,huge⟩,if_neg (by omega)]
  rw [if_neg (fun h => huge h.2),wordHeadSize]
  dsimp only [bind,Option.bind]
  by_cases fit : 32 ≤ bs.data.toList.length
  · rw [decodeValue _ fit,if_pos (by omega)]
  rw [if_neg (by omega),ABI.decodeABIValues?]
  simp only [show ABI.isDynamicABIType Pow.uint256 = false by rfl,
    show ABI.staticABIEncodedSize? Pow.uint256 = some 32 by rfl, Bool.false_eq_true,
    ↓reduceIte, bind, Option.bind]
  unfold Pow.uint256
  rw [ABI.decodeABIValue?.eq_def]
  rw [len] at fit
  simp [ABI.readWord?,ABI.readBytes?,fit]

end SteleBridge
