import SteleBridge.ABI
import Frontend.Stele.Syntax

/-!
# Modern Solidity scalar argument decoding

Each scalar consumes one complete word. Extra bytes after the argument
area do not enter the locals, and the signed size check applies only
when there is at least one parameter.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Decode

open EvmBridge Sonatina Frontend.Stele

def scalar : Frontend.Stele.Ty → ABI.ABIType
  | .uint256 => Pow.uint256
  | .bool => .elem .bool
  | .address => .elem .address

noncomputable def unpack : Frontend.Stele.Ty → Nat → Option Stele.Value
  | .uint256, n => some (.int n)
  | .bool, n => if n < 2 then some (.bool (n == 1)) else none
  | .address, n => if n < 2^160 then some (.address (.ofNat n)) else none

noncomputable def locals (cd : CallData) (ps : List Param) : Nat → Stele.Store → Option Stele.Store :=
  ps.foldr (fun p k off ρ =>
    (unpack p.ty (cd.word off)).bind (fun v => k (off+32) (ρ.insert p.name v)))
    (fun _ ρ => some ρ)

theorem locals_cons (cd : CallData) (p : Param) (ps : List Param) (off : Nat) (ρ : Stele.Store) :
    locals cd (p::ps) off ρ =
      (unpack p.ty (cd.word off)).bind (fun v => locals cd ps (off+32) (ρ.insert p.name v)) := rfl

private theorem staticSize (t : Frontend.Stele.Ty) :
    ABI.staticABIEncodedSize? (scalar t) = some 32 := by cases t <;> rfl

private theorem fixed (t : Frontend.Stele.Ty) :
    ABI.isDynamicABIType (scalar t) = false := by cases t <;> rfl

private theorem tupleSize (ps : List Param) :
    ABI.abiTupleHeadSize? (ps.map (scalar ∘ Param.ty)) = some (32 * ps.length) := by
  induction ps with
  | nil => rw [List.map_nil, ABI.abiTupleHeadSize?]; rfl
  | cons p ps ih =>
    rw [List.map_cons, ABI.abiTupleHeadSize?]
    simp [ih, fixed, staticSize, Nat.mul_succ, Nat.add_comm]

private theorem noDynamic (ps : List Param) :
    (ps.map (scalar ∘ Param.ty)).any ABI.isDynamicABIType = false := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ih, fixed]

private theorem noDynamicGuard (ps : List Param) :
    ABI.solcTotalSizeDynamicGuard (ps.map (scalar ∘ Param.ty)) = false := by
  cases ps with
  | nil => rfl
  | cons p ps =>
    rcases p with ⟨_, t⟩
    cases t <;> cases ps <;> rfl

private theorem readWord (xs : Bytes) (off : Nat) (h : off + 32 ≤ xs.length) :
    ABI.readWord? xs off = some (ABI.bytesToWord ((xs.drop off).take 32)) ∧
    (ABI.bytesToWord ((xs.drop off).take 32)).toNat = readBE 32 (xs.drop off) := by
  have len : ((xs.drop off).take 32).length = 32 := by
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  exact ⟨by simp [ABI.readWord?, ABI.readBytes?, len],
    bytesWord _ (by rw [List.length_drop]; omega)⟩

private theorem unpackWord (t : Frontend.Stele.Ty) (w : EVM.Word) :
    ABI.decodeABIWord? (scalar t) w = unpack t w.toNat := by
  cases t with
  | uint256 =>
    change (if 256 = 0 then none else if w.toNat < EVM.twoPow 256 then
      some (Stele.Value.int w.toNat) else none) = _
    rw [if_neg (by decide), if_pos (show w.toNat < EVM.twoPow 256 from w.val.isLt)]
    rfl
  | bool =>
    change (if w.toNat = 0 then some (Stele.Value.bool false)
      else if w.toNat = 1 then some (.bool true) else none) = _
    rw [unpack]
    cases w.toNat with
    | zero => rfl
    | succ n => cases n <;> rfl
  | address => rfl

private theorem value (t : Frontend.Stele.Ty) (xs : Bytes) (off : Nat)
    (h : off+32 ≤ xs.length) :
    ABI.decodeABIValue? (scalar t) xs off =
      (unpack t (readBE 32 (xs.drop off))).map (fun v => (v,off+32)) := by
  obtain ⟨rd, word⟩ := readWord xs off h
  have general : ABI.decodeABIValue? (scalar t) xs off = (do
      let w ← ABI.readWord? xs off
      let v ← ABI.decodeABIWord? (scalar t) w
      some (v, off+32)) := by
    cases t <;> rw [ABI.decodeABIValue?.eq_def] <;> rfl
  rw [general, rd]
  simp only [bind, Option.bind, unpackWord, word]
  cases unpack t _ <;> rfl

private theorem bindAux (cd : CallData) (ps : List Param) (off head top : Nat) (ρ : Stele.Store)
    (h : off + 32 * ps.length ≤ (cd.bytes.drop 4).length) :
    (ABI.decodeABIValues? (ps.map (scalar ∘ Param.ty)) (cd.bytes.drop 4) 0 off head top).bind
      (fun pair => ABI.decodeCalldata.insertValues (ps.map Param.name) pair.1 ρ) =
      locals cd ps (4 + off) ρ := by
  induction ps generalizing off top ρ with
  | nil =>
    rw [List.map_nil, ABI.decodeABIValues?]
    rfl
  | cons p ps ih =>
    rw [List.length_cons, Nat.mul_succ] at h
    rw [List.map_cons, List.map_cons, ABI.decodeABIValues?]
    simp only [Function.comp_apply, fixed, staticSize, Bool.false_eq_true, ↓reduceIte, bind,
      Option.bind, Nat.zero_add]
    rw [value p.ty _ off (by omega), List.drop_drop, locals_cons]
    unfold CallData.word
    cases he : unpack p.ty (readBE 32 (cd.bytes.drop (4 + off))) with
    | none => rfl
    | some v =>
      have ih' := ih (off + 32) (max top (off + 32)) (ρ.insert p.name v) (by omega)
      rw [← Nat.add_assoc] at ih'
      simp only [Option.map, ↓reduceIte]
      cases hd : ABI.decodeABIValues? (ps.map (scalar ∘ Param.ty)) (cd.bytes.drop 4) 0
        (off + 32) head (max top (off+32)) <;> rw [hd] at ih' <;> exact ih'

/-- The source decoder and the frontend read the same words in declaration
order. In particular the final permissible argument byte need not be the last
byte of calldata. -/
theorem calldata (I : Ethereum.ExecutionEnv) (ps : List Param) :
    ABI.decodeCalldata (ps.map Param.name) (ps.map (scalar ∘ Param.ty)) I.calldata =
      if 4 + 32 * ps.length ≤ (frameData I).size ∧
          (ps.isEmpty = true ∨ (frameData I).size < 2^255 + 4) then
        locals (frameData I) ps 4 ∅ else none := by
  cases ps with
  | nil =>
    rw [List.map_nil, List.map_nil, decodeEmpty]; simp [locals]
  | cons p ps =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, false_or]
    delta ABI.decodeCalldata
    rw [toList_data, noDynamic, noDynamicGuard]
    change _ = if 4 + 32 * (p :: ps).length ≤ I.calldata.data.toList.length ∧
      I.calldata.data.toList.length < 2^255 + 4 then _ else none
    by_cases tiny : I.calldata.data.toList.length < 4
    · rw [if_pos tiny, if_neg (by omega)]
    rw [if_neg tiny, if_neg (fun h => Bool.false_ne_true h.1)]
    by_cases huge : 2^255 ≤ (I.calldata.data.toList.drop 4).length
    · rw [if_pos ⟨rfl,huge⟩, if_neg (by simp only [List.length_drop] at *; omega)]
    rw [if_neg (fun h => huge h.2), if_neg (fun h => Bool.false_ne_true h.1)]
    suffices args : (ABI.decodeCalldata.decodeArgs .modern ((p::ps).map Param.name)
        ((p::ps).map (scalar ∘ Param.ty)) (I.calldata.data.toList.drop 4) ∅).map Prod.fst =
        (if 4 + 32 * (p :: ps).length ≤ I.calldata.data.toList.length ∧
          I.calldata.data.toList.length < 2 ^ 255 + 4 then locals (frameData I) (p :: ps) 4 ∅
          else none) by
      rw [← args]
      cases ABI.decodeCalldata.decodeArgs .modern ((p::ps).map Param.name)
        ((p::ps).map (scalar ∘ Param.ty)) (I.calldata.data.toList.drop 4) ∅ <;> rfl
    delta ABI.decodeCalldata.decodeArgs
    simp only [List.map_cons]
    rw [← List.map_cons, ← List.map_cons, tupleSize]
    dsimp only [bind, Option.bind]
    by_cases short : (I.calldata.data.toList.drop 4).length < 32*(p::ps).length
    · rw [if_pos short, if_neg (by simp only [List.length_drop] at *; omega)]; rfl
    rw [if_neg short, if_pos (by simp only [List.length_drop] at *; omega)]
    have bind := bindAux (frameData I) (p::ps) 0 (32*(p::ps).length) (32*(p::ps).length) ∅
      (by rw [Nat.zero_add]; exact Nat.le_of_not_lt short)
    rw [← bind, show (frameData I).bytes = I.calldata.data.toList from rfl]
    cases ABI.decodeABIValues? ((p::ps).map (scalar ∘ Param.ty)) (I.calldata.data.toList.drop 4)
      0 0 (32*(p::ps).length) (32*(p::ps).length) with
    | none => rfl
    | some pair =>
      obtain ⟨vs, _⟩ := pair
      simp only [Option.bind]
      cases ABI.decodeCalldata.insertValues ((p :: ps).map Param.name) vs ∅ <;> rfl

end SteleBridge.Decode
