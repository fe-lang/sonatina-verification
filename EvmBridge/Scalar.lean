import Backend.Evm.Scalar
import Ethereum.Theory.OpcodeLemmas

/-! Agreement of the bounded scalar evaluator and the pinned word operations.
Each recursive step consumes one bit of its operands. -/

namespace EvmBridge
namespace Words
open Sonatina Ethereum
open Ethereum.UInt256 (ofNat)
open private UInt256.powAux from Ethereum.UInt256

private theorem bits (f : Bool → Bool → Bool) (k x y : Nat) (hx : x < 2^k) (hy : y < 2^k) :
    Scalar.bitwise f k x y = Nat.bitwise f x y := by
  induction k generalizing x y with
  | zero =>
    have hx : x = 0 := by omega
    have hy : y = 0 := by omega
    subst x; subst y
    rw [Nat.bitwise, Scalar.bitwise]
    simp
  | succ k ih =>
    rw [Scalar.bitwise, Nat.bitwise]
    rw [Nat.pow_succ] at hx hy
    rw [ih _ _ (by omega) (by omega)]

private theorem pow (k n : Nat) (a c : UInt256) (lt : n < 2^k) :
    UInt256.powAux a c n = ⟨Scalar.powAux k a.val c.val n⟩ := by
  induction k generalizing a c n with
  | zero =>
    have : n = 0 := by omega
    subst n; rw [UInt256.powAux, Scalar.powAux]
  | succ k ih =>
    cases n with
    | zero => rw [UInt256.powAux, Scalar.powAux, if_pos rfl]
    | succ n =>
      rw [Nat.pow_succ] at lt
      rw [UInt256.powAux, Scalar.powAux, if_neg (Nat.succ_ne_zero _)]
      split <;> exact ih _ _ _ (by omega)

local instance : NeZero wordMod := ⟨by decide⟩
variable (a b : UInt256)

theorem land_eq : UInt256.land a b = ⟨Scalar.land a.val b.val⟩ := by
  rw [Scalar.land,bits _ _ _ _ a.val.isLt b.val.isLt]
  rfl
theorem lor_eq : UInt256.lor a b = ⟨Scalar.lor a.val b.val⟩ := by
  rw [Scalar.lor,bits _ _ _ _ a.val.isLt b.val.isLt]
  rfl
theorem xor_eq : UInt256.xor a b = ⟨Scalar.xor a.val b.val⟩ := by
  rw [Scalar.xor,bits _ _ _ _ a.val.isLt b.val.isLt]
  rfl

theorem exp_eq : UInt256.exp a b = ⟨Scalar.exp a.val b.val⟩ := pow 256 b.toNat ⟨1⟩ a b.val.isLt

theorem lnot_eq : UInt256.lnot a = ⟨Scalar.lnot a.val⟩ := by rfl
theorem sdiv_eq : UInt256.sdiv a b = ⟨Scalar.sdiv a.val b.val⟩ := by
  simp only [UInt256.sdiv, Scalar.sdiv, UInt256.toNat, UInt256.abs, Scalar.abs]
  split_ifs <;> rfl

theorem smod_eq : UInt256.smod a b = ⟨Scalar.smod a.val b.val⟩ := by
  have sign : a.sgn = Scalar.sgn a.val := by rfl
  have hh (v : Int) : UInt256.toSigned v = ⟨Scalar.fromInt v⟩ := by cases v <;> rfl
  have abs (v : UInt256) : v.abs = ⟨Scalar.abs v.val⟩ := by
    simp only [Scalar.abs,UInt256.abs,UInt256.toNat]; split_ifs <;> rfl
  have mod (x y : Scalar.W) :
      ((⟨x⟩ : UInt256) % (⟨y⟩ : UInt256)).val.val = if y == 0 then 0 else x.val % y.val := by
    change (UInt256.mod _ _).val.val = _
    unfold UInt256.mod
    dsimp only
    split_ifs <;> first | rfl | contradiction
  simp only [UInt256.smod, Scalar.smod, UInt256.toNat, sign, hh, abs, mod]
  split_ifs <;> rfl

theorem slt_eq : UInt256.slt a b = ⟨Scalar.slt a.val b.val⟩ := by
  change Bool.toUInt256 (Scalar.sltBool a.val b.val) = _
  unfold Scalar.slt Bool.toUInt256; split_ifs <;> rfl

theorem sgt_eq : UInt256.sgt a b = ⟨Scalar.sgt a.val b.val⟩ := by
  change Bool.toUInt256 (Scalar.sgtBool a.val b.val) = _
  unfold Scalar.sgt Bool.toUInt256; split_ifs <;> rfl

theorem shl_eq : UInt256.shiftLeft a b = ⟨Scalar.shl b.val a.val⟩ := by
  unfold UInt256.shiftLeft Scalar.shl; split_ifs <;> first | rfl | contradiction

theorem shr_eq : UInt256.shiftRight a b = ⟨Scalar.shr b.val a.val⟩ := by
  unfold UInt256.shiftRight Scalar.shr; split_ifs <;> first | rfl | contradiction

theorem sar_eq : UInt256.sar a b = ⟨Scalar.sar a.val b.val⟩ := by
  have n : b.sltBool ⟨0⟩ = decide (2^255 ≤ b.val.val) := by
    simp only [UInt256.sltBool, UInt256.toNat]
    have : ¬ b < (⟨0⟩ : UInt256) := Nat.not_lt_zero _
    split_ifs <;> simp_all
  change (if _ then UInt256.complement (UInt256.shiftRight _ _) else UInt256.shiftRight _ _) = _
  rw [n, shr_eq, shr_eq, Scalar.sar]
  simp only [decide_eq_true_eq]
  split_ifs <;> rfl

theorem signextend_eq : UInt256.signextend a b = ⟨Scalar.signextend a.val b.val⟩ := by
  simp only [UInt256.signextend, Scalar.signextend, UInt256.toNat]
  split_ifs with h
  all_goals
    try rfl
  all_goals
    rename_i h₁ h₂
    have mask : (b &&& ((⟨1⟩ : UInt256) <<< (a * ⟨8⟩ + ⟨7⟩))) =
      ⟨Scalar.land b.val (Scalar.shl (let w : Scalar.W := a.val; w * 8 + 7) 1)⟩ := by
        change UInt256.land _ (UInt256.shiftLeft _ _) = _
        rw [land_eq,shl_eq]; rfl
    rw [mask] at h₁
    simp only [ne_eq,UInt256.mk.injEq,not_not] at h₁
    simp only [ne_eq,not_not] at h₂
  · change UInt256.lor b (_ - UInt256.shiftLeft _ _) = _
    rw [lor_eq,shl_eq]; rfl
  · contradiction
  · contradiction
  · change UInt256.land b (UInt256.shiftLeft _ _ - _) = _
    rw [land_eq,shl_eq]; rfl

theorem byteAt_eq : UInt256.byteAt a b = ⟨Scalar.byteAt a.val b.val⟩ := by
  unfold UInt256.byteAt Scalar.byteAt
  change (if a.val > 31 then (⟨0⟩ : UInt256) else UInt256.land (UInt256.shiftRight _ _) _) = _
  rw [land_eq,shr_eq]; split_ifs <;> first | rfl | contradiction
theorem as_word (x : Scalar.W) :
    (⟨x⟩ : UInt256) = ofNat x.val := congrArg UInt256.mk (Fin.ext (wrap256_of_lt x.isLt).symm)

theorem exp_charge (x : Nat) :
    (if ofNat x = (⟨0⟩ : UInt256) then GasConstants.Gexp
      else GasConstants.Gexp + GasConstants.Gexpbyte * (1 + Nat.log 256 (ofNat x).toNat)) =
        Scalar.expGas x := by
  have z : ofNat x = ⟨0⟩ ↔ wrap256 x = 0 := by
    exact ⟨congrArg UInt256.toNat,fun h => congrArg UInt256.mk (Fin.ext h)⟩
  simp only [Scalar.expGas,z,Nat.log2_eq_log_two]
  rw [show 256 = 2^8 by decide,Nat.log_pow_left]
  rfl

end Words
end EvmBridge
