import Backend.Evm.Dialects.CallEnv

/-!
# Scalar ABI observations

The dispatcher's first word overlaps the first 28 bytes of argument data.
Taking its high four bytes recovers the selector for every trailing payload.
-/

set_option autoImplicit false

namespace SonatinaExamples.Stele.ABI
open Sonatina

private theorem mulAssoc (x y z : Nat) : x * y * z = x * (y * z) := by
  induction z with
  | zero => rfl
  | succ z ih => rw [Nat.mul_succ, Nat.mul_succ y, Nat.mul_add, ih]

private theorem powSum (k n : Nat) : 256 ^ (n+k) = 256 ^ n * 256 ^ k := by
  induction k with
  | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih => rw [Nat.add_succ, Nat.pow_succ, Nat.pow_succ 256 k, ih, mulAssoc]

private theorem highLow (n k : Nat) (xs : Bytes) :
    readBE (n+k) xs = 256 ^ k * readBE n xs + readBE k (xs.drop n) := by
  induction n generalizing xs with
  | zero => rw [Nat.zero_add, readBE, Nat.mul_zero, Nat.zero_add, List.drop_zero]
  | succ n ih =>
    rw [Nat.succ_add]
    cases xs with
    | nil => rw [readBE, readBE, Nat.mul_zero, Nat.zero_add, List.drop_nil]; cases k <;> rfl
    | cons x xs =>
      rw [readBE, readBE, List.drop_succ_cons, ih, powSum, Nat.mul_add, ← mulAssoc,
        Nat.mul_comm (256 ^ k) (x.toNat * _), Nat.add_assoc]

private theorem divHigh {a d q r : Nat} (hr : r < d) (h : a = d*q + r) : a / d = q := by
  have hd := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have lt {i j x y : Nat} (small : x < d) (less : i < j) : d*i + x < d*j + y :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _) (Nat.le_trans (Nat.mul_le_mul_left d less)
      (Nat.le_add_right _ _))
  have eq := (divMod _ _ hd).symm.trans h
  rcases Nat.lt_trichotomy (a/d) q with left | same | right
  · exact (Nat.ne_of_lt (lt (Nat.mod_lt a hd) left) eq).elim
  · exact same
  · exact (Nat.ne_of_lt (lt hr right) eq.symm).elim

/-- The EVM word read and unsigned division implement a four-byte prefix read. -/
theorem selectorOf (xs : Bytes) : readBE 32 xs / 2^224 = readBE 4 xs :=
  divHigh (readBE_lt 28 (xs.drop 4)) (highLow 4 28 xs)

theorem selector (sel : Nat) (tail : Bytes) (h : sel < 2^32) :
    readBE 32 (beBytes 4 sel ++ tail) / 2^224 = sel := by
  rw [selectorOf, readBE_beBytes_append]
  cases sel with
  | zero => rfl
  | succ n =>
    change (if 256^4 ≤ n + 1 then Nat.modCore (n + 1) (256^4) else n + 1) = n + 1
    exact if_neg (Nat.not_le_of_lt h)

theorem argument (sel n : Nat) (h : n < wordMod) :
    readBE 32 ((beBytes 4 sel ++ beBytes 32 n).drop 4) = n :=
  (readBE_word n).trans (wrap256_of_lt h)

open Sonatina.Typed.Lower (callFields)

theorem size (cd : CallData) (h : cd.size < wordMod) :
    wrap256 (callFields cd).calldatasize = cd.size :=
  (wrap256_idempotent cd.size).trans (wrap256_of_lt h)

theorem load (cd : CallData) (off : Nat) :
    wrap256 ((callFields cd).calldataload off) = cd.word off :=
  (wrap256_idempotent (cd.word off)).trans (wrap256_of_lt (readBE_lt 32 _))

theorem pick (cd : CallData) :
    wrap256 (wrap256 ((callFields cd).calldataload 0) / 2^224) = readBE 4 cd.bytes := by
  rw [load]
  change wrap256 (readBE 32 cd.bytes / 2^224) = _
  rw [selectorOf, wrap256_of_lt (Nat.lt_trans (readBE_lt 4 _) (by decide))]

theorem arg (cd : CallData) :
    wrap256 ((callFields cd).calldataload 4) = cd.word 4 :=
  load cd 4

theorem value (cd : CallData) : wrap256 (callFields cd).callvalue = wrap256 cd.callvalue :=
  wrap256_idempotent _

end SonatinaExamples.Stele.ABI
