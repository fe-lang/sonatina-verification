/-!
# 256-bit words

A word is a natural number below `2^256`. `wrap256` is the reduction of a natural number to a
word.
-/

set_option autoImplicit false

namespace Sonatina

/-- The modulus of a 256-bit word. -/
def wordMod : Nat := 2 ^ 256

/-- A natural number as a 256-bit word. -/
def wrap256 (n : Nat) : Nat := n % wordMod

theorem wrap256_idempotent (n : Nat) : wrap256 (wrap256 n) = wrap256 n := by
  have bound : wrap256 n < wordMod := Nat.mod_lt _ (by decide : 0 < wordMod)
  generalize wrap256 n = x at bound ⊢
  cases x with
  | zero => rfl
  | succ x =>
    change (if wordMod ≤ x + 1 then Nat.modCore (x + 1) wordMod else x + 1) = x + 1
    exact if_neg (Nat.not_le_of_lt bound)

end Sonatina
