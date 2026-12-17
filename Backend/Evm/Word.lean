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

theorem wrap256_of_lt {n : Nat} (h : n < wordMod) : wrap256 n = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if wordMod ≤ n + 1 then Nat.modCore (n + 1) wordMod else n + 1) = n + 1
    exact if_neg (Nat.not_le_of_lt h)

theorem wrap256_idempotent (n : Nat) : wrap256 (wrap256 n) = wrap256 n :=
  wrap256_of_lt (Nat.mod_lt _ (by decide : 0 < wordMod))

private theorem cancel (x y : Nat) : x + y - y = x := by
  induction y with
  | zero => rfl
  | succ y ih => exact (Nat.succ_sub_succ (x+y) y).trans ih

/-- The SUB instruction on a positive word and 1 computes its predecessor. -/
theorem wrap256_pred {n : Nat} (h : n + 1 < wordMod) :
    wrap256 (wordMod + wrap256 (n+1) - 1) = n := by
  rw [wrap256_of_lt h, Nat.add_comm wordMod, Nat.succ_add, Nat.succ_sub_one]
  unfold wrap256
  have pos : 0 < wordMod := by decide
  generalize wordMod = d at *
  cases d with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | succ d =>
    have h₁ : d.succ ≤ n + d.succ := Nat.le_add_left _ _
    have h₂ : n + d.succ - d.succ < d.succ :=
      (cancel n d.succ).symm ▸ Nat.lt_of_succ_lt h
    change (if d.succ ≤ n + d.succ then Nat.modCore (n + d.succ) d.succ else n + d.succ) = n
    rw [if_pos h₁]
    unfold Nat.modCore
    erw [dif_pos (pos), Nat.modCore.go, dif_pos h₁, Nat.modCore.go.eq_1 _ pos _ (n+d),
        dif_neg (Nat.not_le_of_lt h₂), cancel]

end Sonatina
