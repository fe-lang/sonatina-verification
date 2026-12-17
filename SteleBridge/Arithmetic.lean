import SteleBridge.Ingest
import Backend.Evm.EvmMachine

/-! # Checked scalar arithmetic

Relate the overflow tests emitted by the scalar elaborator to the pinned
integer evaluator. Operands already denote unsigned words. The affine case
checks only the final result of the unbounded expression.
-/

set_option autoImplicit false

namespace SteleBridge.Arithmetic
open Stele Sonatina

variable {a b x : Nat}

theorem addOverflow (ha : a < wordMod) (hb : b < wordMod) :
    wrap256 (a + b) < a ↔ wordMod ≤ a + b := by
  by_cases fits : a + b < wordMod
  · rw [wrap256_of_lt fits]; omega
  · rw [wrap256, Nat.mod_eq_sub_mod (Nat.le_of_not_lt fits), Nat.mod_eq_of_lt (by omega)]
    omega

theorem subExact (ha : a < wordMod) (fits : b ≤ a) :
    wrap256 (wordMod + a - b) = a - b := by
  rw [Nat.add_sub_assoc fits, wrap256, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

theorem mulFits : (b = 0 ∨ wrap256 (a*b) / b = a) ↔ a*b < wordMod := by
  by_cases h : b = 0
  · subst b; simp only [Nat.mul_zero, true_or]; exact iff_of_true trivial (by decide)
  have pos := Nat.pos_of_ne_zero h
  constructor
  · rintro (e|e)
    · contradiction
    have le : a*b ≤ wrap256 (a*b) := (Nat.le_div_iff_mul_le pos).mp (le_of_eq e.symm)
    exact Nat.lt_of_le_of_lt le (Nat.mod_lt _ (by decide : 0 < wordMod))
  · intro fits
    rw [wrap256_of_lt fits, Nat.mul_div_cancel _ pos]
    exact Or.inr rfl

/-- Bypass the comparison for a constant function and for the all-inputs
bound 2^256, which cannot itself be represented by a word. -/
theorem affineFits (hx : x < wordMod) (hb : b < wordMod) :
    let limit := (wordMod - 1 - b) / a + 1
    (a = 0 ∨ limit = wordMod ∨ x < wrap256 limit) ↔ x*a+b < wordMod := by
  dsimp only
  by_cases h : a = 0
  · subst a; simp [hb]
  have iff : x*a+b < wordMod ↔ x ≤ (wordMod - 1 - b) / a := by
    rw [Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h)]
    omega
  rw [iff]
  have := Nat.div_le_self (wordMod - 1 - b) a
  by_cases cap : (wordMod - 1 - b) / a + 1 = wordMod
  · omega
  · rw [wrap256_of_lt (by omega)]
    omega

variable {cfg : Config} {fr : Frame} {s : EVM.State} {e l r : Expr}

abbrev uint256 : ABI.IntType := .uint ⟨256, by decide⟩

theorem inRange (v : Int) (hv : evalExpr? cfg fr s e = .ok (.int v)) :
    evalExpr? cfg fr s (.inRange uint256 e) =
      if 0 ≤ v ∧ v < (wordMod : Int) then .ok (.int v) else .revert := by
  rw [evalExpr?.eq_26, hv]
  change (if (decide (v < 0) || decide (v ≥ 2 ^ 256)) then EvalResult.revert
    else .ok (Value.int v)) = _
  have eq : (wordMod : Int) = 2 ^ 256 := rfl
  rw [eq]
  split_ifs <;> simp_all
  omega

theorem checkedAdd (ha : a < wordMod) (hb : b < wordMod)
    (hl : evalExpr? cfg fr s l = .ok (.int a)) (hr : evalExpr? cfg fr s r = .ok (.int b)) :
    evalExpr? cfg fr s (.inRange uint256 (.binary .add l r)) =
      if wrap256 (a+b) < a then .revert else .ok (.int (wrap256 (a+b))) := by
  have expr : evalExpr? cfg fr s (.binary .add l r) = .ok (.int ((a : Int) + b)) := by
    rw [evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide), hl, hr]; rfl
  rw [inRange _ expr]
  by_cases h : a+b < wordMod
  · rw [if_pos (by omega), wrap256_of_lt h, if_neg (by omega), Int.natCast_add]
  · rw [if_neg (by omega), if_pos ((addOverflow ha hb).2 (by omega))]

theorem checkedSub (ha : a < wordMod)
    (hl : evalExpr? cfg fr s l = .ok (.int a)) (hr : evalExpr? cfg fr s r = .ok (.int b)) :
    evalExpr? cfg fr s (.inRange uint256 (.binary .sub l r)) =
      if a < b then .revert else .ok (.int (wrap256 (wordMod + a - b))) := by
  have expr : evalExpr? cfg fr s (.binary .sub l r) = .ok (.int ((a : Int) - b)) := by
    rw [evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide), hl, hr]; rfl
  rw [inRange _ expr]
  by_cases h : a < b
  · rw [if_neg (by omega), if_pos h]
  · rw [if_pos (by omega), if_neg h, subExact ha (by omega), Int.natCast_sub (by omega)]

theorem checkedMul (hl : evalExpr? cfg fr s l = .ok (.int a))
    (hr : evalExpr? cfg fr s r = .ok (.int b)) :
    evalExpr? cfg fr s (.inRange uint256 (.binary .mul l r)) =
      if b = 0 ∨ wrap256 (a*b) / b = a then .ok (.int (wrap256 (a*b))) else .revert := by
  have expr : evalExpr? cfg fr s (.binary .mul l r) = .ok (.int ((a : Int) * b)) := by
    rw [evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide), hl, hr]; rfl
  rw [inRange _ expr, ← Int.natCast_mul]
  by_cases h : a*b < wordMod
  · rw [if_pos (by omega), if_pos (mulFits.2 h), wrap256_of_lt h]
  · rw [if_neg (by omega), if_neg (mt mulFits.1 h)]

theorem checkedAffine (a b : Nat) (hx : x < wordMod)
    (he : evalExpr? cfg fr s e = .ok (.int x)) :
    evalExpr? cfg fr s (.inRange uint256 (.binary .add (.binary .mul e (.intLit a)) (.intLit b))) =
      let limit := (wordMod - 1 - b) / a + 1
      if b ≥ wordMod then .revert else
      if a = 0 ∨ limit = wordMod ∨ x < wrap256 limit then
        .ok (.int (wrap256 (wrap256 (x*a) + b))) else .revert := by
  have expr : evalExpr? cfg fr s (.binary .add (.binary .mul e (.intLit a)) (.intLit b)) =
      .ok (.int ((x : Int) * a + b)) := by
    rw [evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),
      evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide), he, evalExpr?, evalExpr?]; rfl
  dsimp only
  rw [inRange _ expr, ← Int.natCast_mul, ← Int.natCast_add]
  by_cases hb : b ≥ wordMod
  · rw [if_pos hb, if_neg (by omega)]
  rw [if_neg hb]
  have hb := Nat.lt_of_not_ge hb
  by_cases h : x*a+b < wordMod
  · rw [if_pos (by omega), if_pos ((affineFits hx hb).2 h), wrap256_of_lt (by omega : x*a < wordMod),
        wrap256_of_lt h]
  · rw [if_neg (by omega), if_neg (mt (affineFits hx hb).1 h)]

theorem div (hl : evalExpr? cfg fr s l = .ok (.int a)) (hr : evalExpr? cfg fr s r = .ok (.int b)) :
    evalExpr? cfg fr s (.binary .div l r) =
      if b = 0 then .revert else .ok (.int (a / b : Nat)) := by
  rw [evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide), hl, hr]
  change (if (b : Int) = 0 then EvalResult.revert else .ok (Value.int ((a : Int) / b))) = _
  simp only [Int.natCast_ediv, Int.natCast_eq_zero]

theorem mod (hl : evalExpr? cfg fr s l = .ok (.int a)) (hr : evalExpr? cfg fr s r = .ok (.int b)) :
    evalExpr? cfg fr s (.binary .mod l r) =
      if b = 0 then .revert else .ok (.int (a % b : Nat)) := by
  rw [evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide), hl, hr]
  change (if (b : Int) = 0 then EvalResult.revert else .ok (Value.int ((a : Int) % b))) = _
  simp only [Int.natCast_emod, Int.natCast_eq_zero]

end SteleBridge.Arithmetic
