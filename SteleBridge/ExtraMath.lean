import SteleBridge.Keys
import SteleBridge.ElabBinary

/-! # Scalar agreement for the extra integer instructions
Unsigned source operands are represented directly. For operations with a
signed input convention the admissibility check establishes a clear sign bit.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Frontend.Stele

local instance : NeZero wordMod := ⟨by decide⟩

abbrev ArithOp := Frontend.Stele.Arithmetic

theorem scalar_val {a : Nat} (h : a < wordMod) : (Scalar.ofNat a).val = a :=
  Nat.mod_eq_of_lt h

theorem normal (a : Nat) :
    Stele.normalizeInt Reuse.uint256Int a = Int.ofNat (wrap256 a) := by
  change (a : Int) % (wordMod : Int) = ↑(a % wordMod)
  exact (Int.natCast_emod _ _).symm

theorem normal_small {a : Nat} (h : a < wordMod) :
    Stele.normalizeInt Reuse.uint256Int a = Int.ofNat a := by
  rw [normal,wrap256_of_lt h]

private theorem bit {a b : Nat} (ha : a < wordMod) (hb : b < wordMod) (op : Nat → Nat → Nat) :
    Stele.evalIntBitwise Reuse.uint256Int op a b = .int (wrap256 (op a b)) := by
  change Stele.Value.int (Stele.normalizeInt Reuse.uint256Int
    (op (Stele.normalizeInt Reuse.uint256Int a).toNat (Stele.normalizeInt Reuse.uint256Int b).toNat)) = _
  rw [normal_small ha, normal_small hb, normal]; rfl

theorem bitNot_ok {a : Nat} (ha : a < wordMod) :
    Stele.evalUnaryOp? (.bitNot Reuse.uint256Int) (.int a) =
      some (.int (Scalar.lnot (Scalar.ofNat a)).val) := by
  change some (Stele.Value.int (Stele.normalizeInt Reuse.uint256Int
    (wordMod - 1 - (Stele.normalizeInt Reuse.uint256Int a).toNat : Nat))) = _
  rw [normal_small ha,normal_small (by omega),Scalar.lnot,Fin.val_sub,scalar_val ha,scalar_val (by decide)]
  rw [show wordMod - a + (wordMod - 1) = wordMod - 1 - a + wordMod by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; rfl

private theorem pow_aux (k n : Nat) (a b : Scalar.W) (lt : n < 2^k) :
    (Scalar.powAux k a b n).val = (a.val * b.val^n) % wordMod := by
  induction k generalizing n a b with
  | zero =>
    have : n = 0 := by omega
    subst n
    simp [Scalar.powAux, Nat.mod_eq_of_lt a.isLt]
  | succ k ih =>
    rw [Scalar.powAux]
    by_cases z : n = 0
    · subst n
      simp [Nat.mod_eq_of_lt a.isLt]
    rw [if_neg z]
    rw [Nat.pow_succ] at lt
    have small : n / 2 < 2^k := by omega
    split
    · rename_i odd
      have odd' := eq_of_beq odd
      rw [ih _ _ _ small,Fin.val_mul,Fin.val_mul,Nat.mod_mul_mod,
        ← Nat.mul_mod_mod (a.val*b.val), ← Nat.pow_mod, Nat.mul_mod_mod,
        ← Nat.pow_two, ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_succ']
      rw [show (2 * (n / 2)).succ = n by omega]
    · rename_i even
      have even' : n % 2 ≠ 1 := fun e => even (by rw [e]; rfl)
      rw [ih _ _ _ small,Fin.val_mul,← Nat.mul_mod_mod a.val, ← Nat.pow_mod,
        Nat.mul_mod_mod,← Nat.pow_two,← Nat.pow_mul,show 2 * (n / 2) = n by omega]

theorem pow_ok (a b : Scalar.W) :
    (Scalar.exp a b).val = wrap256 (a.val^b.val) := by
  rw [Scalar.exp,pow_aux _ _ _ _ b.isLt, show (1 : Scalar.W).val = 1 by decide,Nat.one_mul]
  rfl

theorem lowHalf_ok {w : Context} {e : Expr} {a : Nat}
    (h : Admission.lowHalf e = true)
    (ev : Stele.evalExpr? w.cfg w.fr w.evm (source e) = .ok (.int a)) :
    a < 2^255 := by
  cases e <;> try contradiction
  · rename_i n
    rw [srcInt, Stele.evalExpr?] at ev
    cases ev
    exact of_decide_eq_true h
  · rename_i op x y
    cases op <;> try contradiction
    cases y <;> try contradiction
    rename_i n
    rw [srcBin, bin, Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),
      srcInt, Stele.evalExpr?] at ev
    cases hx : Stele.evalExpr? w.cfg w.fr w.evm (source x) <;> rw [hx] at ev <;> try cases ev
    rename_i y
    change Stele.evalBinaryOp? .mod y (.int n) = _ at ev
    cases y <;> try cases ev
    rename_i v
    change (if (n : Int) = 0 then Stele.EvalResult.revert else .ok (Stele.Value.int (v % n))) = _ at ev
    split at ev
    · contradiction
    · rename_i nz
      have eq := Stele.Value.int.inj (Stele.EvalResult.ok.inj ev)
      have l := Int.emod_lt_of_pos v (show (0 : Int) < n by omega)
      have h' : n ≤ 2^255 := of_decide_eq_true h
      omega

set_option backward.match.sparseCases false in
def scalarResult (op : ArithOp) (a b : Nat) : Scalar.W :=
  match op with
  | .shl | .shr | .sar => op.apply (Scalar.ofNat b) (Scalar.ofNat a)
  | .bitAnd | .bitOr | .bitXor | .sdiv | .srem | .exp => op.apply (Scalar.ofNat a) (Scalar.ofNat b)

def mathSource (op : ArithOp) (x y : Stele.Expr) : Stele.Expr :=
  if op = .exp then modular (.binary .exp x y) else .binary (mathOp op) x y

set_option backward.match.sparseCases false in
def divLike : ArithOp → Bool
  | .sdiv | .srem => true
  | _ => false

theorem shr_ok {a b : Nat} (ha : a < wordMod) (hb : b < wordMod) :
    (Scalar.shr (Scalar.ofNat b) (Scalar.ofNat a)).val = if 256 ≤ b then 0 else a / 2^b := by
  rw [Scalar.shr]
  change (if (256 : Scalar.W).val ≤ (Scalar.ofNat b).val then (0 : Scalar.W) else _).val = _
  rw [scalar_val hb, show (256 : Scalar.W).val = 256 by decide]
  split
  · rfl
  · change (((Scalar.ofNat a).val >>> (Scalar.ofNat b).val) % wordMod) = _
    rw [scalar_val ha,scalar_val hb,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem shl_ok {a b : Nat} (ha : a < wordMod) (hb : b < wordMod) :
    (Scalar.shl (Scalar.ofNat b) (Scalar.ofNat a)).val =
      if 256 ≤ b then 0 else wrap256 (a * 2^b) := by
  rw [Scalar.shl]
  change (if (256 : Scalar.W).val ≤ (Scalar.ofNat b).val then (0 : Scalar.W) else _).val = _
  rw [scalar_val hb, show (256 : Scalar.W).val = 256 by decide]
  split
  · rfl
  · change (((Scalar.ofNat a).val <<< (Scalar.ofNat b).val) % wordMod) = _
    rw [scalar_val ha,scalar_val hb,Nat.shiftLeft_eq]
    rfl

theorem smod_ok {a b : Nat} (ha : a < 2^255) (hb : b < 2^255) (nz : b ≠ 0) :
    (Scalar.smod (Scalar.ofNat a) (Scalar.ofNat b)).val = a % b := by
  have wa : a < wordMod := Nat.lt_trans ha (by decide)
  have wb : b < wordMod := Nat.lt_trans hb (by decide)
  have z (x : Scalar.W) : (x == 0) = decide (x.val = 0) := by
    by_cases e : x = 0
    · subst x; rfl
    · have hn : x.val ≠ 0 := fun h => e (Fin.ext h)
      simp [e,hn]
  simp only [Scalar.smod,Scalar.abs,Scalar.sgn,z,scalar_val wa,scalar_val wb,
    Nat.not_le_of_gt ha,Nat.not_le_of_gt hb,beq_iff_eq,nz,↓reduceIte,decide_false,Bool.false_eq_true]
  by_cases ea : a = 0
  · rw [ea]; simp; rfl
  · simp only [ea,decide_false,Bool.false_eq_true,↓reduceIte,one_mul]
    exact scalar_val (Nat.lt_trans (Nat.mod_lt a (Nat.pos_of_ne_zero nz)) wb)

private theorem signed_val {a : Nat} (h : a < 2^255) :
    Stele.normalizeInt (.sint ⟨256,by decide⟩) a = a := by
  rw [Stele.normalizeInt]
  dsimp only
  have v : (a : Int) % Int.ofNat (EVM.twoPow 256) = a := normal_small (Nat.lt_trans h (by decide))
  rw [v,if_pos (show (a : Int) < Int.ofNat (EVM.twoPow (256-1)) from Int.ofNat_lt.mpr h)]

private theorem evalPow (a b : Int) :
    Stele.evalBinaryOp? .exp (.int a) (.int b) =
      if b < 0 then .error .typeError else .ok (.int (a ^ b.toNat)) := rfl

private theorem evalShl (a b : Int) :
    Stele.evalBinaryOp? (.shl Reuse.uint256Int) (.int a) (.int b) =
      if b < 0 then .error .typeError else if 256 ≤ b.toNat then .ok (.int 0)
      else .ok (.int (Stele.normalizeInt Reuse.uint256Int (a * Int.ofNat (EVM.twoPow b.toNat)))) := rfl

private theorem evalShr (t : ABI.IntType) (a b : Int) :
    Stele.evalBinaryOp? (.shr t) (.int a) (.int b) =
      if b < 0 then .error .typeError else
      let x := Stele.normalizeInt t a
      if t.bitWidth.val ≤ b.toNat then .ok (.int (if t.isSigned && x < 0 then -1 else 0))
      else .ok (.int (x / Int.ofNat (EVM.twoPow b.toNat))) := rfl

private theorem evalSdiv (a b : Int) :
    Stele.evalBinaryOp? .sdiv (.int a) (.int b) =
      if b = 0 then .revert else .ok (.int (a.tdiv b)) := rfl

private theorem evalSrem (a b : Int) :
    Stele.evalBinaryOp? .srem (.int a) (.int b) =
      if b = 0 then .revert else .ok (.int (a.tmod b)) := rfl

theorem math_ok (w : Context) {x y : Expr} (op : ArithOp) {a b : Nat}
    (ha : a < wordMod) (hb : b < wordMod)
    (ex : Stele.evalExpr? w.cfg w.fr w.evm (source x) = .ok (.int a))
    (ey : Stele.evalExpr? w.cfg w.fr w.evm (source y) = .ok (.int b))
    (ok : Admission.extraSafe (.binary op) (.cons x (.cons y .nil)) = true) :
    Stele.evalExpr? w.cfg w.fr w.evm (mathSource op (source x) (source y)) =
      if divLike op && decide (b = 0) then .revert else
        .ok (.int (scalarResult op a b).val) := by
  have na : mathOp op ≠ .and := by cases op <;> decide
  have nr : mathOp op ≠ .or := by cases op <;> decide
  by_cases e : op = .exp
  · subst op
    rw [mathSource,if_pos rfl,modular,Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),
      Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),ex,ey]
    rw [Stele.evalExpr?,scalarResult,Frontend.Stele.Arithmetic.apply,pow_ok,scalar_val ha,scalar_val hb]
    simp only [Bind.bind,Stele.EvalResult.bind,evalPow,Int.natCast_nonneg,
      not_lt.mpr,↓reduceIte,divLike,Bool.false_and,Bool.false_eq_true]
    change Stele.EvalResult.ok (Stele.Value.int ((a : Int)^b % wordMod)) =
      .ok (.int ((↑(a^b % wordMod) : Int)))
    rw [Int.natCast_emod, Nat.cast_pow]
  rw [mathSource,if_neg e,Stele.evalExpr?.eq_23 _ _ _ _ _ _ na nr,ex,ey]
  change Stele.evalBinaryOp? (mathOp op) (.int a) (.int b) = _
  cases op with
  | exp => contradiction
  | bitAnd =>
    change Stele.EvalResult.ok (Stele.evalIntBitwise _ Nat.land _ _) =
      .ok (.int (Scalar.land (Scalar.ofNat a) (Scalar.ofNat b)).val)
    rw [bit ha hb]
    have eq := EvmBridge.Words.land_eq ⟨Scalar.ofNat a⟩ ⟨Scalar.ofNat b⟩
    change Stele.EvalResult.ok (Stele.Value.int _) = .ok (.int ((Ethereum.UInt256.mk (Scalar.land (Scalar.ofNat a) (Scalar.ofNat b))).val.val))
    rw [← eq]
    change _ = Stele.EvalResult.ok (Stele.Value.int (wrap256 ((Scalar.ofNat a).val &&& (Scalar.ofNat b).val)))
    rw [scalar_val ha,scalar_val hb]; rfl
  | bitOr =>
    change Stele.EvalResult.ok (Stele.evalIntBitwise Reuse.uint256Int Nat.lor a b) =
      .ok (.int (Scalar.lor (Scalar.ofNat a) (Scalar.ofNat b)).val)
    rw [bit ha hb]
    have eq := EvmBridge.Words.lor_eq ⟨Scalar.ofNat a⟩ ⟨Scalar.ofNat b⟩
    change Stele.EvalResult.ok (Stele.Value.int _) = .ok (.int ((Ethereum.UInt256.mk (Scalar.lor (Scalar.ofNat a) (Scalar.ofNat b))).val.val))
    rw [← eq]
    change _ = Stele.EvalResult.ok (Stele.Value.int (wrap256 ((Scalar.ofNat a).val ||| (Scalar.ofNat b).val)))
    rw [scalar_val ha,scalar_val hb]; rfl
  | bitXor =>
    change Stele.EvalResult.ok (Stele.evalIntBitwise Reuse.uint256Int Nat.xor a b) =
      .ok (.int (Scalar.xor (Scalar.ofNat a) (Scalar.ofNat b)).val)
    rw [bit ha hb]
    have eq := EvmBridge.Words.xor_eq ⟨Scalar.ofNat a⟩ ⟨Scalar.ofNat b⟩
    change Stele.EvalResult.ok (Stele.Value.int _) = .ok (.int ((Ethereum.UInt256.mk (Scalar.xor (Scalar.ofNat a) (Scalar.ofNat b))).val.val))
    rw [← eq]
    change _ = Stele.EvalResult.ok (Stele.Value.int (wrap256 ((Scalar.ofNat a).val ^^^ (Scalar.ofNat b).val)))
    rw [scalar_val ha,scalar_val hb]; rfl
  | shl =>
    rw [mathOp,evalShl,if_neg (by omega),scalarResult,Frontend.Stele.Arithmetic.apply,shl_ok ha hb]
    change (if 256 ≤ b then Stele.EvalResult.ok (Stele.Value.int 0) else
      .ok (Stele.Value.int (Stele.normalizeInt Reuse.uint256Int ((a : Int) * ↑(2^b : Nat))))) = _
    split
    · rfl
    · rw [← Nat.cast_mul,normal]; rfl
  | shr =>
    rw [mathOp,evalShr,if_neg (by omega),scalarResult,Frontend.Stele.Arithmetic.apply,
      shr_ok ha hb,normal_small ha]
    change (if 256 ≤ b then Stele.EvalResult.ok (Stele.Value.int 0) else .ok (Stele.Value.int ((a : Int) / ↑(2^b : Nat)))) = _
    split
    · rfl
    · rw [← Int.natCast_ediv]; rfl
  | sar =>
    have lh := lowHalf_ok (w := w) ok ex
    rw [mathOp,evalShr,if_neg (by omega),scalarResult,Frontend.Stele.Arithmetic.apply,
      Scalar.sar,scalar_val ha,if_neg (Nat.not_le_of_gt lh),shr_ok ha hb,signed_val lh]
    change (if 256 ≤ b then Stele.EvalResult.ok (Stele.Value.int (if (a : Int) < 0 then -1 else 0)) else
      .ok (Stele.Value.int ((a : Int) / ↑(2^b : Nat)))) = _
    rw [if_neg (show ¬ (a : Int) < 0 from not_lt.mpr (Int.natCast_nonneg _))]
    split
    · rfl
    · rw [← Int.natCast_ediv]; rfl
  | sdiv =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp (show (Admission.lowHalf x && Admission.lowHalf y) = true from ok)
    have la := lowHalf_ok (w := w) hx ex
    have lb := lowHalf_ok (w := w) hy ey
    rw [mathOp,evalSdiv,scalarResult,Frontend.Stele.Arithmetic.apply,Scalar.sdiv,scalar_val ha,
      scalar_val hb,if_neg (Nat.not_le_of_gt la),if_neg (Nat.not_le_of_gt lb),Scalar.div,← Int.ofNat_tdiv]
    simp only [scalar_val ha,scalar_val hb,divLike,Bool.true_and,decide_eq_true_eq,Int.natCast_eq_zero]
  | srem =>
    obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp (show (Admission.lowHalf x && Admission.lowHalf y) = true from ok)
    have la := lowHalf_ok (w := w) hx ex
    have lb := lowHalf_ok (w := w) hy ey
    rw [mathOp,evalSrem,scalarResult,Frontend.Stele.Arithmetic.apply,← Int.ofNat_tmod]
    simp only [divLike,Bool.true_and,decide_eq_true_eq,Int.natCast_eq_zero]
    split
    · rfl
    next nz => rw [smod_ok la lb nz]
