import SteleBridge.ElabValue

/-! # Scalar comparison at the unsigned-word boundary -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Frontend.Stele

variable {a b : Nat} {x y : Stele.Value} {t : Ty}

theorem Represents.nat (h : Represents .uint256 a x) : x = .int a :=
  (Option.some.inj h.2).symm

theorem Represents.address (h : Represents .address a x) :
    a < 2^160 ∧ x = .address (.ofNat a) := by
  rw [Represents,Decode.unpack] at h
  obtain ⟨_,he⟩ := h
  split at he
  · exact ⟨by assumption,(Option.some.inj he).symm⟩
  · cases he

theorem Represents.bool (h : Represents .bool a x) :
    (a = 0 ∧ x = .bool false) ∨ (a = 1 ∧ x = .bool true) := by
  rw [Represents,Decode.unpack] at h
  obtain ⟨_,he⟩ := h
  split at he
  · cases he
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl|rfl <;> simp
  · cases he

private theorem equalPair (x y : Stele.Value) (a b : Nat) (same : (x == y) = decide (a = b))
    (yes : Stele.evalBinaryOp? .eq x y = .ok (.bool (x == y)))
    (no : Stele.evalBinaryOp? .ne x y = .ok (.bool (!(x == y)))) :
    Stele.evalBinaryOp? .eq x y = .ok (.bool (decide (a = b))) ∧
    Stele.evalBinaryOp? .ne x y = .ok (.bool (!decide (a = b))) := by
  rw [yes,no,same]
  exact ⟨rfl,rfl⟩

theorem sameValue (ha : Represents t a x) (hb : Represents t b y) :
    Stele.evalBinaryOp? .eq x y = .ok (.bool (decide (a = b))) ∧
    Stele.evalBinaryOp? .ne x y = .ok (.bool (!decide (a = b))) := by
  cases t with
  | uint256 =>
    rw [ha.nat, hb.nat]
    exact equalPair (.int a) (.int b) a b (by apply Bool.eq_iff_iff.mpr; simp) rfl rfl
  | bool =>
    rcases ha.bool with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hb.bool with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
  | address =>
    obtain ⟨ea,rfl⟩ := ha.address
    obtain ⟨eb,rfl⟩ := hb.address
    have h : Ethereum.AccountAddress.ofNat a = Ethereum.AccountAddress.ofNat b ↔ a = b := by
      rw [Fin.ext_iff]
      change a % 2^160 = b % 2^160 ↔ _
      rw [Nat.mod_eq_of_lt ea, Nat.mod_eq_of_lt eb]
    exact equalPair (.address (.ofNat a)) (.address (.ofNat b)) a b
      (by apply Bool.eq_iff_iff.mpr; simp [h]) rfl rfl

private theorem le (a b : Nat) : decide (a ≤ b) = !decide (b < a) := by
  apply Bool.eq_iff_iff.mpr; simp

theorem orderValue (ha : Represents t a x) (hb : Represents t b y) (ne : t ≠ .bool) :
    Stele.evalBinaryOp? .lt x y = .ok (.bool (decide (a < b))) ∧
    Stele.evalBinaryOp? .le x y = .ok (.bool (!decide (b < a))) ∧
    Stele.evalBinaryOp? .gt x y = .ok (.bool (decide (b < a))) ∧
    Stele.evalBinaryOp? .ge x y = .ok (.bool (!decide (a < b))) := by
  cases t with
  | uint256 =>
    rw [ha.nat, hb.nat]
    change (.ok (.bool ((a : Int) < b)) : Stele.EvalResult Stele.Value) = _ ∧
          (.ok (.bool ((a : Int) ≤ b)) : Stele.EvalResult Stele.Value) = _ ∧
          (.ok (.bool ((a : Int) > b)) : Stele.EvalResult Stele.Value) = _ ∧
          (.ok (.bool ((a : Int) ≥ b)) : Stele.EvalResult Stele.Value) = _
    simp [gt_iff_lt, ge_iff_le, le]
  | bool => contradiction
  | address =>
    obtain ⟨ea,rfl⟩ := ha.address
    obtain ⟨eb,rfl⟩ := hb.address
    have a' : (Ethereum.AccountAddress.ofNat a).toNat = a := Nat.mod_eq_of_lt ea
    have b' : (Ethereum.AccountAddress.ofNat b).toNat = b := Nat.mod_eq_of_lt eb
    let x := (Ethereum.AccountAddress.ofNat a).toNat
    let y := (Ethereum.AccountAddress.ofNat b).toNat
    change (.ok (.bool (x < y)) : Stele.EvalResult Stele.Value) = _ ∧
          (.ok (.bool (x ≤ y)) : Stele.EvalResult Stele.Value) = _ ∧
          (.ok (.bool (x > y)) : Stele.EvalResult Stele.Value) = _ ∧
          (.ok (.bool (x ≥ y)) : Stele.EvalResult Stele.Value) = _
    simp only [x,y,a',b',gt_iff_lt,ge_iff_le,le]
    trivial

end SteleBridge.Elab
