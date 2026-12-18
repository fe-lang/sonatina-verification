import Sonatina.Dialects.Word

/-! # Scalar word operations
Bounded recursion on the 256 input bits keeps the executable definitions
independent of the well-founded recursion machinery in Nat.bitwise. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Scalar

abbrev W := Fin wordMod

local instance : NeZero wordMod := ⟨by decide⟩

def ofNat (n : Nat) : W := Fin.ofNat _ n

def bitwise (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, n, m =>
    if n = 0 then if f false true then m else 0
    else if m = 0 then if f true false then n else 0
    else
      let r := bitwise f fuel (n / 2) (m / 2)
      if f (n % 2 = 1) (m % 2 = 1) then r+r+1 else r+r

def land (a b : W) : W := ofNat (bitwise Bool.and 256 a.val b.val)
def lor (a b : W) : W := ofNat (bitwise Bool.or 256 a.val b.val)
def xor (a b : W) : W := ofNat (bitwise Bool.xor 256 a.val b.val)
def lnot (a : W) : W := ofNat (wordMod - 1) - a

def shl (a b : W) : W := if a ≥ 256 then 0 else b <<< a
def shr (a b : W) : W := if a ≥ 256 then 0 else b >>> a
def complement (a : W) : W := 0 - (a + 1)
def sar (a b : W) : W :=
  if 2^255 ≤ b.val then complement (shr a (complement b)) else shr a b

def byteAt (a b : W) : W :=
  if a > 31 then 0 else land (shr (ofNat ((31 - a.val) * 8)) b) 0xff

def signextend (a b : W) : W :=
  if a.val ≤ 31 then
    let bit := shl (a * 8 + 7) 1
    if land b bit ≠ 0 then lor b (ofNat wordMod - bit)
    else land b (bit - 1)
  else b

def abs (a : W) : W := if 2^255 ≤ a.val then a * (-1) else a

theorem div_le (x d : Nat) : x / d ≤ x := by
  change Nat.div x d ≤ x
  unfold Nat.div
  split
  · rename_i hd
    have bound (fuel n : Nat) (h : n < fuel) : Nat.div.go d hd fuel n h ≤ n := by
      induction fuel generalizing n with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ fuel ih =>
        rw [Nat.div.go]
        split
        · rename_i le
          exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih _ _) (Nat.div_rec_lemma ⟨hd, le⟩))
        · exact Nat.zero_le _
    exact bound _ _ _
  · exact Nat.zero_le _

def div (a b : W) : W := ⟨a.val / b.val, Nat.lt_of_le_of_lt (div_le _ _) a.isLt⟩

def sdiv (a b : W) : W :=
  if 2^255 ≤ a.val then
    if 2^255 ≤ b.val then div (abs a) (abs b) else div (abs a) b * (-1)
  else
    if 2^255 ≤ b.val then div a (abs b) * (-1) else div a b

def sgn (a : W) : Int := if 2^255 ≤ a.val then -1 else if a == 0 then 0 else 1
def fromInt : Int → W
  | .ofNat n => ofNat n
  | .negSucc n => ofNat (wordMod - 1 - n)

def smod (a b : W) : W :=
  if b.val == 0 then 0
  else fromInt (sgn a * (if abs b == 0 then 0 else ((abs a).val % (abs b).val : Nat)))

def sltBool (a b : W) : Bool :=
  if 2^255 ≤ a.val then if 2^255 ≤ b.val then a < b else true
  else if 2^255 ≤ b.val then false else a < b

def sgtBool (a b : W) : Bool :=
  if 2^255 ≤ a.val then if 2^255 ≤ b.val then a > b else false
  else if 2^255 ≤ b.val then true else a > b

def slt (a b : W) : W := if sltBool a b then 1 else 0
def sgt (a b : W) : W := if sgtBool a b then 1 else 0

/-- Modular square-and-multiply. Each step processes one exponent bit. -/
def powAux : Nat → W → W → Nat → W
  | 0, a, _, _ => a
  | fuel+1, a, c, n =>
    if n = 0 then a
    else if n % 2 == 1 then powAux fuel (a*c) (c*c) (n/2)
    else powAux fuel a (c*c) (n/2)

def exp (a b : W) : W := powAux 256 1 a b.val

end Sonatina.Scalar
