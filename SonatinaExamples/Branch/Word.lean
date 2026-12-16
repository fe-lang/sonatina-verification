import Backend.Evm.Word
import Sonatina.Sequent

/-!
# A calldata word as a sequent value

A bit chooses between two copies of unit. Each tensor doubles the width,
with its more significant half on the left. The codec relates an open
input to a machine word. A load can move the whole word in one operation.
-/

set_option autoImplicit false

namespace Sonatina.Examples.Runtime

open Sonatina.Sequent

private def bits : Nat → Ty Structural.Base
  | 0 => .sum .one .one
  | d + 1 => .tensor (bits d) (bits d)

/-- Eight tensor doublings of a single bit. -/
def word : Ty Structural.Base := bits 8

private def radix : Nat → Nat
  | 0 => 2
  | d + 1 => radix d * radix d

-- If the low bit has weight w, the next block starts at weight span d w.
private def span (d w : Nat) := radix d * w

private theorem span_succ (d w : Nat) : span (d + 1) w = span d (span d w) := by
  change (radix d * radix d) * w = radix d * (radix d * w)
  induction w with
  | zero => rfl
  | succ w ih => rw [Nat.mul_succ, ih, Nat.mul_succ (radix d) w, Nat.mul_add]

/-- Remove the high bits of n and return the remaining low part unchanged. -/
private def takeBits : (d : Nat) → Nat → Nat → Val Structural.valBase (bits d) × Nat
  | 0, w, n => if n < w then ⟨Sum.inl (), n⟩ else ⟨Sum.inr (), n - w⟩
  | d + 1, w, n =>
    let hi := takeBits d (span d w) n
    let lo := takeBits d w hi.2
    ⟨(hi.1, lo.1), lo.2⟩

private def readBits : (d : Nat) → Nat → Val Structural.valBase (bits d) → Nat
  | 0, w, b => match b with | .inl _ => 0 | .inr _ => w
  | d + 1, w, p => readBits d (span d w) p.1 + readBits d w p.2

def pack (n : Nat) : Val Structural.valBase word := (takeBits 8 1 (wrap256 n)).1

def unpack (x : Val Structural.valBase word) : Nat := readBits 8 1 x

private theorem restore : (w n : Nat) → w ≤ n → w + (n - w) = n
  | 0, n, _ => Nat.zero_add n
  | _ + 1, 0, h => nomatch h
  | w + 1, n + 1, h =>
    (congrArg (Nat.succ w + ·) (Nat.succ_sub_succ n w)).trans <|
      (Nat.succ_add w (n - w)).trans (congrArg Nat.succ (restore w n (Nat.le_of_succ_le_succ h)))

private theorem read_take (d w n : Nat) (bound : n < span d w) :
    let p := takeBits d w n
    p.2 < w ∧ readBits d w p.1 + p.2 = n := by
  induction d generalizing w n with
  | zero =>
    have bound' : n < w + w := (Nat.two_mul w) ▸ (show n < 2 * w from bound)
    dsimp only [takeBits]
    split
    · exact ⟨by assumption, Nat.zero_add n⟩
    · rename_i h
      have e := restore w n (Nat.le_of_not_lt h)
      exact ⟨Nat.lt_of_add_lt_add_left (e.symm ▸ bound' : w + (n - w) < w + w), e⟩
  | succ d ih =>
    rw [span_succ] at bound
    have hi := ih (span d w) n bound
    have lo := ih w _ hi.1
    exact ⟨lo.1, (Nat.add_assoc _ _ _).trans ((congrArg (_ + ·) lo.2).trans hi.2)⟩

private theorem read_all (d n : Nat) (h : n < span d 1) :
    readBits d 1 (takeBits d 1 n).1 = n := by
  have parts := read_take d 1 n h
  have done := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ parts.1)
  exact (congrArg (readBits d 1 (takeBits d 1 n).1 + ·) done.symm).trans parts.2

theorem unpack_pack (n : Nat) : unpack (pack n) = wrap256 n :=
  read_all 8 (wrap256 n) (Nat.mod_lt n (by decide : 0 < wordMod))

end Sonatina.Examples.Runtime
