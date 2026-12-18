import SteleBridge.Selectors
import Reasoning.Memory

/-! # Constructor-local namespace

Immutable bindings occupy a separate namespace, prefixed by ASCII '#'.
The executable encoder proves validity directly from the UTF-8 payload
so the generic compiler remains axiom-free in Type.
-/
set_option autoImplicit false

namespace SteleBridge

private theorem bytes (l : List UInt8) (b : ByteArray) :
    (List.toByteArray.loop l b).data.toList = b.data.toList ++ l := by
  induction l generalizing b with
  | nil =>
    change b.data.toList = b.data.toList ++ []
    generalize b.data.toList = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg (x :: ·) ih
  | cons x xs ih =>
    rw [List.toByteArray.loop, ih]
    change (b.data.push x).toList ++ xs = _
    have push (bs : Array UInt8) : (bs.push x).toList = bs.toList ++ [x] := by
      change bs.toList.concat x = _
      generalize bs.toList = zs
      induction zs with
      | nil => rfl
      | cons z zs ih => exact congrArg (z :: ·) ih
    rw [push]
    generalize b.data.toList = ys
    induction ys with
    | nil => rfl
    | cons y ys ih => exact congrArg (y :: ·) ih
def privateName (s : String) := String.ofByteArray ((35 :: s.toByteArray.data.toList).toByteArray) (by
  obtain ⟨l,hl⟩ := s.isValidUTF8
  exact ⟨'#' :: l, by rw [hl]; unfold List.utf8Encode List.toByteArray; rw [bytes]; rfl⟩)
theorem privateName_eq (s : String) : privateName s = "#" ++ s := by
  apply String.toByteArray_inj.mp
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [privateName]; rfl

def secret (s : String) : Bool := s.toByteArray.data[0]? == some 35

theorem secret_private (s : String) : secret (privateName s) = true := by
  simp [secret, privateName]

end SteleBridge
