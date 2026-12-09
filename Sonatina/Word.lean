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

end Sonatina
