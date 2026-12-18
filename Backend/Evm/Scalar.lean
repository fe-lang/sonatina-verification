import Backend.Evm.Word
import Sonatina.Dialects.Scalar

/-! Variable EXP charge by the byte length of the normalized exponent. -/

set_option autoImplicit false

namespace Sonatina.Scalar

def expGas (b : Nat) : Nat :=
  if wrap256 b = 0 then 10 else 10 + 50 * (1 + Nat.log2 (wrap256 b) / 8)

end Sonatina.Scalar
