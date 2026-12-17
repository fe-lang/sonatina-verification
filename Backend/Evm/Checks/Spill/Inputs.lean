import Backend.Evm.Lower.Interface

/-! # Repeated word inputs for pressure and capture checks -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Spill
open Sequent Typed Typed.Lower

abbrev W : Ty Bool := .base true

abbrev env := Input.wordsCtx true
abbrev inputs (n : Nat) (offset : Nat := 0) := Input.words true n offset

/-- Include every live input, from the top word to the deepest slot. -/
def reduceWords {P F : Ty Bool → Ty Bool → Type}
    (zero : P .one W) (plus : P (.tensor W W) W) :
    (n : Nat) → Producer ⟨Bool,P,F⟩ W (env n)
  | 0 => .const zero
  | n+1 => .prim plus (.pair .var (.left (.allRight (env n))) (reduceWords zero plus n))

end Sonatina.Checks.Spill
