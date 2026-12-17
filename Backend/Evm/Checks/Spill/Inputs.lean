import Backend.Evm.Lower.Interface

/-! # Repeated word inputs for pressure and capture checks -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Spill
open Sequent Typed Typed.Lower

abbrev W : Ty Bool := .base true

def env : Nat → Ctx Bool
  | 0 => []
  | n+1 => W :: env n

/-- Read consecutive ABI words, with each byte offset encoded by PUSH2. -/
def inputs (n : Nat) (offset : Nat := 0) : Input (env n) :=
  match n with
  | 0 => .empty
  | m + 1 =>
    let tail := inputs m (offset + 32)
    let pushWidth : Fin 32 := ⟨1, by decide⟩
    { read := fun cd => (wrap256 (cd.word (offset % 256 ^ (pushWidth.val + 1))), tail.read cd)
      code := .before tail.code (.before (.push pushWidth offset) .calldataload)
      gas := tail.gas + (3 + 3)
      sound := by
        intro cd _ _ _ w p
        exact Runs.then (tail.sound cd)
          (Runs.then (Runs.push pushWidth offset (stack_length (tail.read cd)))
            (Runs.calldataload (stack_length (tail.read cd)))) w p }

/-- Include every live input, from the top word to the deepest slot. -/
def reduceWords {P F : Ty Bool → Ty Bool → Type}
    (zero : P .one W) (plus : P (.tensor W W) W) :
    (n : Nat) → Producer ⟨Bool,P,F⟩ W (env n)
  | 0 => .const zero
  | n+1 => .prim plus (.pair .var (.left (.allRight (env n))) (reduceWords zero plus n))

end Sonatina.Checks.Spill
