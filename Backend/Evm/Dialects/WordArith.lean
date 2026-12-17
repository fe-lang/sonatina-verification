import Backend.Evm.Lower.Interface
import Sonatina.Dialects.WordArith

/-! # EVM interpretation of the modular word slice -/

set_option autoImplicit false
set_option genInjectivity false

universe s

namespace Sonatina.Typed.Lower
open Sequent

variable {Base : Type s}

private theorem comparison {n m g : Nat} {f : Closed n m} {cd : CallData} {s t : List Nat}
    (P : Prop) [Decidable P] (run : Runs f cd s ((if P then 1 else 0) :: t) g) :
    Runs f cd s (enc (WordArith.Bit (Base := Base)) (if P then .inr () else .inl ()) ++ t) g := by
  by_cases test : P
  · rw [if_pos test] at run ⊢
    exact run
  · rw [if_neg test] at run ⊢
    exact run

private theorem prevWord (x : Nat) :
    WordArith.prev x = wrap256 (wordMod + wrap256 x - 1) := by
  have bound : wrap256 x < wordMod := Nat.mod_lt _ (by decide : 0 < wordMod)
  unfold WordArith.prev
  generalize wrap256 x = n at *
  cases n with
  | zero => rfl
  | succ n =>
    have dec := wrap256_pred bound
    rw [wrap256_of_lt bound] at dec
    exact dec.symm

/-- Binary operands follow the stack order of the pair. The constant symbols
use PUSH0 and PUSH1, while an arbitrary literal occupies a full word. -/
def compileWord (w : Base) :
    PureCompiler (L := WordArith.sig w) (WordArith.nat (V := V) (w := w) rfl)
  | _, _, .zero, _ => some ⟨.push0,2,fun _ _ _ hs => Runs.push0 hs⟩
  | _, _, .one, _ => some ⟨.push ⟨0, by decide⟩ 1,3,fun _ _ _ hs => Runs.push ⟨0, by decide⟩ 1 hs⟩
  | _, _, .literal n, _ => some ⟨.push ⟨31, by decide⟩ n,3,by
      intro cd x s hs
      change Runs _ cd s (wrap256 n :: s) _
      rw [(readBE_word n).symm, readBE_beBytes]
      exact Runs.push ⟨31, by decide⟩ n hs⟩
  | _, _, .add, _ => some ⟨.add,3,fun _ x _ hs => Runs.add (x := x.1) (y := x.2) hs⟩
  | _, _, .mul, _ => some ⟨.mul,5,fun _ x _ hs => Runs.mul (x := x.1) (y := x.2) hs⟩
  | _, _, .sub, _ => some ⟨.sub,3,fun _ x _ hs => Runs.sub (x := x.1) (y := x.2) hs⟩
  | _, _, .div, _ => some ⟨.plain .div,5,by
      rintro cd ⟨x,y⟩ s rfl
      exact Runs.plain .div (h := s.length) rfl rfl rfl⟩
  | _, _, .mod, _ => some ⟨.plain .mod,5,by
      rintro cd ⟨x,y⟩ s rfl
      exact Runs.plain .mod (h := s.length) rfl rfl rfl⟩
  | _, _, .lt, _ => some ⟨.plain .lt,3,by
      rintro cd ⟨x,y⟩ s rfl
      apply comparison (Base := Base) (wrap256 x < wrap256 y)
      exact Runs.plain .lt (h := s.length) rfl rfl rfl⟩
  | _, _, .gt, _ => some ⟨.plain .gt,3,by
      rintro cd ⟨x,y⟩ s rfl
      apply comparison (Base := Base) (wrap256 y < wrap256 x)
      exact Runs.plain .gt (h := s.length) rfl rfl rfl⟩
  | _, _, .eq, _ => some ⟨.plain .eq,3,by
      rintro cd ⟨x,y⟩ s rfl
      apply comparison (Base := Base) (wrap256 x = wrap256 y)
      exact Runs.plain .eq (h := s.length) rfl rfl rfl⟩
  | _, _, .iszero, _ => some ⟨.iszero,3,by
      intro cd x s hs
      apply comparison (Base := Base) (wrap256 x = 0)
      exact Runs.iszero (x := x) hs⟩
  | _, _, .pred, _ => some ⟨predWord,9,by
      intro cd x s hs
      change Runs _ cd (x :: s) (WordArith.prev x :: s) 9
      rw [prevWord]
      exact Runs.predWord (x := x) hs⟩

end Sonatina.Typed.Lower
