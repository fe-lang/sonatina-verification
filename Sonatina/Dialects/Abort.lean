import Sonatina.Sequent
import Prelude.Container.Frame

/-! # Clean termination without a continuation

The provider chooses the distinguished stop. Its contract identifies the
exact stop, so a fault cannot discharge a clean rollback obligation. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Sequent
open Prelude Prelude.Container

universe s v r e b q

inductive Abort {Base : Type s} : Ty Base → Ty Base → Type where
  | revert : Abort .one .zero

namespace Abort

abbrev sig (Base : Type s) : Sig := ⟨Base, fun _ _ => Empty, Abort⟩

variable {Base : Type s} {V : Base → Type v} {R : Type r} {E : Type e} (stop : E)

def machine : Container.Machine (Eff (sig Base) V) R E := fun _ => .inl stop

def spec : DepPoly.{_,_,q,q} ((Eff (sig Base) V).runtime R E) where
  Pre _ := PUnit
  Post _ _ out := ULift (PLift (out = .inl stop))

def evidence : Evidence (spec (V := V) (R := R) stop) (machine stop) :=
  fun _ _ => ⟨⟨rfl⟩⟩

def localMachine [PRSA R] (Bad : E → Type b) :
    (machine (V := V) (R := R) stop).Local Bad :=
  fun _ _ => .inr ⟨⟨rfl⟩⟩

end Abort
end Sonatina.Sequent
