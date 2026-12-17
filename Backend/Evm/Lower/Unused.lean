import Backend.Evm.Lower.Interface
import Sonatina.Sequent.Unused

set_option autoImplicit false

namespace Sonatina.Typed.Lower
open Sonatina.Sequent

/-- Specialize the source exit check to the runtime used by the EVM compiler. -/
abbrev noHead {L : Sig} {R : Type _} {E : Type _} (rt : Runtime L R E) (ops : PureOp L V)
    {A : Ty L.Base} {D Γ : Ctx L.Base} (d : Command L (A :: D) Γ) :=
  Sequent.noHead rt.machine ops d

end Sonatina.Typed.Lower
