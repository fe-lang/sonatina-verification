import Backend.Evm.Lower.Interface
import Sonatina.Dialects.Abort

set_option autoImplicit false

namespace Sonatina.Typed.Lower
open Sequent

/-- A clean stop in this slice must have the empty rollback payload. -/
def compileAbort {B : Type _} {R : Type _} {E : Type _} (rt : Runtime (Abort.sig B) R E)
    (empty : ∀ e data, rt.Reverts e data → data = []) : EffectCompiler rt
  | _, _, .revert, _ => some ⟨.emptyRevert empty⟩

end Sonatina.Typed.Lower
