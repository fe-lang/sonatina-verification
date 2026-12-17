import Frontend.Stele.Dialect

/-! # A shared word procedure in a scalar contract

The same provider handles explicit calls from the dispatcher and from
another transition. The callee chooses its postcondition and must satisfy
it for every input, including clean stops, before it can be linked. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Frontend.Stele
open Sonatina.Sequent Prelude

abbrev Table := CallTable.{0,0,0,0,0,0,0,0,0,0} (L := L) types ops spec
def callOps : PureOp Lc V := ops

namespace Table

variable (T : Table)

def machine : Container.Machine (Eff Lc V) State Unit
  | (⟨.inl op,x⟩,s) => Stele.machine (⟨op,x⟩,s)
  | (⟨.inr op,x⟩,s) => CallTable.machine T (P := L.Pure) Stele.evidence (⟨op,x⟩,s)

def spec : Container.DepPoly ((Eff Lc V).runtime State Unit) where
  Pre
    | (⟨.inl op,x⟩,s) => Stele.spec.Pre (⟨op,x⟩,s)
    | (⟨.inr op,x⟩,s) => CallTable.spec T (P := L.Pure) |>.Pre (⟨op,x⟩,s)
  Post
    | (⟨.inl op,x⟩,s) => Stele.spec.Post (⟨op,x⟩,s)
    | (⟨.inr op,x⟩,s) => CallTable.spec T (P := L.Pure) |>.Post (⟨op,x⟩,s)

def evidence : Container.Evidence (spec T) (machine T)
  | (⟨.inl op,x⟩,s) => Stele.evidence (⟨op,x⟩,s)
  | (⟨.inr op,x⟩,s) => CallTable.evidence T (P := L.Pure) Stele.evidence (⟨op,x⟩,s)

end Table
end Frontend.Stele
