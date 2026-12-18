import Frontend.Stele.Dialect

/-! # A shared word procedure in a scalar contract

The same provider handles explicit calls from the dispatcher and from
another transition. The callee chooses its postcondition and must satisfy
it for every input, including clean stops, before it can be linked. -/

set_option autoImplicit false
namespace Frontend.Stele
open Sonatina.Sequent Prelude

structure Table where
  calls : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := L) types ops spec
  all : calls.AdmitsAll

def callOps : PureOp Lc V := ops

namespace Table

variable (T : Table)

def provider := T.calls.total Stele.evidence T.all

def machine : Container.Machine (Eff Lc.Base Lc.Eff V) State Unit
  | (⟨.inl op,x⟩,s) => Stele.machine (⟨op,x⟩,s)
  | (⟨.inr op,x⟩,s) => T.provider.machine (⟨op,x⟩,s)

def spec : Container.DepPoly ((Eff Lc.Base Lc.Eff V).runtime State Unit) where
  Pre
    | (⟨.inl op,x⟩,s) => Stele.spec.Pre (⟨op,x⟩,s)
    | (⟨.inr op,x⟩,s) => T.calls.spec.Pre (⟨op,x⟩,s)
  Post
    | (⟨.inl op,x⟩,s) => Stele.spec.Post (⟨op,x⟩,s)
    | (⟨.inr op,x⟩,s) => T.calls.spec.Post (⟨op,x⟩,s)

def evidence : Container.Evidence (spec T) (machine T)
  | (⟨.inl op,x⟩,s) => Stele.evidence (⟨op,x⟩,s)
  | (⟨.inr op,x⟩,s) => T.provider.evidence Stele.evidence (⟨op,x⟩,s)

end Table
end Frontend.Stele
