import Prelude
import Sonatina.VerifiedBytecode

/-!
# The contract of the runs of bytecode

The interface of the runs of bytecode (`Bytecode.RunInterface`) has one call for a run of a
typed bytecode from its start, on a state (`Bytecode.Call`). The response of a call is the
response of the bytecode: a stop, or an exit at a label of its interface with a state.

A witness of the precondition of the contract (`Bytecode.runSpec`) is a response with a run of
the bytecode from its start to it. The postcondition is the identity of the response of the
call with that response.

## References

C. B. Aberlé, "Compositional Program Verification with Polynomial Functors in Dependent Type
Theory", arXiv:2604.01303, 2026, for the contract of an interface as a dependent polynomial.
Rouvoet, Krebbers, Visser, "Intrinsically Typed Compilation with Nameless Labels", POPL 2021,
for the typed bytecode and its interface.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

namespace Bytecode

variable {L : Type} (T : Target) (stackOf : L → List T.Entry) (St E : Type)

/-- A call of a bytecode: the bytecode at its shapes and its interface, with a state. -/
structure Call where
  /-- The shape of the stack at the start. -/
  first : List T.Entry
  /-- The shape of the stack at the end. -/
  last : List T.Entry
  /-- The interface of the bytecode. -/
  intf : Intf L
  /-- The bytecode. -/
  code : Bytecode T stackOf first last intf
  /-- The state at the start. -/
  state : St

/-- The interface of the runs of bytecode from its start. -/
abbrev RunInterface : Container.{0, 0} where
  Shape := Call T stackOf St
  Pos a := Response St E a.intf

variable {T stackOf St E}

/-- The contract of the runs of bytecode: a call has a response with a run from the start of
the bytecode to it, and the response of the call is this response. -/
def runSpec (addr : L → Nat) (sem : T.Semantics St E) :
    DepPoly.{0, 0, 0, 0} (RunInterface T stackOf St E) where
  Pre a := (r : Response St E a.intf) × Bytecode.runs addr sem a.code (none, a.state) r
  Post _ pre y := y ≡ pre.1

end Bytecode

end Sonatina
