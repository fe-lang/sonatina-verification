import Prelude
import Sonatina.Semantics

/-!
# The machines of an operation semantics

The operations of a signature are an interface (`Signature.container`): a call has an operation
and its argument values, and its response has the output values. An operation semantics is a
machine of this interface in the sense of `Prelude.Container.Machine`, on the total states
(`OpSem.machine`) and on the partial states (`OpSem.partialMachine`). The runtime of the
machine is the state, and its stop is one of the two outcomes with no result (`Halt`): the stop
of the whole run, and the fault.

`Outcome α` is `Halt ⊕ α` (`Outcome.sumIso`), and the response of each machine is the outcome
of `OpSem.stepOutcome` or of `OpSem.stepPartial` across this isomorphism. A computation of
operations is a `Prelude.Container.Free` computation on the interface, and its run on a state
is `Machine.run`.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-- The interface of the operations of a signature: a call has an operation and its argument
values, and its response has the output values. -/
abbrev Signature.container {Ty Eff : Type} (S : Signature Ty Eff) (Val : Ty → Type) :
    Container.{0, 0} where
  Shape := S.Op × List (Tagged Val)
  Pos _ := List (Tagged Val)

/-- The two ends of a run with no result: a stop of the whole run, and a fault. -/
inductive Halt : Type where
  | stop
  | fault

/-- The stops that are a fault. -/
abbrev Halt.IsFault (h : Halt) : Type := h ≡ .fault

namespace Outcome

variable {α : Type}

/-- An outcome as a result or an end with no result. -/
def toSum : Outcome α → Halt ⊕ α
  | .ok a => .inr a
  | .stop => .inl .stop
  | .fault => .inl .fault

/-- The outcome of a result or of an end with no result. -/
def ofSum : Halt ⊕ α → Outcome α
  | .inr a => .ok a
  | .inl .stop => .stop
  | .inl .fault => .fault

/-- `Outcome α` is `Halt ⊕ α`. -/
def sumIso : Iso (Outcome α) (Halt ⊕ α) where
  to := toSum
  inv := ofSum
  invTo
    | .ok _ => .refl
    | .stop => .refl
    | .fault => .refl
  toInv
    | .inr _ => .refl
    | .inl .stop => .refl
    | .inl .fault => .refl

end Outcome

namespace OpSem

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
  [DecidableEq Eff]

/-- The machine of an operation semantics on total states. -/
def machine (sem : OpSem S Val Part) : Machine (S.container Val) (State Part) Halt :=
  fun a => (sem.stepOutcome a.1.1 a.1.2 a.2).toSum

/-- The machine of an operation semantics on partial states: a call on a state that does not
own a token of the operation is a fault. -/
def partialMachine (sem : OpSem S Val Part) : Machine (S.container Val) (PState Part) Halt :=
  fun a => (sem.stepPartial a.1.1 a.1.2 a.2).toSum

end OpSem

end Sonatina
