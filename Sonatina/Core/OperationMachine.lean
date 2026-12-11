import Prelude
import Sonatina.Core.Semantics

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

universe u v w x y z

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-- The interface of the operations of a signature: a call has an operation and its argument
values, and its response has the output values. -/
abbrev Signature.container {Ty : Type u} {Eff : Type v} (S : Signature.{u, v, w} Ty Eff)
    (Val : Ty → Type x) : Container.{max u w x, max u x} where
  Shape := S.Op × List (Tagged Val)
  Pos _ := List (Tagged Val)

/-- The two ends of a run with no result: a stop of the whole run, and a fault. -/
inductive Halt : Type where
  | stop
  | fault

/-- The stops that are a fault. -/
abbrev Halt.IsFault (h : Halt) : Type := h ≡ .fault

namespace Outcome

variable {α : Type u}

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

variable {Ty : Type u} {Eff : Type v} {S : Signature.{u, v, w} Ty Eff}
  {Val : Ty → Type x} {Part : Eff → Type y} [DecidableEq Eff]

/-- The machine of an operation semantics on total states. -/
def machine (sem : OpSem S Val Part) : Machine (S.container Val) (State Part) Halt :=
  fun a => (sem.stepOutcome a.1.1 a.1.2 a.2).toSum

/-- The machine of an operation semantics on partial states: a call on a state that does not
own a token of the operation is a fault. -/
def partialMachine (sem : OpSem S Val Part) : Machine (S.container Val) (PState Part) Halt :=
  fun a => (sem.stepPartial a.1.1 a.1.2 a.2).toSum

/-- Pointwise simulation relation for multi-step `Machine.run` outcomes on partial vs total
states without requiring `funext`. -/
def RunEqTotal {α : Type z} :
    Halt ⊕ (α × PState Part) → Halt ⊕ (α × State Part) → Prop
  | .inl h₁, .inl h₂ => h₁ = h₂
  | .inl _, .inr _ => False
  | .inr _, .inl _ => False
  | .inr (a₁, p₁), .inr (a₂, s₂) => a₁ = a₂ ∧ ∀ e, p₁ e = some (s₂ e)

/-- Multi-step partial↔total simulation: running any computation `x` on `sem.partialMachine`
from any partial map pointwise equal to `PMap.total s` matches `sem.machine.run x s`
pointwise across arbitrarily many steps without `funext`. -/
theorem partialMachine_run_eq_total {α : Type z} (sem : OpSem S Val Part) :
    (x : Free (S.container Val) α) → {p : PState Part} → {s : State Part} →
      (∀ e, p e = some (s e)) →
      RunEqTotal (sem.partialMachine.run x p) (sem.machine.run x s)
  | .pure _, _, _, h => ⟨rfl, h⟩
  | .request (o, args) k, p, s, h => by
      have hstep := sem.stepPartial_eq_total o args h
      unfold Machine.run Free.thread
      change
        RunEqTotal
          ((Sum.elim
            (fun stopped => (Free.pure (.inl stopped) :
              Free ((S.container Val).runtime (PState Part) Halt) (Halt ⊕ (α × PState Part))))
            (fun next => (k next.1).thread next.2)
            (sem.stepPartial o args p).toSum).run sem.partialMachine)
          ((Sum.elim
            (fun stopped => (Free.pure (.inl stopped) :
              Free ((S.container Val).runtime (State Part) Halt) (Halt ⊕ (α × State Part))))
            (fun next => (k next.1).thread next.2)
            (sem.stepOutcome o args s).toSum).run sem.machine)
      generalize sem.stepPartial o args p = op at hstep ⊢
      generalize sem.stepOutcome o args s = os at hstep ⊢
      cases op with
      | ok rp =>
        cases rp with
        | mk outs p' =>
          cases os with
          | ok rs =>
            cases rs with
            | mk outs' s' =>
              cases hstep with
              | intro heq hmem =>
                cases heq
                exact partialMachine_run_eq_total sem (k outs) hmem
          | stop => exact hstep.elim
          | fault => exact hstep.elim
      | stop =>
        cases os with
        | ok _ => exact hstep.elim
        | stop => exact rfl
        | fault => exact hstep.elim
      | fault =>
        cases os with
        | ok _ => exact hstep.elim
        | stop => exact hstep.elim
        | fault => exact rfl

end OpSem

end Sonatina
