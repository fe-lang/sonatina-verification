import Lean.Elab.Tactic
import Prelude.Identity

/-!
# Tactics for a comparison by the kernel

A check of evidence compares two terms. The elaborator compares them with its own reduction,
which does not compute the arithmetic of natural numbers on a term with free variables and
which unfolds a long chain of definitions in more steps than the kernel. The two tactics give
the term to the kernel with no comparison by the elaborator, so the kernel is the one that
compares, in its default limits.

* `kernel_rfl` closes a goal `a ≡ b` with `Identity.refl`, and a goal `a = b` with `Eq.refl`.
* `kernel_exact t` closes the goal with the term `t`.
-/

namespace Sonatina

open Lean Elab Tactic Meta

/-- `kernel_rfl` closes a goal `a ≡ b` with the term `Identity.refl`, and a goal `a = b` with
the term `Eq.refl a`. The kernel compares `a` and `b`. -/
elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  match_expr type with
  | Prelude.Identity α a _ =>
    goal.assign (← mkAppOptM ``Prelude.Identity.refl #[some α, some a])
  | Eq _ a _ => goal.assign (← mkEqRefl a)
  | _ => throwError "kernel_rfl: the goal is not an identity and not an equality"

/-- `kernel_exact t` closes the goal with the term `t`. The kernel compares the type of `t` and
the goal. -/
elab "kernel_exact " t:term : tactic => do
  let goal ← getMainGoal
  let e ← Term.withSynthesize (Term.elabTerm t none)
  goal.assign (← instantiateMVars e)

end Sonatina
