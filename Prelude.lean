import Prelude.Iso
import Prelude.Decision
import Prelude.Indexed
import Prelude.Relation
import Prelude.Separation
import Prelude.Separation.Free
import Prelude.Separation.Pasting
import Prelude.Container

/-!
# Prelude

A constructive, zero-axiom library for polynomial interfaces. It uses Lean's native `Eq` (`=`) for
equations and erased witnesses, and provides isomorphisms, decisions, positions and environments
over lists, relations and loops in `Type`, proof-relevant separation algebras, and containers with
their computations, implementations, specifications, machines, and the frame rule of specifications
with a runtime.

The Prelude uses Lean's `Nat`, `Fin`, `List`, `Vector`, `Option`, `Except`, `Prod`, `Sum`, `Sigma`,
`Empty`, `Unit`, `Eq`, `DecidableEq`, and standard function and effect interfaces. Its additional
evidence types live in `Prelude`. `Prelude.Axiom` is a separate opt-in import.
-/
