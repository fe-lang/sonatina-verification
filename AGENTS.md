# AGENTS.md

See [ARCHITECTURE.md](ARCHITECTURE.md) for the IR architecture, layer
boundaries, milestones, and explicit guardrails.

## Constructivity and verification discipline

**The compiler implementation and `Prelude` are constructive: every executable
declaration and `Prelude` definition must be computable and axiom-free.**

1. **No axioms in code or `Prelude`.** No declaration in `Prelude` and no
   compiler IR data structure, interpreter, analysis, or pass (`def` in `Type`)
   depends on an axiom or is `unsafe`, `partial`, `opaque`, or `noncomputable`.
   Thus `sorry`, `native_decide`, `funext`, `propext`, `Quot.sound`, and
   `Classical.choice` are not available in `Prelude` or compiler code.
2. **Computation in `Prelude` and data-carrying evidence.** In `Prelude` and for
   any evidence that a later construction consumes as data, evidence stays in
   `Type` and a kernel check eliminates the actual witness and closes by
   `.refl`, with arbitrary values where possible. Freedom from axioms does not
   show that evidence computes: an identity that passes through `Prop` has no
   axiom and can fail to reduce.
3. **Correctness proofs in `Prop` while designing the IR.** Semantic soundness,
   refinement, and equivalence proofs for compiler passes (`theorem` in `Prop`)
   may use standard Lean `Prop` equality (`=`) and `Prop`-valued relations
   while Layer 1–3 representations are actively iterating (still no `sorry` or
   `native_decide`). Do not block IR design milestones on `Type`-valued run
   isomorphisms or `.refl` kernel reduction of semantic proofs. Stabilized
   pass boundaries can be lifted to `Prelude`'s `DepPoly`/`FreeDep` contracts
   once their interfaces settle.

This guidance applies to our declarations, and not to the tools that make them.
Tactics, the elaborator, and scripts use Lean's library, which depends on
axioms. The matchers that Lean generates for pattern matching on an indexed
family contain eliminators of `Eq` and `HEq`.

Two guidelines for `Prelude` and compiler code:

- **Consumed evidence stays in `Type`.** Evidence that a later construction
  consumes is data. Do not put it in `Prop`, in `Nonempty`, or in an
  existential proposition, and do not use proof irrelevance in place of a
  computation. `Prop` is for semantic correctness theorems and side conditions
  that no construction eliminates into data (such as bounds and decidable
  conditions).
- **No axiom as an assumption.** Extensionality or choice that enters a
  computable declaration as a parameter, a class instance, a quotient, or an
  opaque constant has the effect of the axiom.

For `Prelude` and compiler code, a useful heuristic is to stay within the
subset of Lean that has a faithful translation to Idris2.

(Note: in the event that the human authors consider using axioms in `Prelude`,
such infrastructure is housed in `Prelude.Axiom` and is reserved solely for
their discretionary use.)

## Construction method

`Prelude` is frozen as the foundational library unless a stabilized compiler
interface genuinely requires extending it. Inspect and reuse its existing APIs
before introducing foundational polynomial/container definitions; do not
duplicate them or add renaming wrappers in compiler modules. Compiler-specific
constructions, experiments, and checks live outside `Prelude`.

## Verification

A check that exceeds Lean's default limits has a cause in a construction. Find
the cause. Never disable kernel checking or raise a resource limit for
acceptance. `python3 scripts/profile_lean.py PATH.lean` gives the elaboration
time and the kernel time of one module.
