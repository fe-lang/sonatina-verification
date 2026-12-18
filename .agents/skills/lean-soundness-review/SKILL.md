---
name: lean-soundness-review
description: >-
  Read-only Lean 4 soundness review for sonatina-verification. Use for
  pre-commit reviews of verification, compiler or gate changes and for
  statement-only milestone audits of exported specifications, contextual
  equivalence, framing and source-to-target claims.
---

# Lean soundness review

## Establish scope and coverage

Read [ROADMAP.md](../../../ROADMAP.md) for checked results and
[ARCHITECTURE.md](../../../ARCHITECTURE.md) for intended contracts. Keep planned
work separate. Leave source and index untouched.

- Record the base, reviewed revision and relevant working changes
  (`git status --short --untracked-files=all`). For a diff, include staged,
  unstaged and untracked files in scope. Follow changed definitions to affected
  exports and callers. For a milestone, trace the whole claimed result across
  module boundaries, including unchanged code.
- Inspect changes to the verification path before running it. Compare the
  libraries, roots and checks against the base and intended scope. Trace
  `lakefile.toml`, imports, toolchain and dependency pins, [local verification](../../../scripts/verify.py),
  [axiom checks](../../../scripts/check_axioms.lean) and [CI](../../../.github/workflows/lean_action_ci.yml)
  for weakened flags, axiom ceilings, import walls, doc-link checks or coverage.
  Removing a library can drop it from both axiom checks and replay. Check what
  the reachable tests exercise.
- Run `python3 scripts/verify.py` from the repo root. Record failed or skipped
  stages and continue independent source review. Recheck the inputs before
  reporting. If they changed, rerun or qualify the result by snapshot.

## Read the contract before the proof

Start without proof bodies or docstrings. Inspect both `Prop` theorems and
proof-relevant witnesses expressed as `def` in `Type`. Use `#check @name` to
expose implicit arguments and instances. **Unfold specifications** through
aliases, equations, fields and constructors. For example, the return branch of
[`Container.Framed`](../../../Prelude/Container/Frame.lean) reveals which frame must
survive. Its signature alone leaves that open.

1. State what each export guarantees, for which inputs, under whose assumptions,
   with what quantifier order (e.g. provider-dependent proofs vs. link-time
   choices) and in which direction. Identify the observer, exits, failure and
   termination behavior. Distinguish an equation from a one-way refinement.
2. Check for empty test families, impossible or circular premises, tautologies
   and unconstrained outcomes. For each critical claim, find an admitted example
   and challenge it with a distinguishing input or weakened premise. Prefer
   a checked counterexample or refutation. A failed proof attempt proves neither.
3. Instantiate the exports as a caller without unfolding their proofs. Derive
   each premise from available evidence and obtain the claimed observation for
   the actual selected or compiled program, not merely an already-certified
   intermediate term. Track inputs, rewrite certificates, witnesses and budgets
   across boundaries. Identify any missing implication or assumption supplied
   by the caller.

Use existing checks or isolated probes with up-to-date imports via
`lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --stdin`.

## Apply the relevant checks

- **Compiler generality, kernel replay and proof hygiene**
  - Trace each feature through the generic compiler, [`compile_refines`](../../../SteleBridge/Compiler.lean),
    [`compileContract_refines`](../../../SteleBridgeAuto/Deploy.lean) and the unified
    [`FullStateRel`](../../../EvmBridge/FullStep.lean). Flag per-contract templates, shape
    matchers, concrete-PC stepping and restricted bridge sidecars.
  - For new `decide +kernel` checks, certificates or partitions, run
    `lake env lean --run scripts/check_axioms.lean --profile --replay-only`.
    Compare the top 15 declaration times and worker peak RSS with the
    [replay baseline](../../../docs/notes/kernel-replay.md). Isolate heavy suites in leaf bridge partitions when RSS climbs.
  - Check for duplicate lowering. Combine permission modes in one pass
    ([`Static.target`](../../../SteleBridge/Static.lean)) and reuse checked runtimes
    ([`Template.Ready`](../../../SteleBridge/Relocation.lean), [`Creation.buildWith_eq`](../../../SteleBridgeAuto/Constructor/Build.lean)).
    Group closed probes to share reductions, prefer linear cursors
    ([`Machine.run_succ`](../../../Backend/Evm/EvmMachine.lean)), and verify fast evaluators by
    conversion against the pinned oracle ([`Selector.check`](../../../SteleBridge/Keccak.lean)).
    Reject `native_decide` and [bundle ten or more related hypotheses](../../../AGENTS.md#boundaries) in named structures.
- **Contexts and control.** For substitution, check that each outer test maps
  to one inner test preserving observations for every occupant of the hole.
  Compare [`Hole.swapped`](../../../Sonatina/Checks/Hole.lean) with
  [`Hole.firstDistinguishes`](../../../Sonatina/Checks/Hole.lean). Check
  whether an early exit exposes a write before its overwrite
  ([`Branch.earlyExit`](../../../Sonatina/Checks/PrivateWrite.lean)). For feedback,
  check re-entry invariants, public events and silent divergence.
- **Frames.** Follow the precondition's split through each exit and across
  intermediate calls. Test a nonempty frame and verify both recomposition with
  that exact frame on return and exclusion of unauthorized reads or temporary
  mutations inside primitives and lowered calls. Check what survives a stop.
  For paired runs, also derive agreement under the observer. Check foundational
  laws against the primary sources listed in
  [CITATIONS.md](../../../CITATIONS.md#sources-for-the-proposal).
- **Erasure and operational bounds.** Trace the verified function to its
  executable caller. Verify that erased proofs live in `Prop` and that live
  `Type` witnesses or dead indices do not survive into runtime calls where
  erasure is claimed; inspect call sites with
  `set_option trace.Compiler.saveMono true` and, when needed,
  `trace.Compiler.saveImpure` in a scratch probe. For claimed stack, depth or
  termination bounds, exercise the executable entry point at scale.
- **EVM.** Distinguish model results from claims about the [pinned semantics](../../../CITATIONS.md).
  Check entry preconditions (stack height, memory, valid jump targets),
  arithmetic, layout, permissions, rollback and observable gas effects.
  EquiVM's `runtimeRefinementFor.outOfGas` accepts `OutOfGass` without a source
  result. For adequate-gas claims, exhibit a representable sufficient budget
  for both runs and exclude that branch. Separately, EVMLean's `X` excludes
  `OutOfFuel` when fuel exceeds available gas.

## Report

Lead with confirmed defects by severity, each with `file:line`, the violated
claim and a witness or derivation. Separate open design decisions and trusted
assumptions. Give the scope, gate results, probes and gaps even with no findings.
State whether the evidence supports the scoped claim, refutes it or leaves it
unresolved.
