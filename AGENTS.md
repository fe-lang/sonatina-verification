# AGENTS.md

Read these first before editing:
- [HANDOFF.md](HANDOFF.md) — current checkpoint, locked-in design choices, and active M5 work queue.
- [ARCHITECTURE.md](ARCHITECTURE.md) — 3-layer IR architecture, formalisms, milestones, and guardrails.
- [docs/API.md](docs/API.md) — `Prelude` API index (`Identity`, `PRSA`, `Container`, `DepPoly`, `FreeDep`, `ImplDep.trans`, `Frame`, `Loop`).
- [README.md](README.md) — compact layer-grouped module map (details live in each module's header docstring).

## Constructivity and verification discipline

**`Prelude` and the compiler implementation are constructive: every `Prelude` declaration and every executable compiler definition (`def` in `Type`) must be computable and axiom-free.**

1. **No axioms in `Prelude` or compiler code.** No declaration in `Prelude` (outside `Prelude.Axiom`), and no IR data structure, interpreter, analysis, lowering pass, or `Type`-valued verification in `Sonatina`/`Frontend`, may depend on any axiom or use `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `opaque`, or `noncomputable`. Thus `funext`, `propext`, `Quot.sound`, and `Classical.choice` are unavailable in `Prelude` and constructive compiler code.
2. **Evidence consumed as data stays in `Type` and computes.** In `Prelude` and for data-carrying evidence (such as `PRSA`, `Frame`, `VerifiedBytecode`, `VerifiedOp`, `Chain.toChain`, `VerifiedImpl`), evidence lives in `Type` and a kernel check must eliminate the actual witness and close by `.refl` (with `set_option smartUnfolding false`, on arbitrary symbolic values where possible). Freedom from axioms alone does not show computation: an identity routed through `Prop` has no axiom and can fail to reduce.
3. **Do not fake `Type`-valued boundaries by wrapping `Prop` proofs.** Never wrap `Prop` theorems in `PLift` or subtypes inside `VerifiedImpl` / `ImplDep` contracts — that drags `[propext, Classical.choice, Quot.sound]` into the contract. Only the outer `EvmBridge` / `EquiVM` boundary (and explicitly scoped `Prop` adequacy theorems such as `closed_adequate`) belong in `Prop`, still with zero `sorry` or `native_decide`.
4. **No axiom as an assumption.** Extensionality or choice entering a computable declaration as a parameter, typeclass instance, quotient, or opaque constant has the effect of the axiom. Stay within the Idris2-translatable subset of Lean for `Prelude` and compiler code. (`Prelude.Axiom` is reserved solely for human authors.)

This discipline applies to our declarations, not to tactics, the elaborator, or scripts (e.g., `Sonatina.KernelCompare` uses `Lean.Elab.Tactic`).

## Library boundaries

- **`Prelude`** — imports Lean `Init` only. Already contains `Prelude.Separation` (`PRSA`) and `Prelude.Container.Frame`. Do not extend `Prelude` further without explicit user approval; inspect [docs/API.md](docs/API.md) and reuse existing APIs directly instead of duplicating or wrapping them in `Sonatina/`.
- **`Sonatina`** — imports `Prelude` and `Sonatina.*` only (plus `Lean.Elab.Tactic` in `Sonatina.KernelCompare`). **Never** import `Mathlib`, `EquiVM`, `EVMLean`, `Frontend`, or `EvmBridge`.
- **`Frontend`** — imports `Sonatina` and `EquiVM` (`Stele.*`). Executable translation must remain zero-axiom.
- **`EvmBridge`** — imports `Sonatina`, `Frontend`, `EVMLean`/`EquiVM`, and `Mathlib` for outer `Prop` theorems only.

## Lean 4 constructivity and performance playbook

Hard-won pitfalls from M1–M5 — follow these proactively:

- **Module boilerplate & audits:** Put `set_option autoImplicit false` in every module. Every new module must be reachable from its library root and have `#guard_msgs in #print axioms ...` guards in its `Checks/` module.
- **Preventing `propext` / `Quot.sound` leaks in executable `def`s:**
  - Avoid catch-all pattern-match arms in axiom-free code, or set `set_option backward.match.sparseCases false` (especially when matching on `EquiVM` ASTs in `Frontend`).
  - Never write `2 ^ 256` in modules that import Mathlib (`Frontend`/`EvmBridge`); Mathlib's `Monoid.toPow` drags in `propext`. Import `Sonatina.Word` instead.
  - Never use `simp`, `omega`, or core `Nat.div`/`Nat.mod` lemmas inside `Type`-valued constructions; use `Prelude.Identity`, structural recursion, and small local axiom-free lemmas (see `Sonatina.EvmPushWord`).
- **Preventing elaborator, codegen, and memory blowups:**
  - Mark search and typed-form definitions `@[irreducible]` (e.g., `Fragment.Found`, `FoundP`, `typedForm`) so Lean's elaborator does not unfold them into multi-GB blowups. Unlike `opaque`, the kernel still unfolds `@[irreducible]` completely.
  - Use `set_option smartUnfolding false` for `.refl` witness-elimination checks. For long chains where the elaborator hits recursion depth while the kernel checks in `< 0.5 s`, use `kernel_rfl` / `kernel_exact` from `Sonatina.KernelCompare` — never raise `maxHeartbeats` or `maxRecDepth` or disable kernel checking.
  - Do not elaborate a `PRSA.Sep` type directly over a heap coming from a searched run; pass run evidence whole to an identity-returning projection (`Heap.frameCell`, `Heap.starCell`).
  - Build code and verification together (`VerifiedBytecode` / `VerifiedPoint`) rather than verifying a separately computed chain (which can stall code generation).
  - Compose `IStar` chains with `IStar.cons'` (single point on left), `IStar.append` (fragment joins), and `Links.find` (whole listings) to avoid left-nested `Comp.assoc` re-association blowups.
  - Use Lean's `DecidableEq Nat` (not unary `Prelude.DecEq Nat`) on 256-bit EVM storage keys (`PMap.set`).

## Verification and workflow

Run both checks before reporting a step complete:

```sh
python3 scripts/audit.py                   # <1s: bans, import boundaries, orphans, autoImplicit
python3 scripts/guarded_build.py           # memory- & timeout-guarded lake build (default -j 3, 3.5 GB)
python3 scripts/profile_lean.py PATH.lean  # single-module elaboration vs kernel timing + peak RSS
```

- **Probe risky `Type`-level designs in scratch first** (with zero-axiom checks, negative tests, and wall/RSS measurements) before editing library modules.
- **Find root causes of slow checks.** A check exceeding Lean's default limits has a cause in a construction; never raise limits or disable kernel checking.
- **Edit and git hygiene:** Prefer targeted file edits over bulk scripts on tracked files. Never commit `.DS_Store` or `resources/`. Do not push to a remote unless asked.
