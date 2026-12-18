# AGENTS.md

Lean 4.29 verified compiler workspace. Read [ROADMAP.md](ROADMAP.md) first for checked results and open questions. Follow the [core design brief](CHARTER.md#core-design-brief) for design decisions. [ARCHITECTURE.md](ARCHITECTURE.md) connects the [sequent language](docs/architecture/sequents.md) to its [verification obligations](docs/architecture/verification.md).

## Boundaries

- `Prelude` is a general-purpose, `Init`-only library with nothing compiler- or EVM-specific; domain code belongs in `Sonatina.*`, `Backend.*`, `Frontend.*`, `EvmBridge.*`, and `SteleBridge.*`.
- `Prelude` is axiom-free in both `Type` and `Prop`. The isolated opt-in module [Prelude.Axiom](Prelude/Axiom.lean) and its dedicated test may use `Quot.sound`.
- `Sonatina`, `Backend` and `SonatinaExamples` stay computable and axiom-free in `Type`. Use constructive `Prop` for equations, forded structure fields and erased proofs. Prefer native `Eq` (`=`) without axioms. [The checker](scripts/check_axioms.lean) permits at most `propext` and `Quot.sound` in these propositions. Keep proof-relevant witnesses in `Type`, using `PLift`/`ULift` only at `Type`-indexed slots such as `DepPoly` or `PRSA`.
- Keep `Sonatina` independent of `Backend`. Compiler and check modules may reach only registered workspace dependencies and the toolchain’s `Init`. Only `EvmBridge` and `SteleBridge` may import external packages or use `noncomputable` or classical `Prop`. Only `SteleBridge` may import EquiVM. Bridge propositions and explicitly noncomputable definitions may also depend on `Classical.choice`.
- [Lake](lakefile.toml) sets `genInjectivity = false` globally. Use `set_option backward.match.sparseCases false in` locally when sparse case compilation would introduce axiom dependencies in generated equational helpers.
- Bundle related compilation and frame invariants into named structures when theorem signatures would otherwise thread ten or more separate hypotheses.
- Keep reusable APIs universe-polymorphic. Give independent data and evidence independent levels. Document any required coupling and [test clients at different levels](Sonatina/Checks/Universes.lean). Concrete examples may use small types.
- Apply the [charter's design questions](CHARTER.md#develop-the-theory-and-the-compiler-together) before adding to `Sonatina.Core`. Keep fixtures in `Sonatina.Checks` and executable examples in `SonatinaExamples`.
- Keep `Sonatina.Core` and `Backend.Evm` free of test imports. Register checks through a separate root in [lakefile.toml](lakefile.toml) or import them from an existing check root.
- The source-text `set_option` and flag scan is a lint. The compiled `.olean` audit covers the full workspace. Kernel replay checks the core against toolchain `Init`, then each external bridge in a separate process. See [scripts/verify.py](scripts/verify.py) and [scripts/check_axioms.lean](scripts/check_axioms.lean).

## Commands

- Worktrees: `scripts/wt.sh new <slug>` symlinks `.lake/packages` as a shared read-only cache; run `lake update` only in the primary checkout.
- Verification:
  ```sh
  python3 scripts/verify.py --fast             # git hygiene, lakefile, doc-link, elaborator-flag checks (<2s)
  python3 scripts/verify.py --file PATH.lean   # fast checks + single-file check with repo flags
  python3 scripts/verify.py                    # build, audit, kernel replay, stack probes and bytecode sweeps
  lake env lean --run scripts/check_axioms.lean --profile --replay-only  # module times, top 15 declarations and peak RSS per partition
  ```

## Git & Docs

- Never commit on `main` or push unless asked.
- Give each contract one home in the architecture. Group chapters by the question a compiler client needs answered. Link to definitions from other chapters, the README and skills. When extracting a chapter, preserve inbound links and leave a short pointer at the original heading.
- Keep a specification's scope, construction, laws, distinguishing example and unresolved obligations together. Distinguish cited results, proposed definitions and checked claims. Link checked claims by file and Lean declaration name (fully qualified or a unique suffix) (e.g. ``[`DeclName`](Path/To/File.lean)``) without `#L<n>` line fragments, and state their assumptions; [scripts/verify.py](scripts/verify.py) and [scripts/check_axioms.lean](scripts/check_axioms.lean) verify local links and declaration names mechanically.
- Use [ROADMAP.md](ROADMAP.md) for implementation status and acceptance tests. Keep exploratory notes in `docs/notes/` keyed by the question under investigation. Record assumptions, alternatives, counterexamples and what would settle the question. When adopting a conclusion, put the contract in its owning chapter and leave only independent evidence or a link in the note.
- Verify foundational claims against the primary sources and checked results against the types of the linked Lean declarations. Cite papers by author, title, venue and year with a precise section or figure. Keep edition information and provenance in [CITATIONS.md](CITATIONS.md). Local PDFs in `resources/` are gitignored.
