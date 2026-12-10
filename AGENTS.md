# AGENTS.md

Read these first before editing:
- [AUDIT.md](AUDIT.md) — **ACTIVE REMEDIATION GATE** (M7+ is frozen until Stages `A0`–`A5` clear across code and docs and the 5-agent `audit-battery` skill in [.agents/skills/audit-battery/SKILL.md](.agents/skills/audit-battery/SKILL.md) / `.agents/agents/audit-*.md` passes with 0 P0 / 0 unresolved P1).
- [HANDOFF.md](HANDOFF.md) — current checkpoint, locked-in design choices, and active work queue.
- [ARCHITECTURE.md](ARCHITECTURE.md) — 3-layer IR architecture, dual-axis dependent separation logic, library boundaries, and guardrails.
- [docs/roadmap.md](docs/roadmap.md) — milestone status (`M1`–`M6` complete, `M7` active) and post-M7 programme (`M8`–`M12`).
- [docs/API.md](docs/API.md) — `Prelude` API index (`Identity`, `PRSA`, `Container`, `DepPoly`, `FreeDep`, `ImplDep.trans`, `Frame`, `Loop`).
- [README.md](README.md) — compact layer-grouped module map (details live in each module's header docstring).

## Constructivity and verification discipline

**`Prelude` and the compiler implementation are constructive: every `Prelude` declaration and every executable compiler definition (`def` in `Type`) must be computable and axiom-free.**

1. **No axioms in `Prelude` or compiler code.** No declaration in `Prelude` (outside `Prelude.Axiom`), and no IR data structure, interpreter, analysis, lowering pass, or `Type`-valued verification in `Sonatina`/`Frontend`, may depend on any axiom or use `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `partial`, `opaque`, or `noncomputable`. Thus `funext`, `propext`, `Quot.sound`, and `Classical.choice` are unavailable in `Prelude` and constructive compiler code.
2. **Evidence consumed as data stays in `Type` and computes.** In `Prelude` and for data-carrying evidence (such as `PRSA`, `Frame`, `VerifiedBytecode`, `VerifiedOp`, `Chain.toChain`, `VerifiedImpl`), evidence lives in `Type` and a kernel check must eliminate the actual witness and close by `.refl` (with `set_option smartUnfolding false`, on arbitrary symbolic values where possible). Freedom from axioms alone does not show computation: an identity routed through `Prop` has no axiom and can fail to reduce.
3. **Do not fake `Type`-valued boundaries or splice `Prop` passes into the compiler.** Never wrap `Prop` theorems in `PLift` or subtypes inside `VerifiedImpl` / `ImplDep` contracts — that drags `[propext, Classical.choice, Quot.sound]` into the contract. Internal compiler passes enter the pipeline as zero-axiom `Type`-valued `VerifiedImpl` or `VerifiedBytecode` transforms (separating untrusted search heuristics from zero-axiom constructive validators). Only outer target/frontend adequacy bridges (`EvmBridge`, `closed_adequate`, external `EquiVM` semantics) belong in `Prop`, with zero `sorry`, `native_decide`, or `Lean.ofReduceBool`.
4. **No axiom as an assumption.** Extensionality or choice entering a computable declaration as a parameter, typeclass instance, quotient, or opaque constant has the effect of the axiom. Stay within the Idris2-translatable subset of Lean for `Prelude` and compiler code. (`Prelude.Axiom` is reserved solely for human authors.)

This discipline applies to our declarations, not to tactics, the elaborator, or scripts (e.g., `Sonatina.KernelCompare` uses `Lean.Elab.Tactic`).

## Library boundaries

- **`Prelude`** — imports Lean `Init` only. Already contains `Prelude.Separation` (`PRSA`) and `Prelude.Container.Frame`. Do not extend `Prelude` further without explicit user approval; inspect [docs/API.md](docs/API.md) and reuse existing APIs directly instead of duplicating or wrapping them in `Sonatina/`.
- **`Sonatina`** — imports `Prelude` and `Sonatina.*` only (plus `Lean.Elab.Tactic` in `Sonatina.KernelCompare`). **Never** import `Mathlib`, `EquiVM`, `EVMLean`, `Frontend`, or `EvmBridge`.
- **`Frontend`** — imports `Sonatina` and `EquiVM` (`Stele.*`). Executable translation must remain zero-axiom.
- **`EvmBridge`** — imports `Sonatina`, `Frontend`, `EVMLean`/`EquiVM`, and `Mathlib` for outer `Prop` theorems only.

## Lean 4 constructivity and performance playbook

Lean 4 pitfalls — follow these proactively:

- **Module boilerplate & audits:** Put `set_option autoImplicit false` in every module. Every new module must be reachable from its library root and have `#guard_msgs in #print axioms ...` guards in its `Checks/` module. `scripts/audit.py` rejects a `#print axioms` with no `#guard_msgs in` and a module that no check module imports. Its bans on `axiom`, `unsafe`, `partial`, `opaque`, and `noncomputable` match the word at the start of a line outside comments and strings.
- **Preventing `propext` / `Quot.sound` / `Lean.ofReduceBool` leaks:**
  - Avoid catch-all pattern-match arms in axiom-free code, or set `set_option backward.match.sparseCases false` (especially when matching on `EquiVM` ASTs in `Frontend`).
  - Never write `2 ^ 256` in modules that import Mathlib (`Frontend`/`EvmBridge`); Mathlib's `Monoid.toPow` drags in `propext`. Import `Sonatina.Word` instead.
  - Never use `simp`, `omega`, or core `Nat.div`/`Nat.mod` lemmas inside `Type`-valued constructions; use `Prelude.Identity`, structural recursion, `Sonatina.ListNat` (shared axiom-free list/`Nat`/`Nodup`/`Elem` lemmas), and small local axiom-free lemmas (see `Sonatina.EvmPushWord`).
  - In `EvmBridge`, check `#print axioms` so external `EquiVM` lemmas proved with `native_decide` (e.g., `Reasoning.Memory.zero_toByteArray_eq_zeroes32`) never leak `Lean.ofReduceBool`. Note also that `ByteArray.zeroes` is globally `@[irreducible]` in `EquiVM`; rewrite via `ByteArray_zeroes_size` and `byteArray_zeroes_toList`.
  - `xs[i]?` in a statement, string concatenation, and `s!"…"` give `propext`. Use `Sonatina.nth?`, and give an error as data (an inductive type of reasons).
  - A recursion that Lean does not accept as structural compiles to well-founded recursion: the function is `@[irreducible]`, depends on `propext` and `Quot.sound`, and its `.refl` checks fail with no build error. The two causes met so far: a recursion through a list of a nested inductive type (write a `mutual` pair, one function on the element and one on the list), and an index that Lean promotes to a parameter passed after the colon (bind it before the colon). `#print` shows `_unary`; `termination_by structural x => x` gives the reason.
  - Core lemmas with `propext` (Lean 4.29): `List.append_assoc`, `List.append_nil`, `List.length_append`, `List.length_map`, `List.map_append`, `List.mem_cons`, `List.mem_append`, `List.nodup_cons`, `Nat.succ_ne_zero`, `Nat.add_sub_cancel`, `Nat.sub_add_cancel`, `Nat.add_mul`, `Nat.pow_one`, `Nat.pow_mul`, `Nat.mod_eq_of_lt`, `Nat.div_add_mod`, `Bool.and_eq_true`; with `Quot.sound` also: `List.all_eq_true`, `List.mem_map`, `List.nodup_append`, `List.mapM_cons`. Axiom-free: `Nat.le_trans`, `Nat.lt_of_lt_of_le`, `Nat.add_lt_add_left`, `Nat.succ_le_succ`, `Nat.mod_lt`, `Nat.mul_add`, `Nat.pow_succ`, `Nat.not_le_of_gt`, `Nat.zero_mod`, `if_pos`, `if_neg`. Run `#print axioms` on a core lemma before the first use; a list fact is a three-line structural recursion.
  - In a tactic proof, `rw [h] at hc; cases hc` takes the place of `simp only [h] at hc`. The generated `T.ctor.injEq` depends on `propext`; `cases` on the equation does not.
  - An equation between two functions needs `funext`: state it at each argument (the `Agreement` relations of `Prelude.Container`, such as `Free.Agreement` and `Impl.Agreement`).
  - Data never comes out of an `∃` or another `Prop`. A value that a later definition computes from is an argument, a field, or a `PSigma` component; an `∃` holds only a part that no data is computed from (the tail of a listing in `PointsAt`). A hypothesis that a result is computed from is an identity `≡`, not `=`: `Identity.ofEq` reduces on a closed proof only.
  - For a witness from a computation that cannot fail under the hypotheses, `match hx : f x with | none => False.elim … | some y => …` computes; `Option.get` with a `Prop` proof of `isSome` also computes, and a `Classical` or `Exists` elimination does not.
  - A position in a listing is written `before.length + k`, and an identity between two positions is built by recursion on the list; `label_split_unique` and the other facts on unique splits are `Prop` and do not transport data.
- **Preventing elaborator, codegen, and memory blowups:**
  - Mark search and typed-form definitions `@[irreducible]` (e.g., `Fragment.Found`, `FoundP`, `typedForm`) so Lean's elaborator does not unfold them into multi-GB blowups. Unlike `opaque`, the kernel still unfolds `@[irreducible]` completely. The elaborator normalizes the result type of every application, so a statement whose result type is a `match` or a recursive predicate on a search runs the search when its last argument is given, also under `kernel_exact`.
  - Use `set_option smartUnfolding false` for `.refl` witness-elimination checks. For long chains where the elaborator hits recursion depth while the kernel checks in `< 0.5 s`, use `kernel_rfl` / `kernel_exact` from `Sonatina.KernelCompare` — never raise `maxHeartbeats` or `maxRecDepth` or disable kernel checking. For each `kernel_rfl` check, test that the kernel rejects a wrong right-hand side.
  - Set `smartUnfolding false` with `in` on each check in a module that also defines data: for the whole module it makes the code generator reject a definition whose type index has `++` ("code generator does not support recursor `List.rec`").
  - `:= (.refl : _ ≡ _)` compares the two sides one time; `:= .refl` compares them two times. An identity whose two sides both need evaluation is slow: state each side against its explicit value and compose with `trans` and `symm`.
  - The elaborator has no `whnf` cache for a term with free variables. A function that checks evaluate many times has no generated matcher on an indexed family or on an identity proof: use `casesOn` with an explicit motive, `Identity.ind`, or `Identity.indEnd`, and write the binder types of a `(motive := fun Q i => …)` argument. A decision procedure (`Bytecode.closedOf`, `Links.find`) runs on closed data in a definition of its own, and its witnesses are joined to the data with variables by structural recursion.
  - The elaborator folds `Nat` arithmetic on literals only in a term with no free variable: `rfl` on a sum of projections of a symbolic state reaches the recursion limit. Use `decide +kernel` for a closed check and `kernel_rfl` for an open one. A bound test on a symbolic length (`rest.length + k ≤ 1024`) is stuck in the kernel as well, so a `.refl` check of a machine step has a closed stack depth and symbolic words.
  - `Free.bind` traverses its first argument again: a left-nested sequence of `n` binds costs `n²/2`. Put the later calls in the continuation.
  - `Impl.trans f g` leaves `(g a').bind Free.pure` on a symbolic call: a `.refl` check of a composite of passes states that form, and `Free.bindPure` gives the agreement with `g a'`.
  - A `def` that passes the elaborator and the kernel and times out at the name of the declaration with `timeout at whnf` is slow in code generation: an implicit argument holds a reduced piece of a computed chain.
  - In a structure instance of `PRSA.Star` give `left` and `right`; unification otherwise fills them with the reduced heap and code generation fails on `Decidable.rec`.
  - A definition whose body has an elaboration error stays in the environment with `sorry` as its body, and later `kernel_rfl` checks fail with "declaration type mismatch": fix the first error of a file first.
  - A level that Lean cannot infer is a question about the definition (which argument determines it), not a reason for `.{…}` at each use.
- **Finding the cause of a slow or large check:**
  - `lake env lean --profile FILE` gives the time of each declaration; `set_option diagnostics true in` on one check gives the unfold counters. Much time in `Meta.isDefEq` under `Meta.whnf` is the sign of a generated matcher.
  - Bisect with prefixes of the file under `scripts/guarded_build.py --lean FILE --max-gb 0.8`: a run that explodes is stopped in a few seconds.
  - The same declaration with `noncomputable` in a scratch copy separates code generation from elaboration.
  - Do not elaborate a `PRSA.Sep` type directly over a heap coming from a searched run; pass run evidence whole to an identity-returning projection (`Heap.frameCell`, `Heap.starCell`).
  - Build code and verification together (`VerifiedBytecode` / `VerifiedPoint`) rather than verifying a separately computed chain (which can stall code generation).
  - Compose `IStar` chains with `IStar.cons'` (single point on left), `IStar.append` (fragment joins), and `Links.find` (whole listings) to avoid left-nested `Comp.assoc` re-association blowups.
  - Use Lean's `DecidableEq Nat` (not unary `Prelude.DecEq Nat`) on 256-bit EVM storage keys (`PMap.set`).

## Verification and workflow

Run both checks before reporting a step complete:

```sh
python3 scripts/audit.py                   # <1s: bans, import boundaries, orphans, autoImplicit, axiom guards, check coverage
python3 scripts/guarded_build.py           # memory- & timeout-guarded lake build (default -j 3, 3.5 GB)
python3 scripts/guarded_build.py --lean PATH.lean  # one file under the guard (default 1.2 GB)
python3 scripts/profile_lean.py PATH.lean  # single-module elaboration vs kernel timing + peak RSS
```

- **Every Lean run of something not yet built in its present state goes under the guard** (a new check, a prefix of a file, a build after a change of a statement). A run that explodes grows by about 350 MB per second with no heartbeat error. `timeout N lake env lean FILE` kills `lake` and leaves `lean` running; `lean -M` and `ulimit -v` do not cap memory on macOS. `scripts/profile_lean.py` starts `lean` in a session of its own, outside a caller's guard: profile only a file that already passed under the guard. Measured peaks at `-j 3`: `lake build Sonatina EvmBridge` after a change near the root 2.9 GB; one check module 0.3 to 0.6 GB.
- **Scratch files outside the repository** do not see `lean-toolchain`, and a plain `lean` there makes elan download its default toolchain. Run them under the guard via `python3 scripts/guarded_build.py --lean FILE --root DIR --olean DIR/out/M.olean --max-gb 1.2` (which invokes the pinned toolchain with `LEAN_PATH` and `DIR/out`). A scratch copy of a library module cannot be imported together with that module (the declarations clash): give the copy its own namespace or import only what the module imports.
- **Probe risky `Type`-level designs in scratch first** (with zero-axiom checks, negative tests, and wall/RSS measurements) before editing library modules.
- **Find root causes of slow checks.** A check exceeding Lean's default limits has a cause in a construction; never raise limits or disable kernel checking.
- **Edit and git hygiene:** Prefer targeted file edits over bulk scripts on tracked files. Several sessions can edit this working tree at one time: run `git status --short` before an edit of a shared file, read the file before writing it, and stage only your own changes. Never commit `.DS_Store` or `resources/`. Commit on `main` when asked; do not push to a remote unless asked.

## Design and reporting discipline

- **Sonatina is a general IR.** Stele and the EVM are one frontend and one backend. A decision in Layers 1–2 stays parametric in the target (as `Region.runSpec` and `WiringDiagram.runSpec` are in `(CVal, enc, CSt, Rel, Q)`); a fit with Stele or the EVM is not a reason for an IR decision.
- **Decisions that belong to the user:** a change of a representation, a limit of generality, an extension of `Prelude`, a change of a rule of this file. Report the question with the measured alternatives and wait; an open design question stops construction of the parts that depend on it. A decision under "Locked-in design decisions" in [HANDOFF.md](HANDOFF.md) is not reopened without asking.
- **Measure each alternative before a decision** in the case that separates them, with content in the test case (a bound needs a real loop). Say of each claim of necessity, impossibility, or no use whether it was probed, and list what it depends on.
- **One formulation.** A new framework replaces the mechanism it generalizes, and the change names what it deletes. Look in [docs/API.md](docs/API.md) for the `Prelude` form first (`DepPoly` pair of a plain part and its verification, `FreeDep`, `Loop`, `PRSA`), and build no bespoke structure where one exists. A stage is not complete with the plain part only.
- **A use of a law is one theorem.** No hand-written derivation whose size grows with the program: state the general theorem by recursion and apply it one time.
- **Laws hold up to the relation that is true** — identity where it holds, agreement at each position where the contents are functions. `.refl` is the test of a kernel check, not a condition on a construction; a law that is not definitional is reported as a fact, not as a reason for a narrower form.
- **Loops** are `Prelude.Loop` (the count of unrollings). No clock, step index, or later modality.
- **Resources and labels** follow the nameless co-contextual method of Rouvoet, Krebbers, and Visser (2021) over a proof-relevant separation algebra (`PRSA`); a signature has no global resource list.
- **Shape of definitions:** an inductive family with one constructor is a structure or `Sigma` type with stored identities. A standard condition is stated with its `Prelude` name (`IsContr`, `IsProp`) and passed as one argument.
- **Names and sources:** module and namespace names describe their content (no `Spec4`, no numbered stages). Cite a source by authors, title, venue, and year; `resources/` is not a citable location.
- **Documents and comments state the final form.** No history of the work, no motive of a request, and no contrast with a design that was not chosen, in code, comments, docs, or commit messages.
