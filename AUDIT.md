# Adversarial Audit Remediation Ledger (`AUDIT.md`)

> **ACTIVE HARD GATE — DO NOT ADVANCE M7+ UNTIL CLEARED.**
>
> Baseline audited commit: `a9242e6` (142 tracked `.lean` files, 74,620 LOC).
> Every stage (`A0`–`A5`) below must be resolved across **all code, scripts, CI, and documentation**, verified mechanically, and re-audited from scratch by the 5-agent adversarial auditor battery in [`.agents/skills/audit-battery/SKILL.md`](.agents/skills/audit-battery/SKILL.md) (`.agents/agents/audit-*.md`).
>
> **Retirement rule:** This file (`AUDIT.md`) is deleted only when every checkbox in Stages `A0`–`A5` is complete **and** a fresh run of the 5-agent battery against the remediated `HEAD` returns **0 P0 findings and 0 unresolved P1 findings**.

---

## Locked Remediation Decisions

These decisions are locked by the project author and supersede conflicting pre-audit deferrals in [HANDOFF.md](HANDOFF.md):

1. **Audit-first freeze:** Pause M7 optimization development immediately and remediate every stage of `AUDIT.md` before resuming M7. Uncommitted in-flight M7.1 files (`Sonatina/RegionOpt.lean`, `Sonatina/EvmRegionOpt.lean`, `Sonatina/Checks/RegionOpt.lean`, `Sonatina/Checks/EvmRegionOpt.lean`, and the `Sonatina.lean` diff — which add 68 new `Identity.ofEq` calls on top of the disconnected `RegionContract` island) must be shelved/stashed or rewritten to zero `Identity.ofEq` only after Stages `A0`–`A5` clear.
2. **Single genuine Aberlé–Rouvoet pipeline (Option (a)):** Eliminate the two-compiler split. Upgrade the compiler pass contracts (`Region.runSpec`, `WiringDiagram.runSpec`, `Bytecode.runSpec`) so the actual end-to-end compiler (`Frontend.compileTransition` → `EvmBridge.transition_Xi_returns`) genuinely composes via `VerifiedImpl.trans` and `Prelude.Container.Frame`, lifting `EvmFallthrough` and `EvmFunction` onto `Bytecode.runSpec` / `VerifiedBytecode` and deleting the legacy M4 `Prop` lowering/simulation bypasses.
3. **Zero unverified frontend TCB:** Formally prove `Stele.steleExec` → `MiniStele.Exec` for the accepted fragment, fix concrete Stele/EVM divergences (4-byte selector dispatch, overload/duplicate-storage rejection, EIP-170 `24,576`-byte cap), and ground `EvmBridge.Transition` directly in EquiVM `Stele` semantics.

---

## Stage A0 — Immediate Soundness, Tooling, & Doc-Honesty Stopgaps

*Blocks all other stages. Eliminates vacuous theorems, exponential hangs, audit bypasses, and false documentation claims.*

- [ ] **A0.1 — Fix unbounded `∃ gas : Nat` vacuity in `XiRuns` (`P0.1`)**
  - **Targets:** `EvmBridge/Function.lean:45-59, 83-139`; `EvmBridge/Transition.lean:42-85`.
  - **Problem:** `XiRuns I σ σ₀ A c r` is concluded under unconstrained `∃ gas : Nat`, allowing `gas := 2 ^ 256` to make `g.toNat < gas` trivially true for every `g : UInt256` (so always-OOG bytecode vacuously satisfies `transition_Xi_returns` for any `r`, and callers can never invoke `XiRuns.of_gas`).
  - **Acceptance criteria:** `function_Xi_*` and `transition_Xi_*` either expose a concrete finite bound with `gas < 2 ^ 256` (or return a computable gas-bound witness guaranteed `< 2 ^ 256` under explicit execution/fuel hypotheses) so `XiRuns.of_gas` is always instantiable by callers. Add a `Checks/` instantiation theorem demonstrating concrete `XiRuns.of_gas` invocation from `transition_Xi_returns` without unfolding its proof.

- [ ] **A0.2 — Strengthen world-state, `Substate`, gas, and `STATICCALL` framing in `EvmBridge` (`P0.3`)**
  - **Targets:** `EvmBridge/Machine.lean:546-562, 1178-1182, 1453-1458`; `EvmBridge/Function.lean`; `EvmBridge/Transition.lean`.
  - **Problem:** `Returned` and `XiEnds` constrain only `out` and `σ'.get? I.codeOwner`'s storage map, leaving other accounts (`addr ≠ I.codeOwner`), `I.codeOwner`'s existence/balance/nonce/code/transient storage, the entire `Substate` (`logSeries`, `selfDestructSet`, `refundBalance`), and final gas `g'` unconstrained; `Represents.write : I.perm = true` makes `STATICCALL` unprovable.
  - **Acceptance criteria:**
    - `Returned` / `XiEnds` explicitly prove: (i) `∀ addr ≠ I.codeOwner, σ'.get? addr = σ.get? addr`, (ii) `I.codeOwner` still exists in `σ'` with unchanged `balance`, `nonce`, `code`, and transient storage, (iii) `A'.logSeries = A.logSeries` and `A'.selfDestructSet = A.selfDestructSet` (and refund/access-set invariants where applicable), and (iv) `g'.toNat ≤ g.toNat` (exact gas conservation / non-minting).
    - Parameterize `I.perm` in `Represents` / `Xi_ends` (requiring `I.perm = true` only when `SSTORE` executes or the contract has storage writes) so read-only (`STATICCALL`) execution of pure/read-only functions is provable.

- [ ] **A0.3 — Fix confirmed `O(2^N)` frontend hangs and unhoisted quadratic loops (`P0.7`)**
  - **Targets:** `Frontend/Stele.lean:285-288` (`splitReturn`); `Frontend/StorageLayout.lean:28-33` (`layoutOf`); `Sonatina/EvmFallthrough.lean` (`references (elideWith ...)`).
  - **Problem:** `splitReturn` and `layoutOf` recurse twice per list element (`O(2^N)`), hanging permanently on ~35–40 statements or storage variables; `fallthrough` recomputes `references (elideWith ...)` inside a loop (`O(N²)`).
  - **Acceptance criteria:** Rewrite `splitReturn` and `layoutOf` with single-recursion `let` bindings (`O(N)`); hoist `references` in `fallthrough`; add regression `#guard` tests compiling a 60-statement function and a 50-field contract layout in <1s.

- [ ] **A0.4 — Build a real Lean meta-checker and harden `scripts/audit.py`, build scripts, CI, and `.gitignore` (`P0.6`, `P1.2`, `P1.7`)**
  - **Targets:** new `scripts/check_axioms.lean`; `scripts/audit.py`; `scripts/guarded_build.py`; `scripts/profile_lean.py`; `.github/workflows/lean_action_ci.yml`; `.gitignore`; `Sonatina/Checks/EvmSpill.lean:303-390`; `Sonatina/Checks/M3.lean:1093-1126`.
  - **Problem:** `scripts/audit.py` has 13+ verified bypasses (a single `Char` literal `'"'` blinds the rest of a file; `#guard_msgs` listing `[sorryAx, Lean.ofReduceBool, Classical.choice]` exits 0; misses `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.ofReduceString`, `Lean.trustCompiler`, `@[csimp]`, `attribute [extern]`, multi-line `set_option`, `elab`/`run_cmd`, `import Prelude.Axiom` in `Sonatina`/`Frontend`, `#guard_msgs (drop all)`, `private import`, `public meta import`, multi-line `import`, `lakefile.toml` `moreLeanArgs`, `EvmBridge` coverage, `PreludeTests` orphans, and 42 same-line `#guard_msgs in #print axioms` guards). CI runs `lake build` twice without `--wfail`, timeout, or `guarded_build.py`. `guarded_build.py` has Linux `statm` shared-mmap triple-counting, `--wfail` dropped under `--lean`, `--olean` CWD bug, and signal-handler race. `profile_lean.py` retains dead `Draft/` logic and has no memory cap. `.gitignore` omits `resources/`.
  - **Acceptance criteria:**
    - `scripts/check_axioms.lean` inspects compiled `.olean` environments directly via `Lean.collectAxioms`: fails on any `sorryAx` / `Lean.ofReduceBool` / `Lean.ofReduceNat` / `Lean.ofReduceString` / `Lean.trustCompiler` anywhere; fails on *any* axiom in `Prelude` (outside `Prelude.Axiom`), executable `def`s, or `Type`-valued evidence in `Sonatina`/`Frontend`; fails on `Classical.choice` in `Sonatina/` (once A2.2 lands); and verifies transitive dependency reachability for `Frontend.transition_Xi_returns` (wired up in A2.2).
    - `scripts/audit.py` fixes all 13+ lexer/regex/scope bypasses, parses `Char` and raw strings properly, rejects forbidden axioms in `#guard_msgs` docstrings, normalizes/recognizes same-line guards, covers `EvmBridge` and `PreludeTests`, audits `lakefile.toml`, and passes an automated negative self-test suite (`scripts/test_audit.py`) verifying every single one of the 14 bypass snippets is rejected.
    - CI pins actions, runs `audit.py` before a single guarded `lake build --wfail` with `timeout-minutes`, and runs `scripts/check_axioms.lean`.
    - `guarded_build.py` reads Linux `PSS` from `/proc/<pid>/smaps_rollup`, passes `--wfail` under `--lean`, resolves `--olean` consistently, and fixes the signal handler race; `profile_lean.py` removes dead `Draft/` code and enforces a memory cap; `.gitignore` ignores `resources/`.

- [ ] **A0.5 — Fix documentary falsities and quarantine in-flight M7.1 drift (`P0.4`, `P0.5`)**
  - **Targets:** `ARCHITECTURE.md:228-241`; `docs/roadmap.md:42-43`; uncommitted `Sonatina/RegionOpt.lean`, `Sonatina/EvmRegionOpt.lean`, `Sonatina/Checks/RegionOpt.lean`, `Sonatina/Checks/EvmRegionOpt.lean`, `Sonatina.lean`.
  - **Problem:** `ARCHITECTURE.md` describes aspirational M8 `VerifiedImpl.trans` wiring and audit dependency checks in present tense; `docs/roadmap.md` claims `wideSharedDiagram` was verified on real `Ξ` when it only runs on `Machine.run` (`Sonatina/Checks/EvmSpill.lean:295`); uncommitted M7.1 files add 68 new `Identity.ofEq` calls.
  - **Acceptance criteria:** Clearly distinguish **Current State** vs. **Target Architecture** in `ARCHITECTURE.md` (updated back once A2 clears); either add a real `EvmBridge` `Ξ` test for `wideSharedDiagram` or correct `docs/roadmap.md:42-43`; stash/branch uncommitted M7.1 files cleanly off `main` until `AUDIT.md` clears.

---

## Stage A1 — Formal Frontend Verification (`Stele.steleExec` → `MiniStele.Exec` & ABI/EIP-170)

*Eliminates the 355-LOC unverified frontend TCB and concrete Stele/EVM semantic divergences.*

- [ ] **A1.1 — Fix concrete frontend, ABI, and EVM compliance divergences (`P0.2`, `P2`)**
  - **Targets:** `Frontend/Stele.lean:127-138, 325-327`; `Frontend/StorageLayout.lean`; `Sonatina/EvmFunction.lean:304-305`; `Sonatina/MiniStele.lean`.
  - **Acceptance criteria:**
    - Enforce 4-byte function selector verification on entry (wrong selector reverts without mutating storage).
    - Reject duplicate storage variable names in `elabLayout`.
    - Reject or disambiguate overloaded transition names in `findTransition` (matching signature, not bare name).
    - Fix `elabLayout_ok` off-by-one boundary mismatch against `Layout.ok`.
    - Fix `MiniStele` truncating `Nat.sub` hazard on out-of-range `Nat` inputs (enforce word-normalized inputs or wrap explicitly).
    - Enforce Ethereum EIP-170 `MAX_CODE_SIZE = 24,576` bytes in `compileFunction` / `compileTransition` (replacing `2 ^ 16 = 65,536`).
    - Add negative `#guard` and `EvmBridge` tests for wrong selector, duplicate storage name, overload collision, and >24,576-byte rejection.

- [ ] **A1.2 — Formally prove `Stele.steleExec` → `MiniStele.SFun.Exec` (`P0.2`)**
  - **Targets:** `Frontend/Stele.lean`, `Frontend/StorageLayout.lean`, new `Frontend/SteleSound.lean` (or `EvmBridge/SteleSound.lean` if EquiVM `Prop` semantics requires `Mathlib`/EquiVM lemmas).
  - **Problem:** Zero universal theorem connects EquiVM's `Stele.steleExec` / `ExecFuncBody` / `ExecStmt` / `solidityStorage!` to `MiniStele.SFun.Exec`; `Frontend/Stele.lean` is completely unverified TCB.
  - **Acceptance criteria:** Universal soundness theorem showing that whenever `elabFunction contract name = .ok f` and `elabLayout 0 contract.storage = .ok places`, EquiVM `Stele` execution (`Stele.steleExec` / `ExecFuncBody` + `solidityStorage!`) agrees with `f.Exec` (both returning and reverting runs, including storage layout correspondence, non-payable `callvalue` check, casts, div/mod-by-zero, and array bounds).

- [ ] **A1.3 — Re-anchor `EvmBridge/Transition.lean` directly on EquiVM `Stele` semantics (`P0.2`)**
  - **Targets:** `EvmBridge/Transition.lean:42-85`; `EvmBridge/Checks/Transition.lean`.
  - **Acceptance criteria:** `transition_Xi_returns`, `transition_Xi_reverts`, and `transition_Xi_short` take EquiVM `Stele` source execution as their hypothesis (not `c.function.Exec`), composing `A1.2` with the backend theorem so no unverified `Frontend` code remains in the end-to-end statement.

---

## Stage A2 — Single Genuine Aberlé–Rouvoet Pipeline (Option (a))

*Resolves the core architectural crisis: replaces two parallel compilers with ONE genuinely framed, open-term-computable `VerifiedImpl.trans` + Rouvoet `Bytecode` pipeline flowing into `EvmBridge`, and closes the divergence loophole.*

- [ ] **A2.1 — Upgrade `Region.runSpec`, `WiringDiagram.runSpec`, and `Bytecode.runSpec` to genuine `Prelude.Container.Frame` / `Container.runtime` contracts (`P0.5`)**
  - **Targets:** `Sonatina/RegionContract.lean`; `Sonatina/DiagramContract.lean`; `Sonatina/BytecodeContract.lean`; `Sonatina/EvmLowerContract.lean`; `Sonatina/Checks/*Contract.lean`.
  - **Problem:** Current contracts are degenerate 1-call big-step wrappers stuffing an entire pre-executed run and final answer into `Pre`, with **0 call sites** of `DepPoly.frame`, `FreeDep.frame`, `ImplDep.frame`, or `Loop.frame` outside `Prelude/`, and `runVerifiedFree` discarding `pre.2 : Bytecode.runs ...`.
  - **Acceptance criteria:**
    - Compiler layer interfaces carry operational runtime state (`Container.runtime`) and frame preservation directly via `Prelude.Container.Frame` (`DepPoly.frame` / `FreeDep.frame` / `ImplDep.frame` / `Loop.frame` genuinely instantiated and exercised by the compiler pipeline — non-zero live call sites in `Sonatina/`).
    - `Section` / `Evidence` handlers actually execute the target representation instead of projecting out a pre-stuffed answer from `Pre`.
    - Zero axioms on all contract definitions and `VerifiedImpl`s.

- [ ] **A2.2 — Wire the real end-to-end compiler through ONE `VerifiedImpl.trans` pipeline (`P0.4`, `P1.2`)**
  - **Targets:** `Sonatina/MiniSteleLower.lean`; `Sonatina/MiniSteleSound.lean`; `Sonatina/RegionContract.lean`; `Sonatina/DiagramContract.lean`; `Sonatina/EvmLowerContract.lean`; `Sonatina/EvmFallthrough.lean`; `Sonatina/EvmFallthroughSound.lean`; `Sonatina/EvmFunction.lean`; `Sonatina/EvmFunctionSound.lean`; `Frontend/Compile.lean`; `EvmBridge/Function.lean`; `EvmBridge/Transition.lean`.
  - **Problem:** `compileFunction_returns` and `transition_Xi_returns` bypass `RegionContract`, `DiagramContract`, `BytecodeContract`, `EvmLowerContract`, and `VerifiedImpl.trans` completely, running M4 `Prop` `MiniStele.lower_runs` (`Classical.choice` + `funext` inside `Sonatina/`!) → M4 `Prop` `Lowering.lowerRegion_runs` → M4 `Prop` `FramePlaced` + `EvmFallthroughSound`.
  - **Acceptance criteria:**
    - Lift `MiniStele` compilation into constructive `Type`-valued `RegionRunT` (eliminating `Classical.choice` and `funext` from `Sonatina/` completely!).
    - Lift `EvmFallthrough` and `EvmFunction` (prologue/selector/calldata/spill/return/revert) onto `Bytecode.runSpec` / `VerifiedBytecode` as zero-axiom `VerifiedImpl`s.
    - Compose the real end-to-end compiler as ONE `VerifiedImpl.trans` chain (`MiniStele → Layer 1 → Layer 2 → Layer 3 → Fallthrough → FunctionWrapper`) entering `closed_adequate` once at the outer `EvmBridge` boundary.
    - `scripts/check_axioms.lean` mechanically asserts that `Frontend.transition_Xi_returns` transitively depends on `VerifiedImpl.trans`, `Prelude.Container.DepPoly.frame` (or `ImplDep.frame` / `Loop.frame`), `Region.lowerRegionVerified`, `EvmLower.evmLowerVerified`, `VerifiedBytecode.star`, `Chain.toChain`, and `closed_adequate` — and does **not** depend on M4 `Prop` `Lowering.lowerRegion_runs` or `FramePlaced`.

- [ ] **A2.3 — Close the Rouvoet Layer 3 fidelity gap (`P0.5`, `P1.4`)**
  - **Targets:** `Sonatina/Label.lean`; `Sonatina/Bytecode.lean`; `Sonatina/VerifiedBytecode.lean`; `Sonatina/EvmLower.lean`; `Sonatina/EvmFunction.lean:602, 1164`; `Sonatina/EvmStructuralSound.lean`.
  - **Problem:** `EvmLower` has 0 uses of `freshLabel`; `VerifiedBytecode.sound` and `VerifiedPoint.{jump, ret, label}` have 0 call sites outside `Checks/`; `EvmFunction.lean:1164` erases `Bytecode.resolve (Bytecode.erase b)` back to untyped `assemble`; `PRSA (Intf α)` lacks a coherence theorem linking `Bytecode.append` to `Fragment.link`; `Instr`/`Code` store typing in `Prop`.
  - **Acceptance criteria:**
    - Either construct lowered fragments via Rouvoet co-contextual `Bytecode` / `VerifiedBytecode` combinators (`freshLabel`, `VerifiedPoint.{plain, jump, ret, label}`, `VerifiedBytecode.append`) **or** prove `Bytecode.append` / `Fragment.link` semantic coherence and route `EvmFunction` / `EvmStructuralSound` directly through `Bytecode.resolve (Bytecode.erase b)` without collapsing to untyped `assemble`.
    - `VerifiedBytecode.sound` (or the unified `VerifiedBytecode` execution theorem) is genuinely consumed by the production pipeline, not Checks-only.

- [ ] **A2.4 — Eliminate `Identity.ofEq` / `Eq.rec` stuckness in `Type`-valued compiler code (`P0.5`)**
  - **Targets:** All non-check `Sonatina/*.lean` files (67 `Identity.ofEq` + 17 `Eq.rec` calls at `a9242e6`) and `Sonatina/Checks/*Contract.lean`.
  - **Problem:** `Identity.ofEq` and `Eq.rec` do not reduce on open symbolic terms, violating `AGENTS.md` Constructivity Rule #2 while closed-constant checks (`n = 4`, `0 5 7`) mask the non-reduction.
  - **Acceptance criteria:**
    - Reduce `Identity.ofEq` and `Eq.rec` inside `Type`-valued `Sonatina/` definitions to **0** (or explicitly justified closed-ground-only adapters strictly outside open-term evidence paths, with zero occurrences in `RegionRun`, `ControlRun`, `DiagramRun`, `SharingRun`, `BytecodePositions`, `EvmLowerSound`, `EvmPositions`, `EvmStackRun`, `EvmSpill`, and all `*Contract.lean` files).
    - Add open-variable symbolic `.refl` / `kernel_rfl` tests (symbolic input words, symbolic state/heap frames, symbolic storage values — NOT closed literals) across `RegionContract`, `DiagramContract`, `EvmLowerContract`, and `EvmSpill` checks.
    - Add an `audit.py` rule banning `Identity.ofEq` and `Eq.rec` inside `Type`-valued definitions in `Sonatina/` and `Frontend/`.

- [ ] **A2.5 — Close the strictly forward-only simulation loophole (divergence & fault soundness) (`P1.1`)**
  - **Targets:** `Sonatina/EvmLowerSound.lean`; `Sonatina/EvmStructuralSound.lean`; `Sonatina/EvmFunctionSound.lean`; `EvmBridge/Machine.lean`; `EvmBridge/Function.lean`; `EvmBridge/Transition.lean`.
  - **Problem:** Forward-only simulation leaves diverging `while` loops completely unconstrained (compiled bytecode could return `.success` with corrupted storage when source diverges); `StopOk` / `FoundP` are trivially `True` on faults/fuel exhaustion.
  - **Acceptance criteria:** Prove determinism of both source (`Stele`/`MiniStele`) and target (`Machine`/`Ξ`) plus backward simulation (or equivalence for returning/reverting runs: if `Ξ` returns/reverts with sufficient gas, then the source program does not diverge and produces the matching outcome), and tighten `StopOk` / `FoundP` so faults and fuel exhaustion are explicitly distinguished.

- [ ] **A2.6 — Audit and eliminate systematic Lean 4 elaborator/codegen anti-patterns (`smartUnfolding false`, `kernel_rfl` crutches, non-erased `Type` witnesses) (`P1.8`)**
  - **Targets:** `AGENTS.md:16, 49-55`; `Prelude/Indexed.lean:107, 123`; `PreludeTests/*`; `Sonatina/Checks/*`; executable compiler modules (`EvmFunction`, `EvmLower`, `Bytecode`).
  - **Problem:** At `72b631a`, the repo contains **151 occurrences of `set_option smartUnfolding false`** (2 in `Prelude/Indexed.lean`, 149 across `Checks/` and `PreludeTests/`), including **39 cargo-culted on `kernel_rfl`/`kernel_exact`** (where `smartUnfolding` is completely inactive because the C++ kernel ignores it), **2 module-level overrides** (`Checks/Bytecode.lean`, `Checks/Label.lean`), and numerous `.refl` checks (`EvmSeparation.framedStore`, `StateSeparation.addProg`, `Container.mapRoundPost`) that already pass with default `smartUnfolding`. Disabling `smartUnfolding` strips Lean 4's elaborator unfolding guard (contributing to 350 MB/sec OOM explosions) and breaks Lean's code generator on indexed `++` defs. Alongside 128 `kernel_rfl` calls, manual `casesOn`/`Identity.ind` match-avoidance, and `Type`-valued proofs not erased by Lean's LCNF compiler, this signals systematic friction against Lean 4's elaborator and runtime compiler rather than purely principled constructivity.
  - **Acceptance criteria:**
    - Remove every redundant/cargo-culted `set_option smartUnfolding false` (**0** on `kernel_rfl`/`kernel_exact`, **0** module-level, **0** on checks that succeed under default `smartUnfolding`).
    - For any genuinely necessary remaining site (where Lean 4's `Prop`-oriented `._sunfold` heuristic genuinely stalls on `Type`-valued `Identity.rec` / `FreeDep.run`, e.g., `PreludeTests/Frame.lean:214`), diagnose whether refactoring removes the need; every kept site must carry a concise root-cause comment.
    - Replace brute-force `kernel_rfl` conversion crutches with structural equational proofs or `#eval`/`decide` wherever open-term witness reduction is not the specific property under test.
    - Verify via Lean codegen inspection that no `Type`-valued proof witnesses remain live/allocated in executable compiler entry points (`compileFunction`, `compileTransition`) and update `AGENTS.md` (in `A5.1`) to drop the blanket `smartUnfolding false` rule.

---

## Stage A3 — Algorithmic Scalability & Structural EVM/Fe Blockers

*Removes compile-time polynomial blowups and lifts the Layer 3 typing wall that currently forbids nested calls and recursion.*

- [ ] **A3.1 — Eliminate `O(N³)`–`O(N⁴)` runtime blowups inside executable compilation (`P0.7`)**
  - **Targets:** `Sonatina/Bytecode.lean:1050` (`Bytecode.emit`); `Sonatina/Bytecode.lean` (`ofListing`); `Sonatina/LabelLink.lean` (`Comp.link`); `Sonatina/Sharing.lean` (`share`, `unfoldChecked`); `Sonatina/Lowering.lean` (`lowerNodes`); `Sonatina/EvmFunction.lean` (`compileFunction`).
  - **Problem:** `Bytecode.emit` unconditionally recomputes `exportOffsets (base + c.size) b` on every `.cons` (including every `.plain` opcode); `compileFunction` materializes `O(N³)`–`O(N⁴)` `PRSA (Intf α)` witness trees at compile runtime; `WiringDiagram.share` is `O(B⁴)` and `unfoldChecked` / `lowerNodes` are `O(N³)`.
  - **Acceptance criteria:**
    - Fix `Bytecode.emit` so `.plain` opcodes do not recompute `exportOffsets` (`O(N)` emission).
    - Separate fast executable emission (`O(N)` / `O(N log N)`) from proof-witness construction via a single proved equivalence theorem so `compileFunction` does not materialize `O(N³)` proof trees at runtime.
    - Reduce `WiringDiagram.share`, `unfoldChecked`, `lowerNodes`, and `ofListing` worst-case complexity (deduplicating `seen`, avoiding quadratic list indexing).
    - Add a scaling benchmark test compiling a 200+ opcode / multi-loop function under `guarded_build.py` within tight time/memory budgets.

- [ ] **A3.2 — Lift `EvmTarget` to support nested internal calls (depth > 1) and recursion (`P0.7`)**
  - **Targets:** `Sonatina/EvmTarget.lean:36-39, 111-129, 163, 186-187`; `Sonatina/EvmStructural.lean`; `Sonatina/EvmStructuralSound.lean`; `Sonatina/EvmSpill.lean`.
  - **Problem:** `Entry.jumpOn` and `Entry.returnOn` restrict the stack tail below a return address to `words k` (forbidding `.ret` below `.ret`), `pushLabel` forbids `.ret` in target shapes, and `mstore` rejects `.ret` (preventing spilling return PCs to memory). Nested `Para_×` / internal helper calls and recursion are mathematically untypable.
  - **Acceptance criteria:** Generalize `EvmTarget` stack typing to support arbitrary stack tails (nested `.ret` entries) and spillable return PCs (or explicit call-stack frame typing in the product `PRSA`), preserving full type safety (`Target.RetTyped`). Add positive & negative checks in `Checks/EvmStructural.lean` for depth-2 nested shared-block calls and a recursive function (e.g., recursive factorial or countdown) verified through `closed_adequate` and `EvmBridge` `Ξ`.

- [ ] **A3.3 — Fix `Sonatina/Cost.lean` and lock production EVM/Fe codegen & memory/storage contracts (`P0.7`, `P1.6`, `P2`)**
  - **Targets:** `Sonatina/Cost.lean`; `Sonatina/EvmCode.lean`; `ARCHITECTURE.md`; `docs/roadmap.md`.
  - **Problem:** `Cost.lean` prices `PUSH1` (2B) instead of `PUSH2` (3B) for label jumps and ignores `goto`, `JUMPDEST`, and spill traffic; `PUSH0` is hardcoded without an EVM hardfork/version flag; `wideContract.compute` is ~15–20× worse than `solc --via-ir` due to box-per-op sliding-window spills; word-aligned `Heap Nat Nat` and unary `Stars` `ArrayAt` collide with Fe byte-addressed memory and `mapping`/dynamic arrays.
  - **Acceptance criteria:**
    - Align `Sonatina/Cost.lean` with actual emitted `EvmLower` costs (`PUSH2` 3B, `goto`, `JUMPDEST`, and spill memory/gas cost) and validate cost predictions against `EvmBridge/Checks/Cost.lean`.
    - Add an explicit EVM target version / hardfork configuration flag (gating `PUSH0` vs `PUSH1 0` fallback for pre-Shanghai chains).
    - Lock the concrete M9–M11 technical specifications in `ARCHITECTURE.md` and `docs/roadmap.md` for: (i) basic-block stackification + fixed liveness-colored spill slots, (ii) byte-addressed region `PRSA` memory, and (iii) predicate-partitioned storage + trace Keccak collision-freedom for `mapping` and dynamic arrays.

---

## Stage A4 — Dead-Code Purge, Semantic Consolidation, Library Split, & Proof Hygiene

*Removes the 15k LOC of disconnected islands and duplicate semantics, decouples executable compilation from proof closures, and closes every axiom-guard and negative-test hole.*

- [ ] **A4.1 — Consolidate duplicate semantics and purge disconnected islands & dead code (`P0.4`, `P1.4`, `P2`)**
  - **Targets:** All 17 disconnected `Sonatina/` modules (15,066 LOC = 31.0%: `Plan`, `Proceduralize`, `Certify`, `Cost`, `ControlRun`, `RegionRun`, `RegionContract`, `ScheduleCongruence`, `KernelCompare`, `BytecodeContract`, `DiagramContract`, `EvmLowerContract`, `Sharing`, `SharingRun`, `LoopForms`, `Schedule`, `Motion`); dead blocks inside `EvmProgram.lean` (23+ dead M4 lemmas), `Iteration.lean:76-192`, `EvmLayout.lean:100-176`, `EvmOpCodeSound.lean:766-882` (117-line verbatim duplicate of `evmOpSem_outArity`), pre-M6 `K = 0` wrappers in `EvmFunction.lean`, unused M1 helpers in `Rvsdg.lean`/`Wiring.lean`; duplicated list/Nat/Option helpers across 9 files.
  - **Acceptance criteria:**
    - Every retained `Sonatina/` module is either part of the live single pipeline, a live verified pass wired into the optimizer/compiler, or a clean reusable core module (zero legacy M1–M4 duplicate semantics: collapse the 5 Layer 1 semantics, 4 Layer 2 semantics, 4 Layer 3 verification frameworks, and dual `Layout.Rel`/`Layout.Holds` relations to ONE canonical representation per layer).
    - Delete all identified dead code blocks and consolidate duplicated list/Nat/Option helpers into `Sonatina.ListNat`.
    - Audit module closure: disconnected island share drops from 31.0% to **0%** (excluding `Checks/` and `KernelCompare`).

- [ ] **A4.2 — Split Lake libraries and decouple executable compilation from proof modules (`P1.5`)**
  - **Targets:** `lakefile.toml`; `Sonatina/EvmFunctionSound.lean:1055` (`Layout.coversFunction`); `Sonatina/Control.lean` (import of `Schedule`); `Sonatina/MiniSteleLower.lean` (imports of `LoopForms`, `MiniSteleSound`, `Scoped`); root files (`Sonatina.lean`, `BackendEvm.lean`, `Frontend.lean`, `EvmBridge.lean`).
  - **Problem:** Executable `Frontend.Compile` transitively imports 65/74 `Sonatina/` modules (39,557 LOC) because 3-line `Layout.coversFunction` sits in `EvmFunctionSound.lean:1055` and Tier A modules import proof modules.
  - **Acceptance criteria:**
    - Move `Layout.coversFunction` into an executable layout module (`EvmLayout.lean` or `EvmFunction.lean`) and break all executable → proof imports.
    - Split Lake packages along the documented boundaries (`Prelude`, `Sonatina.Core`, `Backend.Evm`, `Frontend`, `EvmBridge`) with `scripts/audit.py` enforcing every boundary wall (e.g., `Sonatina.Core` has zero EVM-specific modules; executable compiler root imports zero proof-only modules).

- [ ] **A4.3 — Close all axiom-guard, `kernel_rfl` negative-test, and TCB readability gaps (`P1.2`, `P1.3`, `P1.7`)**
  - **Targets:** All 71 unguarded flagship soundness theorems (M1/M2/M3/`Motion`/`Lowering`/`MiniSteleSound`/`Sharing`/`Frontend.Compile`); 8 of 12 `kernel_rfl` check files missing negative kernel-rejection tests (83/128 invocations); monolithic >1,000-LOC files (19 files, incl. `EvmLowerSound.lean` 2,872 LOC and `Schedule.lean`'s 573-line theorem); `lake-manifest.json` (`lefterislazar/EVMLean` fork provenance).
  - **Acceptance criteria:**
    - Every flagship soundness theorem in the repository has an explicit `#guard_msgs in #print axioms` guard (and is checked by `scripts/check_axioms.lean`), with **0 `Classical.choice`** anywhere in `Sonatina/` or `Frontend/`.
    - Every file using `kernel_rfl` has a true **kernel-level** negative rejection test (proving the kernel, not merely the elaborator via `fail_if_success`, rejects a wrong RHS).
    - Split oversized proof monoliths (`EvmLowerSound.lean`, etc.) into focused, human-auditable submodules (<800 LOC target for TCB/contract files) and document exact pinned upstream provenance for `EVMLean` / `EquiVM` in `docs/citation.md`.

---

## Stage A5 — Documentary Synchronization & Final Re-Audit Gate

*Final sign-off gate before retiring `AUDIT.md` and resuming M7/M8.*

- [ ] **A5.1 — Full documentary & inline-docstring audit (`P0.4`, `P2`)**
  - **Targets:** `ARCHITECTURE.md`, `HANDOFF.md`, `README.md`, `AGENTS.md`, `docs/roadmap.md`, `docs/optimizations.md`, `docs/citation.md` (fix citation years: Román–Sobociński, Kondyrev–Spivak), `NOTES.md`, and stale inline headers in `EvmFunction.lean`, `EvmLower.lean`, `EvmStackRun.lean`, `Rvsdg.lean`.
  - **Acceptance criteria:** Every claim in every `.md` file and module docstring matches the exact committed code at `HEAD`, with zero broken local links and zero aspirational features stated in present tense.

- [ ] **A5.2 — Full mechanical verification pass**
  - **Acceptance criteria:** All of the following pass with exit code 0 and zero warnings:
    - `python3 scripts/test_audit.py` (negative bypass self-tests)
    - `python3 scripts/audit.py`
    - `lake env lean scripts/check_axioms.lean` (zero forbidden axioms, zero `Classical.choice` in `Sonatina/`, verified transitive dependency flow of `transition_Xi_returns`)
    - `python3 scripts/guarded_build.py --wfail` (all libraries)
    - GitHub Actions CI green on the remediated commit.

- [ ] **A5.3 — Re-launch the 5-agent adversarial auditor battery**
  - **Procedure:** Run the `audit-battery` skill ([`.agents/skills/audit-battery/SKILL.md`](.agents/skills/audit-battery/SKILL.md)) launching all 5 custom auditors in `.agents/agents/audit-*.md` against the clean remediated `HEAD`.
  - **Acceptance criteria:** **0 P0 findings** and **0 unresolved P1 findings** across all 5 independent auditors, confirmed by firsthand coordinator verification.

- [ ] **A5.4 — Retire `AUDIT.md` and unfreeze M7**
  - **Acceptance criteria:** Delete `AUDIT.md`, remove temporary audit-freeze pointers from `AGENTS.md`, `HANDOFF.md`, and `README.md`, record the clean post-audit checkpoint commit in `HANDOFF.md`, and unfreeze M7 optimization work.
