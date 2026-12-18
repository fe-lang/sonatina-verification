# Audit remediation tracker (baseline `1394653`)

Living register tracking all 59 merged register entries (across 262 verified findings) from the commit `1394653` adversarial audit of Sonatina v2. The scoreboard includes checked work on the named base and the M7-3 working tree. Partial entries state the remaining work.

See [ROADMAP.md](../../ROADMAP.md) for current checked results and [prototype-audit.md](prototype-audit.md) for earlier semantic audit cases.

## Scoreboard

**Base** M7-2.5 (`cfad514`). M6-7c (`c5b3cde`) closes 0.0.x. The [0.1.0 release](../../ROADMAP.md#planned-compiler-milestones) requires M7-1 through M7-5, followed by Fe region scheduling in 0.1.x and the Fe frontend and production code generation benchmarks in 0.2.0.

| Severity | Total | Closed | Partial | Open / Planned / Deferred |
|---|---:|---:|---:|---:|
| **P0** | 3 | **3** | 0 | 0 |
| **P1** | 12 | **12** | 0 | 0 |
| **P2** | 30 | **23** | 2 | 5 |
| **P3** | 14 | **4** | 5 | 5 |
| **Total** | **59** | **42** | **7** | **10** |

- **Pre-Milestone VI blockers:** **22 / 22 closed** (3/3 P0, 6/6 P1, 13/13 P2) + ERC-20 `transfer` exit test passed (`a008046`).
- **Completed remediation waves:**
  - **`62b91a6` — Wave R1:** Gate hardening, single-pass replay, decoder and `JUMPDEST` theorems, non-vacuous receipts, `SUB` order, kernel checks, dead-code prune, documentation accuracy.
  - **`a8966ba` — Wave R2a:** Aberlé Prop. 6.3 runtime coproducts and `mapStop`, `Verify.frameIn`, byte-addressed `World` (`Nat → UInt8`, logs, `Outcome`, `Access`), `PlainOp.table`, machine frame law, `World`-framed `RunsWith`.
  - **`a008046` — Wave R2b:** Open-body `Command.loop`, Aberlé-powered [Backend/Evm/Lower](../../Backend/Evm/Lower.lean) (multi-word `width`/`enc`, framed `Exits`, `DepPoly`-aware `Returns`/`Implements`), shared [Driver.lean](../../Backend/Evm/Driver.lean) and [Storage.lean](../../Backend/Evm/Storage.lean), full ERC-20 `transfer`.
  - **`5dc5919` — Wave R3a:** McBride §§6, 7 & 9 — unified `Sep (ov : Bool)` (`P2-14`), usage-masked `Consumer.split` (`P2-19`), `HSub` (`P1-07`: 512 binders 181 s → 459 ns; 4k cuts 183 ms → 0.22 ms), distinct-support `cutCase`/`factorJoin` (`P2-20`).
  - **`c22111e` — Wave R3b:** Unified `Bool`-indexed partial/total `Command.Verify` with `loopCount`, `total`, `toFreeDep`, `run_toFreeDep`, `raise`, and `caseSum` (`P1-09`, `P2-11`, `P3-05`); 10-hole [Context.lean](../../Sonatina/Sequent/Context.lean) with `plugCongr` and `plugThinnedCongr` (`P1-08`); `Script.agreement` and `Command.evalFree_agreement` (`P2-20`); relational [Contextual.Tests](../../Sonatina/Core/Contextual.lean) and `Tests.ofModel` (`P1-09`); −111 net lines deleting `Program`/`rounds`/`path` boilerplate across `Triangle`, `StorageLoop`, and `Erc20`.
- **Milestone VI fronts:**
  - **Front 1 — Backend spilling & placement (`P1-04`):** [Verified stack and memory placement](../architecture/verification.md#where-do-live-values-go-beyond-dup16) stays inside the EVM backend.
  - **Front 2 — Forward-only `EvmBridge` (`P2-05`, `P3-11`, `P3-12`):** Forward simulation from `Backend.Evm` (`Machine.EndsIn`, `World`, `Outcome`) to pinned Cancun `EVMLean` (`Ethereum.EVM.Ξ`), isolated inside `EvmBridge`.
  - **Front 3 — Bounded VSDG discovery + `Sonatina.Driver` + dialect slices (`P2-09`, `P2-28`, `P3-06`):** The [shared driver](../../Sonatina/Driver.lean) and [dialect coproducts](../../Sonatina/Dialects/Compose.lean) support preparation and dispatch. The [bounded comparison](../../ROADMAP.md#3-test-the-sequentialization-hypothesis) exercises source retention and placement under a lowering budget.
  - **Front 4 — Calls and diagnostics.** [Internal calls](../architecture/verification.md#how-do-internal-calls-return) and [structured rejection](../../Sonatina/Driver.lean) cover `P1-10` and `P2-01`. [Scoped elaboration](../../ARCHITECTURE.md#how-do-named-locals-become-sequents) and the scalar Stele runtime advance `P3-08`. The [release sequence](../../ROADMAP.md#after-the-scalar-runtime) puts the monotone memory arena and Fe region scheduling before the Fe frontend.

---

## P0 — Gate Integrity (3 / 3 Closed)

| ID | Summary | Timing | Status | Commit / Target | Verified Evidence / Remaining Scope |
|---|---|---|---|---|---|
| **P0-01** | Gate coverage read from `lakefile.toml` text | Before | **Closed** | `62b91a6` | [check_axioms.lean](../../scripts/check_axioms.lean) discovers workspace `.olean`s from `.lake/build/lib/lean` with shadowing checks; [verify.py](../../scripts/verify.py) uses `tomllib`/`tomli` and `lake query` membership. |
| **P0-02** | `isCompilerAux` skips axiom audit | Before | **Closed** | `62b91a6` | Skip removed in [check_axioms.lean](../../scripts/check_axioms.lean); all workspace declarations audited; `markAuxRecursor` probe rejected. |
| **P0-03** | `leanchecker` replays name prefixes, not audited closure | Before | **Closed** | `62b91a6` | [Partitioned replay](../../scripts/check_axioms.lean) checks disjoint coverage and declaration uniqueness across every built module. Off-prefix `globs` enter core replay. |

---

## P1 — Architectural & Scalability Blockers (12 / 12 Closed)

| ID | Summary | Timing | Status | Commit / Target | Verified Evidence / Remaining Scope |
|---|---|---|---|---|---|
| **P1-01** | Every block contract fixes memory to empty | Before | **Closed** | `a8966ba`, `a008046` | [Steps.lean](../../Backend/Evm/Steps.lean) frames `Runs`/`RunsWith` over `World` with `memoryGasCap`; [Interface.lean](../../Backend/Evm/Lower/Interface.lean) refines `World`; ERC-20 `KECCAK256`/`LOG3` use framed scratch memory. |
| **P1-02** | Lossy 1-word `pack` stack invariant & ad-hoc `.muTilde` shortcuts | Before | **Closed** | `a008046` | [Layout.lean](../../Backend/Evm/Lower/Layout.lean) defines recursive `width`/`enc`/`encInj`; `pack`, `singleSlot`, `Flat`, `layoutOf`, `asWord`, `Unary`, `Compiler`, and both `.muTilde` shortcuts deleted; peeled `loopUnfold`, 3-word loops, 5-word `LOG3`, and payload sums lower. |
| **P1-03** | Unframed exits (no handler captures) & closed `Command.loop` | Before | **Closed** | `a008046` | [Sequent.lean](../../Sonatina/Sequent.lean) adds `Cover` to `Command.loop`; [Simulation.lean](../../Backend/Evm/Lower/Simulation.lean) (`Exits.push Δ rest` + `dropStack`), [Control.lean](../../Backend/Evm/Lower/Control.lean), and [Requests.lean](../../Backend/Evm/Lower/Requests.lean) lower captured joins and open loops. |
| **P1-04** | No spilling / placement beyond `DUP16`/`SWAP16` reach | VI+ | **Closed** | M6-2 | [`Lower.compilePlaced`](../../Backend/Evm/Lower/Spill.lean) handles wide values and captured exits. [`State.highMemory`](../../Backend/Evm/Checks/Spill/State.lean) protects the caller’s upper memory at every reachable prefix. The EVM physical stack bound still applies. |
| **P1-05** | Coarse machine outcome, word-list memory, untyped `Access` | Before | **Closed** | `a8966ba`, `a008046` | [EvmMachine.lean](../../Backend/Evm/EvmMachine.lean): `Memory := Nat → UInt8`, `World` (`logs`), `Outcome` (`returned Bytes`/`reverted Bytes`), `Access` (`sload`/`sstore`/`log`); `Reply.abort` and `ReturnCode` in [Interface.lean](../../Backend/Evm/Lower/Interface.lean). |
| **P1-06** | Call environment readable only by eager entry loader | Before | **Closed** | `a8966ba`, `a008046` | `Refines : R → CallData → World → Prop`, `∀ cd` hoisted in `Lower.Returns`, byte-faithful `CallData` (`caller`, `callvalue`, `bytes`, `hash`); `CALLER`/`CALLDATALOAD` lowered as ordinary effects in [Erc20.lean](../../SonatinaExamples/Erc20.lean). |
| **P1-07** | Θ(width²) simultaneous substitution (`Sub.divide`) | VI+ | **Closed** | `5dc5919` | `Sub.divide` deleted; McBride §9 `HSub` + `HSub.guard` + `hsub{P,K,C}_sound` in [Sequent.lean](../../Sonatina/Sequent.lean); 512-binder 181.35 s → 459 ns (159M → 3 allocs), 4k cuts 183 ms → 0.222 ms (824×). |
| **P1-08** | Rewrite laws hold at root only (no one-hole frames) | VI+ | **Closed** | `c22111e` | [Context.lean](../../Sonatina/Sequent/Context.lean) defines `Judgment`, all 10 `Frame` positions, `Context.{comp,plug,plugThinned,plugThinnedCongr,plugCongr}`; [Checks/Context.lean](../../Sonatina/Checks/Context.lean) lifts 5 laws under nested frames + `rfl` support-tightening regressions. |
| **P1-09** | Loop clients need hand-built total runs & total `observe` | VI+ | **Closed** | `c22111e` | Unified `Bool`-indexed `Command.Verify` (`.loopCount`, `.total`, `twiceCount`) in [Verify.lean](../../Sonatina/Sequent/Verify.lean); relational [Contextual.lean](../../Sonatina/Core/Contextual.lean) (`Rel`, `Tests.ofEq`, `Tests.ofModel`); deleted `Program`/`rounds`/`path` across `Triangle`, `StorageLoop`, `Erc20` (−111 net lines); divergent `spin` candidate checked. |
| **P1-10** | Typed calls and shared return addresses | VI+ | **Closed** | M6-5 | [`CallTable`](../../Sonatina/Dialects/Calls.lean) interprets verified bodies. [`Calls.runSite`](../../Backend/Evm/Lower/Calls.lean) proves entry and resumption. [Unequal depths](../../Backend/Evm/Checks/Calls/Depth.lean), [framed writes](../../Backend/Evm/Checks/Calls.lean) and [Cancun execution](../../EvmBridge/Checks/Calls.lean) exercise shared code. |
| **P1-11** | `.get (by rfl)` & `admit` elaborator cliffs above current sizes | Before | **Closed** | `62b91a6`, `a008046` | Switched to `.get (by decide +kernel)` and generic [`Driver.Target.admit`](../../Sonatina/Driver.lean). |
| **P1-12** | Expensive kernel evaluation on long closed programs (`Machine.run` O(N²)) | VI+ | **Closed** | M7-2.5 | [`Machine.run_succ`](../../Backend/Evm/EvmMachine.lean) recovers the PC-indexed equation from the suffix evaluator. Fall-through consumes one instruction without rescanning. Taken jumps still seek their destinations and P2-21 covers stack checks and recursion. |

---

## P2 — Redundancy, Hygiene & Ad-Hoc Constructions (23 / 30 Closed, 2 Partial)

| ID | Summary | Timing | Status | Commit / Target | Verified Evidence / Remaining Scope |
|---|---|---|---|---|---|
| **P2-01** | Lowering diagnostics and unused handlers | VI+ | **Closed** | M6-5 | [`Driver.Reject`](../../Sonatina/Driver.lean) pairs a path with a target reason. [`Sharing.unusedErased`](../../SonatinaExamples/Checks/Sharing.lean) preserves baseline bytes. [`Spill.liveUnsupported`](../../Backend/Evm/Checks/Spill.lean) distinguishes the live handler from its [dead counterpart](../../Backend/Evm/Checks/Spill.lean). |
| **P2-02** | Plain opcodes duplicated in 13 sites; 5 opcodes lack `Fragment` | Before | **Closed** | `a8966ba` | [EvmCode.lean](../../Backend/Evm/EvmCode.lean) `PlainOp.table`, `Opcode.plain`, `Fragment.plain`, `Runs.plain`; `DIV`/`MOD`/`GT`/`CALLER`/`CALLVALUE`/`CALLDATASIZE` emittable. |
| **P2-03** | No bytecode decoder or byte-level `JUMPDEST` agreement theorem | Before | **Closed** | `62b91a6`, `a8966ba` | `decodeAt`, `decode_encode`, `scan`, `scan_encode`, `jumpTarget_iff_scan` in [EvmCode.lean](../../Backend/Evm/EvmCode.lean) over full `Opcode` set. |
| **P2-04** | Raw `Nat` stack words with no exported entry-state range corollary | Before | **Closed** | `62b91a6`, `a8966ba` | `Machine.Ranged`, `entry_range`, `entry_words` in [EvmMachine.lean](../../Backend/Evm/EvmMachine.lean) (no `storage_lt` hypothesis). |
| **P2-05** | Out-of-gas or matching frame outcome for a finite execution | VI+ | **Closed** | M6-4 B2 | [`endsIn_to_Ξ_full`](../../EvmBridge/Full.lean) covers every emitted opcode under the [entry and permission conditions](../architecture/verification.md#which-encoded-programs-refine-a-cancun-frame). Gas sufficient for the trace excludes exhaustion. Static loop bounds and classification of failed local steps remain separate problems. |
| **P2-06** | Dead-store-before-`REVERT` changes static-mode behavior | Before | **Closed** | `a8966ba`, `a008046` | Typed `Access` distinguishes `.sstore` and `.log`; `StorageLoop` rollback explicitly requires `.sstore` (with read-only counterexample); `Erc20.Success.notStatic` refutes static execution. |
| **P2-07** | Tautological receipt fields (`sameTicket`, `Ticket.total`) | Before | **Closed** | `62b91a6`, `a008046` | Both fields deleted; `winningTicket` and `receiptWrites` prove transport; `otherTicket` and `otherCount` mechanically show non-vacuity. |
| **P2-08** | Duplicated client driver across examples and storage runtime in example | Before | **Closed** | `a008046` + M6-1 | All five clients use [`Typed.Driver.Target.asTarget`](../../Backend/Evm/Driver.lean) and the [shared storage runtime](../../Backend/Evm/Storage.lean) serves the storage clients. [`Driver.failedUnselectable`](../../Sonatina/Driver.lean) applies to any target, including the [non-EVM check](../../Sonatina/Checks/Driver.lean). |
| **P2-09** | Signature-specific `PrivateWrite.find` and `Exchange` discovery | VI+ | **Closed** | M6-3 | [`PrivateWrite.find`](../../Sonatina/Analysis/PrivateWrite.lean) accepts a recognizer for a selected storage slice. [`Exchange.discover`](../../Sonatina/Analysis/Exchange.lean) checks exchanges in arbitrary command contexts, including [effectful calls](../../Sonatina/Checks/Exchange.lean). |
| **P2-10** | Store-plus-revert provider duplicated; missing Aberlé Prop. 6.3 sum & `mapStop` | VI+ | **Closed** | `a8966ba`, `a008046` | `Machine.mapStop`, `DepPoly.mapStop`, `Evidence.mapStop`, `Local.mapStop`, `Machine.copair`, `DepPoly.sigmaRuntime`, `Evidence.copair`, `Local.copair` in [Runtime.lean](../../Prelude/Container/Runtime.lean) and [Frame.lean](../../Prelude/Container/Frame.lean); used live in `StorageLoop` and `Erc20`. |
| **P2-11** | `Command.Verify` & `FreeDep` joined one way; `Storage` round-trip proof | VI+ | **Closed** | `a008046`, `c22111e` | Two-way acyclic bridge complete in [Verify.lean](../../Sonatina/Sequent/Verify.lean): `ofFreeDep` (landing in `true`) + `run_ofFreeDep`, `toFreeDep` + `run_toFreeDep` (exact receipt equality in both directions), and 5-line `Command.freePath`; `Storage` lowers through `Command.Verify` + `compileRel`. |
| **P2-12** | `Verify.frame` changes spec index (no internal frame rule) | VI+ | **Closed** | `a8966ba`, `a008046` | `Command.Verify.frameIn` on `r.frame (fun _ => PUnit)` in [Verify.lean](../../Sonatina/Sequent/Verify.lean), used live in [Erc20/Safety.lean](../../SonatinaExamples/Erc20/Safety.lean). |
| **P2-13** | `PRSA` exposes duplicate associativity fields without joining law | 0.1.x | **Open** | 0.1.x | Consolidate to one tuple-form field preserving `rfl` on opaque witnesses. |
| **P2-14** | `Split`/`Cover` and `BagSplit`/`BagCover` duplicate lemmas | VI+ | **Closed** | `5dc5919` | Unified `Sep (ov : Bool)` (`Split := Sep false`, `Cover := Sep true`) in [Binding.lean](../../Sonatina/Binding.lean) and `Bag (ov : Bool)` in [Bag.lean](../../Sonatina/Binding/Bag.lean). |
| **P2-15** | 3 evaluators & 6 relation-lifting traversals repeat one traversal | 0.1.x | **Open** | 0.1.x | Flag-indexed evaluator + direct `localIter`. |
| **P2-16** | 151–173 unused library declarations (998 lines) | Before | **Closed** | `62b91a6` | Obsolete linear `Split` laws and unused uncited declarations pruned while keeping bridge helpers (`drop_offset_encode`, `offset_succ`, `exec_returned`, `ReachesIn.toReaches`, `assemble_jumpTargets`). |
| **P2-17** | Label routing O(instructions × open exits) on wide dispatches | M7-5 | **Open** | M7-5 | Batch closed prefixes via `Placed.before` when wide switches hit performance limits. |
| **P2-18** | List indices stored at runtime in `Cover`/`Thin` (`concatCover` RAM) | 0.2.0 | **Open** | 0.2.0 | Benchmark index-free witnesses before changing representation. |
| **P2-19** | Pair `split` can't discard fields; `route` adds 2 admin nodes per exit | 0.2.0 | **Partial** | `5dc5919` + 0.2.0 | Usage-masked `Consumer.split` (`Thin Δ [A, B]`, McBride §7) + `bindPair` (zero synthetic cuts) + unified `unpack` via `trimCtx` landed in `5dc5919`; bare-renaming `route` remains for VI+. |
| **P2-20** | `caseComm`/`cutCase` require identical arm supports; no `Free.Agreement` bridge | 0.2.0 | **Partial** | `5dc5919`, `c22111e` + 0.2.0 | Distinct-support `cutCase`/`cutCaseLeft`/`cutCaseRight`/`factorJoin` landed in `5dc5919`; `Script.agreement` ([Runtime.lean](../../Prelude/Container/Runtime.lean)) + `Command.evalFree_agreement` ([Fuel.lean](../../Sonatina/Sequent/Fuel.lean)) landed in `c22111e`; only 4-arm distinct-support `caseComm` remains if needed. |
| **P2-21** | `Machine.run` non-tail-recursive; step cost grows with pc/stack/writes | M7-5 | **Open** | M7-5 | Tail-recursive accumulator `Machine.run`. |
| **P2-22** | `theorem … := rfl` triple-evaluated (`@[defeq]`); async check RAM peaks | VI+ | **Closed** | `62b91a6` | Closed checks on `by decide +kernel`, open checks on `(rfl)`, `set_option Elab.async false` on heavy check modules. |
| **P2-23** | Import walls deny-list only; `example` unaudited; local gate misses CI sweeps | Before | **Closed** | `62b91a6` | Transitive allow-list policy table in [check_axioms.lean](../../scripts/check_axioms.lean); `StateSeparation` examples named; single unified `verify.py` + CI; lint documented in [AGENTS.md](../../AGENTS.md). |
| **P2-24** | False-alarm mtime/exe artifact failures; >3 GB parallel `leanchecker` | Before | **Closed** | `62b91a6` | Lake checks artifact freshness. The [audit and replay workers](../../scripts/check_axioms.lean) run sequentially. Each replay worker reads its own declarations directly and imports its base once. |
| **P2-25** | `genInjectivity false` pasted in 62+ files; undocumented `sparseCases` | VI+ | **Closed** | M7-2.5 | [Lake](../../lakefile.toml) disables automatic injectivity theorems for the workspace. [Elaboration rules](../../AGENTS.md#boundaries) explain the local sparse-match setting. |
| **P2-26** | Kernel deep recursion on `SUB` through definitional wrapper | Before | **Closed** | `62b91a6` | `wordMod` moved first across all `SUB` sites + kernel regression added. |
| **P2-27** | 6 doc/citation inaccuracies (Yellow Paper fork, gas wording, VSDG, Schuster, Elgot) | Before | **Closed** | `62b91a6` | All 6 corrected; Shanghai `efc5f9a` minimum fork & Cancun `EVMLean` target cited in [CITATIONS.md](../../CITATIONS.md) & backend docstrings. |
| **P2-28** | `Storage` alias guard host-side only; `StorageLoop` extensional heap observer | VI+ | **Closed** | M6-3 | [`Storage.runGuarded`](../../SonatinaExamples/Storage.lean) covers every calldata alias pattern. [`StorageLoop.collapseCandidate`](../../SonatinaExamples/StorageLoop.lean) compares the last write per slot, including the zero-trip case. |
| **P2-29** | 107/142 declarations in `Lower.lean` private | Before | **Closed** | `a008046` | Split into 13 public submodules under [Backend/Evm/Lower.lean](../../Backend/Evm/Lower.lean) with `Block`, `Block.Valid`, `Finishes`, `Implements`, `Chunk`, `StateProgram` public. |
| **P2-30** | Untouched-slot preservation re-proved per effect primitive | Before | **Closed** | `a8966ba`, `a008046` | `Machine.ReachesIn.frame` / `EndsIn.frame` proved once in [EvmMachine.lean](../../Backend/Evm/EvmMachine.lean) and used directly by `StateProgram.framed` & `Erc20`. |

---

## P3 — Minor & Future Items (4 / 14 Closed, 5 Partial)

| ID | Summary | Status | Commit / Target | Notes |
|---|---|---|---|---|
| **P3-01** | Citation & document precision (hashes, editions, minor docstrings) | **Partial** | `62b91a6` + M7-5 | McBride PDF hashed, GK promoted, `CHARTER.md` count & `ROADMAP.md` capacity fixed; minor docstring/edition polish deferred. |
| **P3-02** | Binding & label laws (`Perm.trans`, thinning laws, backend-proved lemmas) | **Open** | 0.2.0 | Add/move as clients require. |
| **P3-03** | Loop extras (hoisting, rotation, threaded state, multi-head) | **Partial** | `a008046` + 0.2.0 | Open `Command.loop` & `Command.loopHoist` landed; loop rotation & multi-head remain VI+. |
| **P3-04** | Unused law surface, fragment-predicate preservation, `Sharing56` dedup | **Open** | 0.2.0 | Revisit alongside discovery clients. |
| **P3-05** | Verification polish (universe lift, `Verify.caseSum`, `ImplDep` laws) | **Partial** | `c22111e` + 0.1.x | `Verify.raise` (via unified `transport`) and `Consumer.Verify.caseSum` landed in `c22111e`; `ImplDep` algebra laws remain for VI+. |
| **P3-06** | Multi-site selection composition, tie-breaking, closed `runSelected` | **Closed** | M6-3 | [`Candidate.compose`](../../Sonatina/Core/Choice.lean) chains certificates. [`Candidate.First`](../../Sonatina/Core/Choice.lean) proves the tie rule. [`Discover.runSelected`](../../Sonatina/Analysis/Discover.lean) transfers closed executions and [`Pressure.runSelected`](../../SonatinaExamples/Pressure.lean) covers emitted winners. |
| **P3-07** | `Int(Poly★)` string-diagram trace from Elgot `iter` | **Deferred** | Deferred (Research) | No compiler dependency; `Prelude.Loop` resolves the constructive concern. |
| **P3-08** | Authoring & ABI (named syntax, mapping pattern, init code, payload sums, reply-or-stop) | **Partial** | `a008046`, `8d6cf9f`, `e3ba4e0`, `c5b3cde`, `fe92ff6` + M7-4 | [Scoped builders](../../Sonatina/Frontend.lean), [scalar dispatch](../architecture/verification.md#what-does-stele-elaboration-establish), payload sums and the [mapping-slot example](../architecture/verification.md#erc-20-transfer). [Runtime refinement](../architecture/verification.md#which-stele-runtimes-refine-the-pinned-specifications) covers the three pinned contracts and [admitted scalar runtimes](../../SteleBridge/Compiler.lean). [Reply-or-stop requests](../../Backend/Evm/Lower/Interface.lean) support the shared Reuse callee. [ERC20 runtime refinement](../../SteleBridge/Auto.lean) covers nested mapping access and static event checks. [Constructor compilation](../../SteleBridgeAuto/Constructor/Build.lean) uses the scalar elaborator for branches and loops. [Immutable relocation](../../SteleBridge/Relocation.lean) links deployed bytes to the same runtime theorem. External calls and dynamic ABI data remain open through M7-4. |
| **P3-09** | Peephole codegen (`SWAP1 SWAP1`, pre-`REVERT` pops, double `JUMPDEST`, per-label width) | **Open** | 0.2.0 | Peephole laws after spilling/placement lands. |
| **P3-10** | EIP-170 24,576-byte deployed runtime limit | **Closed** | M7-2 | [`admitRuntime_iff`](../../Backend/Evm/Driver.lean) checks encoded byte length. [Stele runtime admission](../../SteleBridge/Admission.lean) and [`Constructor.assembleImage`](../../SonatinaExamples/Stele/Constructor.lean) both enforce the cap. Raw fragments and initcode are outside the runtime limit. |
| **P3-11** | Duplicate jump steps and legacy bridge helpers | **Partial** | M6-4 B2 + 0.2.0 | The bridge uses [`StateRel`](../../EvmBridge/State.lean) with [`Machine.Ranged`](../../Backend/Evm/EvmMachine.lean). [`WellFormed.step`](../../Backend/Evm/EvmMachine.lean) has a [regression client](../../Backend/Evm/Checks/EvmMachine.lean) for the stronger storage invariant. [`assemble_jump`](../../Backend/Evm/Typed.lean) and [`assemble_jumpi`](../../Backend/Evm/Typed.lean) expose two-step guarantees for direct jumps and conditional jumps. Dynamic returns use [`Placed.runJumpDyn`](../../Backend/Evm/Steps.lean). Consolidating their proofs with placement lemmas remains open. |
| **P3-12** | Word range, calldata, owner presence and storage gas | **Closed** | M6-4 B2 | [`decode_offset`](../../EvmBridge/Code.lean) handles truncated PUSH arguments. [`calldata_word`](../../EvmBridge/Call.lean) covers padded reads. [`ExactAccount`](../../EvmBridge/Accounts.lean) tracks persistent and transient slots, including missing owners. [`sstore_sim`](../../EvmBridge/Storage.lean) covers the stipend check. [`reachesIn_to_Ξ_static`](../../EvmBridge/Prefix.lean) covers both stores and logs after a read-only prefix. |
| **P3-13** | Gate polish (ambiguous doc suffixes, root policy table, native build) | **Closed** | `62b91a6` | Ambiguous doc suffixes rejected, root policy table unified, native driver compiled & executed in [verify.py](../../scripts/verify.py). |
| **P3-14** | Host-stack recursion (`outer`/`unite`/evaluators), check critical path, 25-arm eq lemmas | **Open** | M7-5 | Trampoline on demand when a client hits depth limits. |

---

## Update Log

| Date | Commit | Wave | Delta |
|---|---|---|---|
| 2026-12-16 | `1394653` | Audit baseline | 59 register entries opened (3 P0, 12 P1, 30 P2, 14 P3; 22 Pre-M6 blockers). |
| 2026-12-16 | `62b91a6` | Wave R1 | Closed 3 P0 (`01–03`), 1 P1 (`11`), 9 P2 (`03, 04, 07, 16, 22, 23, 24, 26, 27`), 1 P3 (`13`); partial `P3-01`. |
| 2026-12-16 | `a8966ba` | Wave R2a | Closed `P2-02`; laid foundation for `P1-01/05/06`, `P2-06/10/12/30`; partial `P3-12`. |
| 2026-12-16 | `a008046` | Wave R2b | Closed 5 P1 (`01, 02, 03, 05, 06`), 6 P2 (`06, 08, 10, 12, 29, 30`); partial `P2-11`, `P3-03/08/11`. **All 22/22 Pre-M6 blockers closed + ERC-20 `transfer` verified.** |
| 2026-12-16 | `5dc5919` | Wave R3a | Closed `P1-07`, `P2-14`; partial `P2-19`, `P2-20`. McBride `Sep (ov : Bool)`, usage-masked `split`, `HSub` (824×–395,000× speedup). |
| 2026-12-16 | `c22111e` | Wave R3b | Closed `P1-08`, `P1-09`, `P2-11`; partial `P2-20` (`Free.Agreement`), `P3-05` (`raise`/`caseSum`). Unified partial/total `Verify`, 10-hole `Context`, relational `Tests`, −111 lines across examples. |
| 2026-12-16 | `7c52b3f` | M6-1 | Generic driver and four composable slices. P2-09 is partial. [`StorageLoop.compileEffect`](../../SonatinaExamples/StorageLoop/Compiler.lean) composes storage and rollback. All 14 emitted byte streams match the base. |
| 2026-12-16 | `a3abebe` | M6-2 | Closed `P1-04`. [Placement checks](../../ROADMAP.md#milestone-vi-front-1--evm-placement-m6-2) cover wide environments, masked tensors, captured branches and loops, a framed store and two policies. All 14 byte streams match `7c52b3f`. |
| 2026-12-17 | `050dd9c` | M6-3 | Closed `P2-09`, `P2-28` and `P3-06`. [Bounded discovery](../../ROADMAP.md#3-test-the-sequentialization-hypothesis), guarded deletion and per-slot collapse. All 14 baseline streams match. |
| 2026-12-17 | `c0309a1` | M6-4 B1 | [Core frame refinement](../../EvmBridge/Bridge.lean) through serialized code, exact gas and return or revert bytes. P2-05, P3-11 and P3-12 remain partial. |
| 2026-12-17 | `630615e` | M6-4 B2 | Closed `P2-05` and `P3-12`. [Forward frame refinement](../../EvmBridge/Full.lean) covers the full emitted set. `P3-11` retains only backend cleanup. |
| 2026-12-17 | `4b2fa42` | M6-5 | Closed `P1-10` and `P2-01` with typed internal calls, [shared subroutines](../../Backend/Evm/Lower/Calls.lean), [structured failures](../../Backend/Evm/Reject.lean) and unused-handler elimination. |
| 2026-12-17 | `8fa26ef` | M6-6 | [Shared execution and framing](../architecture/verification.md#what-must-a-backend-prove), [register control target](../../Backend/Reg.lean), [cross-target selection](../../Backend/Checks/CrossTarget.lean) and [Cancun adapter](../../EvmBridge/Target.lean). |
| 2026-12-17 | `b427017` | M6-6.5 | [Verification](../../scripts/verify.py) isolates audit, core replay and each external bridge. [The checker](../../scripts/check_axioms.lean) rejects unsupported multipart artifacts and duplicate declarations across partitions. |
| 2026-12-17 | `8d6cf9f` | M6-7a | [Named and heterogeneous bindings](../../Sonatina/Checks/Frontend.lean), [two-target result agreement](../../Backend/Checks/CrossTarget.lean) and [scalar Stele elaboration](../../Frontend/Stele/Elaborate.lean). `P3-08` remains partial. |
| 2026-12-17 | `e3ba4e0` | M6-7b | 0.0.x [runtime proofs](../../ROADMAP.md#pinned-runtime-refinement-m6-7b) cover trailing calldata and both permissions. [Replay](../../scripts/check_axioms.lean) follows bridge dependencies. `P3-08` remains partial. |
| 2026-12-17 | `c5b3cde` | M6-7c | 0.0.x [automatic certificates](../../ROADMAP.md#automatic-runtime-certificates-m6-7c) cover checked expressions, framed scalar writes, static violations and diverging loops. Deployment and dynamic ABI support keep `P3-08` partial. |
| 2026-12-17 | `fe92ff6` | M7-1 | [ERC20](../../ROADMAP.md#erc20-runtime-and-compiler-comparison-m7-1) covers all six transitions, guarded subtraction and nested mappings. P3-08 remains partial through deployment and dynamic ABI work. |
| 2026-12-17 | `e22c154` | CI | [Verification](../../scripts/verify.py) prunes restored orphan artifacts before the CI build and rejects any remaining orphans after the build. |
| 2026-12-17 | `792d96d` | M7-2 | [Constructor and runtime proofs](../../ROADMAP.md#deployment-and-immutable-runtimes-m7-2), [joint account refinement](../../EvmBridge/Accounts.lean) and [EIP-170 admission](../../Backend/Evm/Driver.lean). P3-10 is closed. P3-08 remains partial. |
| 2026-12-17 | `cfad514` | M7-2.5 | P1-12 and P2-25 closed. [Static and mutable execution](../architecture/verification.md) share one lowering. [Replay profiling](kernel-replay.md) covers every partition. |
| 2026-12-17 | M7-3 (post-`cfad514`) | M7-3 | [Message calls and control flow](../../ROADMAP.md#external-messages-and-control-flow-m7-3) cover Caller, SimpleAuction and the control fixture. Dynamic memory remains in M7-4. |
