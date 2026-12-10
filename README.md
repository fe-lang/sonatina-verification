# Sonatina v2 design proposal

This repository contains the design of a proposed architecture for Sonatina v2
formalized in Lean 4. The proposed architecture is a continuation of the
research pursued in _FY24-1818: Enhancing Security, Efficiency, and Robustness
of Sonatina IR Design through Formal Verification_ research grant awarded by
the Ethereum Foundation in Q4 2024.

The proposal revisits Value State Dependence Graphs (VSDGs) through polynomial
interfaces and premonoidal string diagrams. Its central problem is
sequentialization: turning program dependencies into efficient executable code
by choosing operation order, control flow, sharing, duplication, and storage.

The working hypothesis is that separating unordered dependence structure from
explicit polynomial control-flow realizations (`Int(Poly_*)` and `Para_×`) can
make sequentialization compositional and target-aware, retaining VSDG's
optimization freedom while providing systematic operations for constructing and
comparing sequential implementations.

## Documentation map

| Document | Role |
| --- | --- |
| [ARCHITECTURE.md](ARCHITECTURE.md) | Three-layer IR design, dual-axis dependent separation logic, library boundaries, and guardrails |
| [docs/roadmap.md](docs/roadmap.md) | Milestone status (`M1`–`M6` done, `M7` active) and post-M7 programme (`M8`–`M12`) |
| [HANDOFF.md](HANDOFF.md) | Current checkpoint, milestone status, and locked-in design decisions |
| [AGENTS.md](AGENTS.md) | Constructivity rules, library boundaries, Lean 4 performance traps, and verification workflow |
| [docs/API.md](docs/API.md) | `Prelude` API overview and conventions |
| [docs/optimizations.md](docs/optimizations.md) | Optimization design note: VSDG, polynomial, separation-logic, and EVM passes + certified search |
| [NOTES.md](NOTES.md) | Research observations (`N1`–`N8`) and Lawrence / Stele / EVM source contracts |

## Libraries

| Library | Role | Axiom dependencies |
| --- | --- | --- |
| `Prelude` | Type-valued identity, decisions, indexed data, relations/loops, `PRSA`, containers, `DepPoly`/`FreeDep`, machines, and the constructive frame rule ([docs/API.md](docs/API.md)) | None |
| `Prelude.Eq` | Conversion between Lean `Prop` equality and `Identity` (opt-in; not in `import Prelude`) | None |
| `Prelude.Axiom` | Optional function extensionality (opt-in; not in `import Prelude`) | `Quot.sound` |
| `Sonatina` | Layer 1 RVSDG, Layer 2 `Int(Poly_*)` + `Para_×`, Layer 3 Rouvoet co-contextual EVM bytecode & verified bytecode, constructive state/control separation, and MiniStele | None (executable & `Type`-valued evidence) |
| `Frontend` | Translation from EquiVM's Stele AST to MiniStele and EVM code, with differential checks against `Stele.Interp` | None (executable) |
| `EvmBridge` | End-to-end proofs of the backend machine, functions, and Stele transitions against EVMLean's `Ξ` (`Prop`) | EVMLean and Mathlib |

## Module map

Detailed specifications and theorem lists live in each module's header docstring.

### `Sonatina` — Layer 1 (Dependence IR) & Layer 2 (`Int(Poly_*)` + `Para_×`)

| Module | Summary |
| --- | --- |
| `Signature`, `ListNat`, `Semantics`, `Word`, `EvmOps` | Signatures with linear `Eff` tokens, shared axiom-free list/`Nat`/Boolean/option facts, partial-map/footprint operational semantics, 256-bit word arithmetic, and the `evmSig` / `evmOpSem` EVM operation layer |
| `Rvsdg`, `Sequential`, `Scoped` | Unordered RVSDG regions (`op`, flat pure `select`, `γ`, `θ`), sequential schedule runs (`RunSeq`), and scope invariants (`ScopedAt`) |
| `Wiring`, `Iteration`, `Trajectory`, `Control` | Layer 2 `Int(Poly_*)` + `Para_×` open wiring diagrams, exact trace, `ExitRel`/`ThetaRun`, relational runs (`Runs`/`Stops`), and control combinators |
| `Schedule`, `Plan`, `Proceduralize`, `Certify` | Straight-line schedule certification, live-bypass + `∇` tail-sharing plans, demand-driven proceduralization, and direct Layer 2 symbolic verification (incl. `NOTES.md` N2) |
| `Lowering`, `Sharing`, `Motion`, `LoopForms`, `Cost` | Region lowering (`lowerRegion`), certified diagram-homomorphism sharing/per-loop unfolding (`share`, `unpeel`, `unroll2`), Layer 1 code motion, Lawrence Figs. 5.8–5.10 realizations, and register/EVM cost models |
| `LoopSimulation`, `DiagramRun`, `SharingRun`, `DiagramContract` | Simulations of loop bodies (`StepSim`, `StepSim.run` by `Loop.elim`, `refl`, `trans`); the runs of a diagram as `Prelude.Loop` of its step function (`step`, `Stepped`, `Run`, `runner`) with `Prop` bridges to `Trajectory` (`runs_iff_run`, `stops_iff_run`); homomorphisms as step simulations and the runs of `share`/`unpeel`/`unroll2` (`shareRun`, `unpeelRun`, `unroll2Run`); the run contract (`runSpec`) parametric in `(CVal, enc)`, `(CSt, Rel)`, and a call condition `Q`, with the passes as `VerifiedImpl`s (`shareVerified`, `unpeelVerified`, `unroll2Verified`, `shareThenUnpeel`) |
| `ControlRun`, `RegionRun`, `RegionContract` | Constructive Layer 2 control-combinator runs (`DiagRun`, `wireRun`, `opBoxRun`, `branchRun`, `seqRun`, `iterateRun`, `condRun`), `Type`-valued Layer 1 RVSDG runs (`ThetaRunT := Prelude.Loop`, `RunAtT`, `RunT`, `runnerAtT`), `lowerRegionRun` forward simulation into Layer 2, `Free` bridge (`runAt1ToFree`), and target-independent Layer 1 → Layer 2 `VerifiedImpl` (`Region.runSpec`, `Region.lowerRegionVerified`, `Region.lowerThenShare`) composing end-to-end with Layer 2 and Layer 3 via `VerifiedImpl.trans` |

### `Sonatina` — Constructive separation logic (`Prelude` `PRSA` + `Frame`)

| Module | Summary |
| --- | --- |
| `OperationMachine`, `StateSeparation` | `OpSem` as `Prelude.Container.Machine` on total/partial states, `Outcome ≅ Halt ⊕ α`, `PMap` PRSA locality and framing |
| `HeapMachine`, `IteratedSeparation`, `EvmSeparation`, `ScheduleCongruence` | Dynamic storage `Heap.machine` (`i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j`, guarded store/load commutation), Reynolds `Stars`/`Others`, `Layout.Holds` storage framing, `Free.Congruence` up to `PRSA.Eqv` (`eqvCongruenceOn`, `eqvRequestGuarded`, `localCommute`, `partialCommute`, `heapStoreStoreCommute`), and general topological-schedule independence (`schedulesEqv`) |
| `KernelCompare` | `kernel_rfl` and `kernel_exact` tactics delegating identity/equality checks directly to the Lean kernel under default limits |

### `Sonatina` — Layer 3 (Rouvoet co-contextual bytecode & EVM lowering)

| Module | Summary |
| --- | --- |
| `Label`, `LabelLink`, `LabelRoute` | Bag-based label interfaces `K = (E, I)`, four-relation `Comp` PRSA (Rouvoet–Krebbers–Visser POPL 2021), environment transport, and entry/exit routing |
| `Listing`, `Bytecode`, `ListingTypedForm` | Target signature (`Target`), listings with `Point.ret` return points, intrinsically typed co-contextual `Bytecode` (`IStar`), `ofListing`, erasure, and closed-only resolution |
| `FragmentLink`, `VerifiedBytecode`, `BytecodeFrame`, `ChainPositions`, `BytecodePositions`, `BytecodeContract` | Open-fragment linking via `Prelude.Loop`, `VerifiedPoint`/`VerifiedBytecode`, state-framed bytecode (`VerifiedBytecode.star`), Bekić flattening (`Chain.toChain`), `Type`-valued position-level steps (`Chain.advance`, `Bytecode.Goes`, `VerifiedBytecode.goes_straight`), and the run contract of bytecode (`Bytecode.runSpec`) |
| `EvmCode`, `EvmMachine`, `EvmTarget`, `EvmProgram`, `EvmLayout`, `EvmPlacement` | EVM opcodes (incl. `MLOAD`, random-access word-aligned `MSTORE`, slice `RETURN`)/encoding/jump targets, executable opcode machine with `activeWords` and exact gas bounds, `evmTarget` (incl. `evmRetPost`), in-place `shuffle` and spill-aware `spillShuffle` synthesizers, storage layout checks, and code placement |
| `EvmStructural`, `EvmStructuralSound`, `EvmPushWord`, `EvmStackRun`, `EvmSpill`, `EvmPositions`, `EvmLayoutHeap`, `EvmVerifiedOperations`, `EvmOpCodeSound` | PC-free structural EVM semantics over a local product `PRSA` on `List Nat × (Heap Nat Nat × Heap Nat Nat)` (`evmSemanticsLocal`), `closed_adequate` to `EvmMachine`, axiom-free `PUSH` width arithmetic, `Type`-valued `StackRun` (`runSymStackRun`) and `MemStackRun` (`MemCells`, `spillShuffleRun`, `PointsAt.goes_spillShuffle`), `PointsAt.goes_*`, `Layout.Framed`, all 16 `Type`-valued `VerifiedOp`s over `Layout.Holds`, framed `Type`-valued `OpCode.Sound`, `evmLowerVerified`, `evmShareThenLower`, and machine projections |
| `EvmLower`, `EvmLowerEquations`, `EvmLowerSound`, `EvmLowerContract` | Layer 2 → EVM listing lowering with `Para_×` `Point.ret` shared returns, boundary-window spilling (`K = 0` fast path for `maxLive ≤ 16`, `W = 12` window and `K = max 1 (2 * maxSpill)` spill slots for `maxLive > 16`), and `listingOk`; `PSigma`-valued lowering equations; zero-axiom `StepSim` forward simulation over framed spill memory (`StepView`, `BoxesAt.stepSim`, `lowerDiagram_run`, `EvmLower.Ends`); verified contract (`lowerVerified`, `LowerCond`, `lowerDiagramVerified`, `shareThenLower`); and `Prop` projections into `closed_adequate` |
| `EvmFallthrough`, `EvmFallthroughSound`, `EvmFunction`, `EvmFunctionSound` | Adjacent jump/label fallthrough elision with stack-typed gas-monotone simulation, and full calldata/spill/return/revert entry-exit wrapper (`compileFunction`, `compileDiagram`, `loadVarsK`, `returnVarsK`, `RETURN (32 * K) (32 * r)`) |

### `Sonatina` — MiniStele & `Checks/`

| Module | Summary |
| --- | --- |
| `MiniStele`, `MiniSteleCompile`, `MiniSteleSound`, `MiniSteleLower` | Independent MiniStele source semantics (wrapping 256-bit words, slots, arrays, reverts, loops), compilation to Layer 1, soundness, and lowering to Layer 2 |
| `Sonatina.Checks.*` | 27 kernel-checked test and `#print axioms` audit modules (`M1`–`M3`, `LoopForms`, `DiagramRun`, `RegionContract`, `ScheduleCongruence`, `MiniStele`, `EvmMachine`, `Label`, `Bytecode`, `EvmSpill`, `EvmLower`, `EvmLowerSim`, `EvmLowerContract`, `EvmLowerStructural`, `EvmFallthrough`, `EvmFunction`, `EvmFunctionSound`, `EvmCost`, `StateSeparation`, `EvmSeparation`, `VerifiedBytecode`, `BytecodeFrame`, `EvmStructural`, `EvmStorageFrame`, `EvmVerifiedOperations`) |

### `Frontend` and `EvmBridge`

| Module | Summary |
| --- | --- |
| `Frontend.Stele`, `Frontend.StorageLayout`, `Frontend.Compile` | Zero-axiom EquiVM Stele → MiniStele elaboration, Solidity storage layout check (`elabLayout_ok`), and end-to-end `compileTransition` |
| `Frontend.Checks.*` | `Functions`, `Agreement` (differential checks vs `Stele.Interp`), and `Compile` |
| `EvmBridge.Machine`, `EvmBridge.Function`, `EvmBridge.Transition` | Real `Ethereum.EVM.Ξ` soundness (`Xi_ends`, `function_Xi_returns`, `transition_Xi_returns`, plus revert/short-calldata/gas-sufficiency theorems and whole-account storage framing) |
| `EvmBridge.Checks.*` | `Machine`, `Cost` (real `Ξ` gas table for all 13 loop/Fig. 5.7 programs), and `Transition` (three-way `Ξ` / `Stele.Interp` / MiniStele checks on `demo` and the 20-variable `wideContract`) |

## Status and archive

Milestones `M1`–`M6` are complete and verified; see [HANDOFF.md](HANDOFF.md) for the milestone summary, locked-in design decisions, and post-M6 backlog.

The earlier ANF-based `Draft` / `Frontend` feasibility probe and prior design
documents (`CONCEPT.md`, `PLAN.md`, `docs/DESIGN.md`, and
`outputs/compiler-architecture.md`) are archived on the `archive/draft-anf`
branch.

## Build and verification

Lean 4.29.0 is pinned in `lean-toolchain`.

```sh
python3 scripts/audit.py          # static constructivity, boundary, and orphan check (<1s)
python3 scripts/guarded_build.py  # memory- and timeout-guarded `lake build` (all 5 libraries)
```

## LLM Disclosure

The current materials use LLMs to formalize the current proof of concept under
the direction of the author. Once sufficient evidence has been produced it will
be prudent to pursue a hand-written formalization of the design, as an author
must be responsible for the correctness of the design and its formalization.
