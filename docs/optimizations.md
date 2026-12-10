# Optimization Design Note

This note maps VSDG/RVSDG, polynomial, separation-logic, and EVM optimizations
to their algebraic mechanisms and constructive validators in Sonatina v2.
Milestone status and scheduling live in [docs/roadmap.md](roadmap.md); layer
definitions and guardrails live in [ARCHITECTURE.md](../ARCHITECTURE.md).

---

## Core principle: untrusted search + constructive validation

Heuristic optimization search (e-graphs, ILP, beam search, cost-guided
schedulers, stack/spill synthesizers) stays outside the trusted proof burden.
Every layer boundary exposes a small, zero-axiom constructive validator:

- **Layer 1 rewrites:** `passVerifiedEqv` (`StateEqv` + `PureRule`, `NonStopping`, `GlobalStateSlot`, `swapAdjacentRun`).
- **Layer 1 → Layer 2 demand/motion:** `Plan.verify` (`Sonatina.Proceduralize`), `WiringDiagram.certifyPure` (`Sonatina.Certify`), and constructive `Motion.hoistTheta`.
- **Layer 2 sharing & unfolding:** `homCheck` / `StepSim` (`Sonatina.Sharing`, `Sonatina.SharingRun`, `Sonatina.DiagramContract`).
- **Layer 3 shuffles, spilling, & typing:** `StackRun` (`Sonatina.EvmStackRun`), `MemStackRun` (`Sonatina.EvmSpill`), and `Bytecode.ofListing` (`Sonatina.Bytecode`).
- **Cross-layer composition:** `VerifiedImpl.trans` (`Prelude.Container.Verified`).

Any candidate rejected by a validator falls back to the baseline realization without compromising soundness.

---

## 1. Layer 1 (RVSDG + flat pure `select` + linear `Eff` tokens)

| Optimization | Algebraic mechanism | Constructive validator / pass |
| --- | --- | --- |
| **GVN / CSE** | Hash-consing pure DAG nodes inside a region (no dominance tree; pure values are copyable/discardable). | `passVerifiedEqv` (pure node equivalence) |
| **Dead-code elimination & `γ`/`θ` port pruning** | Backward reachability from region outputs; dead pure nodes, unused `select` arms, unused `γ`/`θ` parameters, and unused outputs (`projectOuts`) drop structurally. | `passVerifiedEqv` + `NonStopping` |
| **Constant folding & algebraic identities** | Local pure DAG rewrites (including wrapping 256-bit identities and range-invariant simplifications). | `passVerifiedEqv` + `PureRule` (with preserved `ValInv`) |
| **Region inlining & specialization** | Splicing a callee's `λ`-region into a call site and simplifying against known arguments. | Interprocedural `Region.runSpec` `VerifiedImpl` |
| **Loop-invariant code motion (`hoistTheta`)** | Moving an invariant op out of a `θ`-region (speculative when pure & non-stopping; peel-guarded otherwise). | `Sonatina.Motion` + constructive `ThetaRunT` lift |
| **Software pipelining (`rotateTheta`)** | Rotating a `θ`-loop body across the loop latch. | `Sonatina.Motion` |
| **Conditional speculation (`hoistGamma`)** | Hoisting a pure non-stopping op above a `γ`-region. | `Sonatina.Motion` |
| **Global-state storage/memory rewrites** | Román–Sobociński global-state laws (`get-get`, `put-get`, `put-put`, `get-put`, `get-discard`, in `Prelude.Container.Runtime`): redundant `SLOAD` elimination, store-to-load forwarding (including same-index `astore`→`aload`), and dead `SSTORE` elimination. | `passVerifiedEqv` + `GlobalStateSlot` |
| **Guarded alias reordering & `θ`-loop storage register promotion** | Dynamic separation (`i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j`, `Sonatina.HeapMachine`) commutes `sstore(i, v)` past `sload(j)` and promotes a hot storage slot out of a `θ`-loop (`SLOAD` before loop → stack updates → single `SSTORE` after loop; zero-iteration safe inside `γ`+`θ`). | `HeapMachine` commutation + `promoteThetaSlot` (`GlobalStateSlot`) |

---

## 2. Layer 1 → Layer 2 sequentialization (`Int(Poly_★)` + `Para_×`)

| Optimization | Algebraic mechanism | Constructive validator / pass |
| --- | --- | --- |
| **Demand-driven proceduralization & `γ`-ordering** | Pure `select` subgraphs lower into speculative, duplicating, or call-by-need Layer 2 wirings, choosing branch order and speculation depth by path cost (Lawrence Ch. 3). | `Plan.verify` (`Sonatina.Proceduralize`) |
| **Stack-aware instruction scheduling** | Operations on disjoint `Eff` tokens or separated storage keys have no dependence edge in Layer 1; permuting them minimizes live stack depth, `DUP`/`SWAP` count, and spill traffic. | `ScheduleCongruence.schedulesEqv` (`Free.Congruence` up to `PRSA.Eqv`) and checked adjacent-swap lists (`swapAdjacentRun`) |
| **Rematerialization vs. spilling** | Layer 1 preserves pure producer DAGs while Layer 2 exposes exact live tuples `Aᵢ`, allowing cheap pure values (`PUSH`, `ADD`, `CALLDATALOAD`) to be recomputed rather than spilled. | `WiringDiagram.runSpec` / `MemStackRun` |

---

## 3. Layer 2 (`Int(Poly_★)` + `Para_×` open control-flow wirings)

In Layer 2, value reuse, tail merging, block outlining, and loop cuts inhabit one routing representation and share one homomorphism/simulation framework:

| Optimization | Algebraic mechanism | Constructive validator / pass |
| --- | --- | --- |
| **Value reuse sharing** | Backward port maps copy and route live values to multiple consumers. | `WiringDiagram.certifyPure` (`Sonatina.Certify`) |
| **Tail sharing (`∇`)** | Forward case merging collapses identical continuations across branches without duplicating code. | `Sharing.share` + `homCheck` (`Sonatina.SharingRun`) |
| **Code-size outlining (`Para_×`)** | Bypass polynomials `Mᵢ` carry stored continuations (`ret k` return labels, emitted as `Point.ret`), letting one shared block serve mismatched continuations under the 24 KB EIP-170 cap (Lawrence Ch. 5). | `BypassMerge` `StepSim` + `Target.RetTyped` |
| **Per-loop unfolding (`unpeel`, `unrollK`)** | Selective box-set unfolding (`Sharing.unfold`, `Unfolding.andThen`) lets each loop independently choose rolled, unpeeled, or unrolled form (Lawrence §5.4). | `homCheck` / `SharingRun` (`unpeelVerified`, `unroll2Verified`, `unrollK`) |
| **Boundary permutation coalescing (`Int(Poly_★)` 2-cells)** | Permuting live-value tuples `Aᵢ` at `∇` merges and loop headers is a semantically free boundary isomorphism that eliminates stack shuffles across incoming routes. | `StepSim` (`Sonatina.LoopSimulation`) |
| **Loop fusion & fission** | Combining or splitting adjacent `θ`-regions with compatible iteration structure and disjoint `Eff` tokens. | `Region.runSpec` `VerifiedImpl` |

---

## 4. Layer 3 (Rouvoet co-contextual `Bytecode` & EVM lowering)

| Optimization | Algebraic mechanism | Constructive validator / pass |
| --- | --- | --- |
| **In-place stack-shuffle synthesis** | Surplus-first `DUP`/`SWAP`/`POP` permutation synthesis keeping peak depth ≤ `max n m` (up to all 16 stack slots). | `runSymStackRun` / `StackRun` (`Sonatina.EvmStackRun`) |
| **Verified memory spilling** | Boundary-window spilling (`K = 0` fast path for `≤ 16` live values; `W = 12` window and staging slots for `> 16`, extensible to liveness-colored slots) framed disjoint from storage and return buffers via product `PRSA`. | `runMemSymRun` / `MemStackRun` (`Sonatina.EvmSpill`) + `VerifiedBytecode.star` |
| **Trace block layout & fallthrough maximization** | Commutative/associative `Intf` `PRSA.Star` lets blocks reorder to maximize fallthroughs and eliminate `PUSH2 addr; JUMP` + unused `JUMPDEST`, guarded by loop-edge cost. | `Bytecode.closedOf` + gas-monotone simulation (`Bytecode.runSpec` in M8) |
| **Jump threading & dead-block removal** | Redirecting jumps-to-jumps and removing unreachable blocks and unreferenced `JUMPDEST`s. | `Bytecode.closedOf` + `EvmListingOptSound` (`Bytecode.runSpec` in M8) |
| **Minimal `PUSH` sizing & local EVM peepholes** | Shortest `PUSH0`–`PUSH32` encoding (`Sonatina.EvmPushWord`), commutative `SWAP1; ADD/MUL/EQ`, `PUSH0; EQ → ISZERO`, `ISZERO; ISZERO; IFTRUE`, `DUP`/`PUSH; POP`, `SWAP1; SWAP1`, and `JUMPI` branch inversion. | `EvmPushWord` + `EvmListingOptSound` |

---

## 5. Multi-objective cost guidance (EVM gas vs. bytecode size)

On the EVM, optimizing solely for dynamic gas (aggressive unrolling, duplication, inlining) can breach EIP-170's 24 KB deployed-code limit, while optimizing solely for code size (heavy `Para_×` outlining, rolled loops) increases runtime gas.

The search driver (`OptObjective := { gasWeight, sizeWeight, maxBytes, loopWeight }`) scores every candidate on **actual post-fallthrough + post-spill bytecode**:
- **Static objective:** deployed bytecode size (`(encode code).length`, enforcing the hard `≤ maxBytes` EIP-170 cap), governed by `∇` tail sharing, `Para_×` outlining, and rolled loops.
- **Dynamic objective:** loop-depth-weighted opcode, shuffle/spill, memory-expansion, and storage (`SLOAD`/`SSTORE`) gas, governed by storage promotion, `γ`-ordering, stack-aware scheduling, boundary coalescing, and hot-loop unfolding.
- **Monotonic non-regression:** baseline candidates (`tableOrder`, unoptimized/unrolled=1, plain `fallthrough`) remain in every search pool so accepted transformations never regress the active objective.

---

## References

- A. C. Lawrence, *Optimizing Compilation with the Value State Dependence Graph*, University of Cambridge Technical Report UCAM-CL-TR-705, 2007.
- N. Reissmann, J. C. Meyer, H. Bahmann, M. Själander, *RVSDG: An Intermediate Representation for Optimizing Compilers*, ACM TACO 17(1), 2020.
- M. Román, P. Sobociński, *String Diagrams for Premonoidal Categories*, arXiv:2305.06075, 2023.
- K. Kondyrev, D. I. Spivak, *The Compact Double Category `Int(Poly_★)` Models Control Flow and Data Transformations*, arXiv:2509.05462, 2025.
- A. Rouvoet, R. Krebbers, E. Visser, *Intrinsically Typed Compilation with Nameless Labels*, POPL 2021.
- C. B. Aberlé, *Compositional Program Verification with Polynomial Functors in Dependent Type Theory*, arXiv:2604.01303, 2026.
