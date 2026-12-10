# Optimization Design Note

This note maps how classical VSDG/RVSDG optimizations and target-aware EVM optimizations fit into Sonatina v2's three-layer architecture, which algebraic mechanism justifies each transformation, and how untrusted search pairs with constructive validation.

See [ARCHITECTURE.md](../ARCHITECTURE.md) for the layer definitions, [NOTES.md](../NOTES.md) for the Lawrence / Stele / EVM source contracts, and [docs/API.md](API.md) for the `Prelude` foundations.

---

## Core principle: untrusted search + constructive validation

A verified optimizing compiler does not need to verify heuristic search (e-graphs, ILP, beam search, or cost-guided schedulers). Because each layer boundary in Sonatina v2 already exposes a fast, axiom-free constructive checker, optimization separates cleanly into:

1. **Untrusted candidate generation** guided by target cost objectives (e.g., EVM gas, bytecode size under the 24 KB EIP-170 limit, stack depth).
2. **Constructive validation** using the library's existing checkers:
   - Layer 1 → Layer 2 pure/demand realizations: `Plan.verify` (`Sonatina.Proceduralize`) and `WiringDiagram.certifyPure` (`Sonatina.Certify`).
   - Layer 2 → Layer 2 sharing and loop transformations: `homCheck` (`Sonatina.Sharing`, lifted constructively in `Sonatina.SharingRun` and `Sonatina.DiagramContract`).
   - Layer 3 stack shuffles and intrinsic jump/stack safety: `StackRun` (`Sonatina.EvmStackRun`) and `Bytecode.ofListing` (`Sonatina.Bytecode`).
   - End-to-end boundary composition: `VerifiedImpl.trans` (`Prelude.Container.Verified`).

Any candidate rejected by a checker falls back to the baseline realization without compromising soundness.

---

## 1. Layer 1 (RVSDG + flat pure `select` + linear `Eff` tokens)

Layer 1 keeps independent operations unordered and keeps pure conditionals flat inside region DAGs, while effectful conditionals (`γ`) and tail-controlled loops (`θ`) are structured regions.

| Optimization | Mechanism in Sonatina v2 | Status |
| --- | --- | --- |
| **GVN / CSE** | Hash-consing pure DAG nodes inside a region (no dominance tree required; pure values are copyable/discardable). | Planned (M8) |
| **Dead-code elimination (DCE)** | Backward reachability from region outputs; dead pure ops and unreachable `select` arms drop structurally. | Planned (M8) |
| **Constant folding & algebraic simplification** | Local pure DAG rewrites (including wrapping 256-bit arithmetic identities and range-guided elimination of redundant `wrap256` / overflow guards). | Planned (M8) |
| **Region inlining & specialization** | Splicing a callee's Layer 1 region directly into a call site and simplifying against known arguments. | Planned (M8) |
| **Loop-invariant code motion (`hoistTheta`)** | Moving an invariant op out of a `θ`-region (speculative hoist when pure and non-stopping; peel-guarded hoist in general). | Implemented (`Sonatina.Motion`) |
| **Software pipelining (`rotateTheta`)** | Rotating a `θ`-loop body across the loop latch. | Implemented (`Sonatina.Motion`) |
| **Conditional speculation (`hoistGamma`)** | Hoisting a pure non-stopping op above a `γ`-region. | Implemented (`Sonatina.Motion`) |
| **Global-state storage/memory rewrites** | Román–Sobociński global-state laws (`get-get`, `put-get`, `put-put`, `get-put`, `get-discard`, in `Prelude.Container.Runtime`) within a single `Eff` token: redundant `SLOAD` elimination, store-to-load forwarding, and dead `SSTORE` elimination. | Laws in `Prelude`; pass planned (M8) |
| **Guarded alias reordering & storage register promotion** | Dynamic separation (`i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j`, `Sonatina.HeapMachine`) justifies commuting `sstore(i, v)` past `sload(j)` and promoting a hot storage slot out of a `θ`-loop (`SLOAD` before loop → stack updates → single `SSTORE` after loop). | Commutation in `HeapMachine`; loop promotion planned (M8) |

---

## 2. Layer 1 → Layer 2 sequentialization (`Int(Poly_★)` + `Para_×`)

Sequentialization chooses concrete execution order, branch evaluation strategy, and live-value boundaries (`Σᵢ y^(Aᵢ)`), scored under explicit cost models (`Sonatina.Cost`: `RegStaticCost`/`RegPathCost`, `EvmStaticCost`/`EvmPathCost`).

| Optimization | Mechanism in Sonatina v2 | Status |
| --- | --- | --- |
| **Demand-driven proceduralization & `γ`-ordering** | Pure `select` subgraphs lower into speculative, duplicating, or call-by-need Layer 2 wirings (`Strategy` in `Sonatina.Proceduralize`), choosing branch order and speculation depth by path cost (Lawrence Ch. 3). | Strategies & verifier implemented; automated search planned (M8) |
| **Stack-aware instruction scheduling** | Operations touching disjoint `Eff` tokens (or separated storage keys) have no dependence edge in Layer 1. Schedule independence (`Free.Congruence` up to `PRSA.Eqv` + disjoint-footprint commutation) lets the scheduler pick an ordering that minimizes EVM stack depth and `DUP`/`SWAP` count. | Schedule seam in M5 Step 7; cost-guided scheduler planned (M8) |
| **Rematerialization vs. spilling** | Because Layer 1 preserves pure producer DAGs and Layer 2 exposes exact live tuples `Aᵢ` at every boundary, cheap pure values (constants, simple arithmetic, `CALLDATALOAD`) can be recomputed instead of kept live across deep stacks or spilled to memory. | Planned (M6 / M8) |

---

## 3. Layer 2 (`Int(Poly_★)` + `Para_×` open control-flow wirings)

In SSA/CFG compilers, value reuse, tail merging, block outlining, and loop unrolling are separate passes with phase-ordering conflicts. In Layer 2 they live in one routing representation and share one generic certification theorem (`Hom` / `SharingRun`).

| Optimization | Mechanism in Sonatina v2 | Status |
| --- | --- | --- |
| **Value reuse sharing** | Backward port maps copy and route live values to multiple consumers (`Sonatina.Wiring`, `Sonatina.Certify`). | Implemented; automated search planned (M8) |
| **Tail sharing (`∇`)** | Forward case merging (`Sharing.share`) collapses identical continuations across branches without duplicating code. | Implemented & `VerifiedImpl` (`Sonatina.Sharing`, `Sonatina.SharingRun`) |
| **Code-size outlining (`Para_×`)** | Bypass polynomials `Mᵢ` carry stored continuations (`ret k` return labels, emitted as `Point.ret`), allowing a single shared block to serve mismatched continuations. Trades a small jump overhead for bytecode size reduction under the 24 KB EVM limit (Lawrence Ch. 5). | Representation, typing, and lowering implemented; cost-driven outliner planned (M8) |
| **Per-loop unfolding (`unpeel`, `unroll_k`)** | Selective box-set unfolding (`Sharing.unfold`, `Unfolding.andThen`) lets each loop independently choose rolled, unpeeled, or unrolled form — e.g., unrolling a hot inner loop for gas while keeping a cold outer loop rolled for size (Lawrence §5.4). | Implemented for `unpeel` / `unroll2`; general factor `k` & cost driver planned (M8) |
| **Boundary permutation coalescing (`Int(Poly_★)` 2-cells)** | Permuting the live-value tuple `Aᵢ` at a merge (`∇`) or loop header is a semantically free boundary isomorphism that eliminates `DUP`/`SWAP`/`POP` traffic across incoming routes. | Planned (M6 / M8) |
| **Loop fusion & fission** | Combining or splitting adjacent `θ`-regions with compatible iteration structure and disjoint `Eff` tokens. | Planned (M8) |

---

## 4. Layer 3 (Rouvoet co-contextual `Bytecode` & EVM lowering)

Layer 3 lowers Layer 2 diagrams to intrinsically typed co-contextual bytecode (`K = (E, I)`, `PRSA.Star` over `Intf`), where stack safety and valid `JUMPDEST` binding hold by construction.

| Optimization | Mechanism in Sonatina v2 | Status |
| --- | --- | --- |
| **Optimal stack-shuffle synthesis** | Replace `EvmLower`'s uniform `DUP`-then-`POP` shuffle with a shortest `DUP`/`SWAP`/`POP` sequence synthesizer, certified constructively via `StackRun` (`Sonatina.EvmStackRun`). | Planned (M6) |
| **Verified memory spilling** | Lift the 16-slot `DUP16`/`SWAP16` reach limit by allocating spill slots framed via `Heap`/`PRSA` (`VerifiedBytecode.star`), keeping spill memory disjoint from user memory and storage. | Planned (M6) |
| **Whole-function trace layout & fallthrough maximization** | Because `Intf` composition (`PRSA.Star`) is commutative and associative, reordering blocks to maximize fallthroughs preserves intrinsic stack and jump typing while eliminating `PUSH2 addr; JUMP` pairs and unused `JUMPDEST`s. | Adjacent fallthrough implemented (`Sonatina.EvmFallthrough`); global block layout planned (M8) |
| **Jump threading & dead-block / dead-`JUMPDEST` elimination** | Generalizing `EvmFallthrough`'s `Elides` simulation to redirect jumps-to-jumps and remove unreachable blocks and unreferenced `JUMPDEST`s. | Planned (M8) |
| **Minimal `PUSH` sizing & EVM peepholes** | Shortest `PUSH0`–`PUSH32` encoding (`Sonatina.EvmPushWord`), `DUP`/`POP` cancellation, and EVM-specific opcode idioms (`ISZERO; ISZERO` folding, `SHL`/`SHR` for powers of two). | Minimal `PUSH1`–`PUSH32` implemented; `PUSH0` & peepholes planned (M8) |

---

## 5. Multi-objective cost guidance (EVM gas vs. bytecode size)

On the EVM, optimizing solely for dynamic gas (aggressive unrolling, duplication, inlining) can breach EIP-170's 24 KB deployed-code limit, while optimizing solely for code size (heavy `Para_×` outlining, rolled loops) increases runtime gas.

The polynomial architecture naturally exposes both axes in one model (`Sonatina.Cost`):
- **Static objective:** bytecode size (and deployment calldata/code-deposit gas), controlled by `∇` tail sharing, `Para_×` outlining, and rolled loops.
- **Dynamic objective:** per-path execution gas (storage `SLOAD`/`SSTORE`, `JUMP`/`JUMPI`, stack shuffles, memory expansion), controlled by storage promotion, `γ`-ordering, stack-aware scheduling, boundary coalescing, and hot-loop unrolling/unpeeling.

An M8 driver can search this Pareto frontier (e.g., per-function budget allocation between hot and cold regions) and validate every accepted transformation through `Plan.verify`, `homCheck`, `StackRun`, and `Bytecode.ofListing`.

---

## References

- A. C. Lawrence, *Optimizing Compilation with the Value State Dependence Graph*, University of Cambridge Technical Report UCAM-CL-TR-705, 2007.
- N. Reissmann, J. C. Meyer, H. Bahmann, M. Själander, *RVSDG: An Intermediate Representation for Optimizing Compilers*, ACM TACO 17(1), 2020.
- M. Román, P. Sobociński, *Premonoidal Categories and Algebraic Effects / Effectful Categories*, 2025.
- K. Kondyrev, D. I. Spivak, *The Compact Double Category `Int(Poly_★)` Models Control Flow and Data Transformations*, 2026.
- A. Rouvoet, R. Krebbers, E. Visser, *Intrinsically Typed Compilation with Nameless Labels*, POPL 2021.
- C. B. Aberlé, *Compositional Program Verification with Polynomial Functors in Dependent Type Theory*, arXiv:2604.01303, 2026.
