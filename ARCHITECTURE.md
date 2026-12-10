# Sonatina v2 Architecture

Sonatina v2 is a compiler intermediate representation designed as a spiritual
successor to Alan Lawrence's Value State Dependence Graph (VSDG, 2007), with
`Stele → Sonatina IR → EVM` as its motivating pipeline.

Its central design decision is to **separate dependence structure from
control-flow realizations** rather than forcing both into a single syntax:

```text
Frontend (Stele)
   │
   ▼
Layer 1: Dependence IR       (RVSDG + flat pure `select` + finite linear `Eff` tokens)
   │   canonicalize, CSE/GVN, DCE, algebraic/state rewrites, demand & sharing analysis
   │   sequentialization = Layer 1 ──► Layer 2 (cost-guided)
   ▼
Layer 2: Realization IR      (`Int(Poly_*)` + `Para_×` open control-flow wiring)
   │   explicit branch order, schedules, tail sharing (`∇`), bypass tags (`Para_×`), loop cuts
   │   target cost comparison (register machine baseline; EVM stack model)
   ▼
Layer 3: Target Lowering     (Rouvoet co-contextual EVM bytecode → EVMLean / register machine)
       physical layout assignment, merge coalescing, intrinsically typed jump/stack bytecode
```

[NOTES.md](NOTES.md) retains the research observations (`N1`–`N8`) and the
concrete Lawrence (Figures 5.6, 5.7, §5.4) and Stele/EVM source contracts.
[docs/API.md](docs/API.md) documents the `Prelude` library.

---

## How the reference formalisms fit

Each foundational paper owns a specific architectural role rather than
competing to be the sole IR syntax:

| Reference | Role in Sonatina v2 |
| --- | --- |
| **Lawrence (2007)** | The compiler problem: VSDG/RVSDG dependence structure, pure demand & `γ`-ordering (Ch. 3), reuse vs. tail sharing (Ch. 5, Figs. 5.2, 5.6, 5.7), loop cuts (§5.4), and split state chunks (App. B.6). |
| **Román–Sobociński (2025)** | Semantics inside every Layer 1 region: pure cartesian DAG + linear runtime wire(s) (`R`), centrality of pure operations, and algebraic global-state laws (`get-get`, `put-put`, `put-get`, `get-put`, `get-discard`). |
| **Kondyrev–Spivak (2026)** | Layer 2 (`Int(Poly_*)` + `Para_×`): polynomial control/data boundaries `Σᵢ y^(Aᵢ)`, tail sharing (`∇`), reuse routing (backward port maps), stored continuations / branch tags (`Para_×` bypasses), traced loops, double-category boundary cells, and operational trajectories. |
| **Aberlé (2026)** & **Reynolds (2002)** | Operational partial-state separation algebra (`(Σ, •, ε)`, separating conjunction `∗`, small-footprint framing `{P} op {Q} ⇒ {P ∗ R} op {Q ∗ R}`, and dynamic alias separation `i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j`); compositional verification at stabilized pass/module boundaries (`DepPoly`/`FreeDep`/`Machine`). |
| **Rouvoet–Krebbers–Visser (2021)** | **Required Layer 3 EVM bytecode representation**: co-contextual nameless-label `Bytecode` (`K = (E, I)`, PRSA `K₁ • K₂ ≃ K`) enforcing stack-shape safety and valid `JUMPDEST` binding by construction (and optionally builder combinators over Layer 2)—**not** the internal representation of Layer 1. |

---

## Layer 1: Dependence IR (RVSDG + flat pure `select`)

Layer 1 represents what a program computes and what depends on what, without
committing to an execution schedule for independent operations or an evaluation
strategy for pure conditionals.

### Structure

- **Regions.** Functions, effectful conditionals (`γ`-regions), and
  tail-controlled loops (`θ`-regions) are structured hierarchical regions.
  Every region has explicit typed input and output ports (values and linear
  effect tokens).
- **Unordered region bodies.** Inside each region, nodes form a concrete,
  inspectable **directed acyclic graph** (node table / typed port references,
  not an ordered ANF instruction list):
  - **Pure operations** take and produce typed values (copyable and
    discardable). Two independent pure nodes have no order between them.
  - **Flat pure `select` nodes** (`select(p, a, b)`) sit directly inside the
    DAG without creating a region boundary. Pure conditionals such as
    Lawrence's Figures 3.1, 3.2, 5.6, and 5.7 therefore stay un-sequentialized
    with no committed branch order, speculation, or duplication policy.
  - **Effectful operations and `γ`/`θ` regions** thread a parameterized finite
    set of **linear effect tokens** (`Eff : Type`).
- **Why this split (RVSDG + flat `select` vs. pure flat VSDG).**
  Making effectful `γ`-nodes and `θ`-loops structured regions makes dynamic
  state linearity (`R × (A + B) ≅ (R × A) + (R × B)`), exception/revert
  guarding (Lawrence App. B.7), and finite loop boundaries **local and
  structural**, avoiding Lawrence's global `idom`/`ipdom`/`ste(t)` dominance
  invariants (App. B.5). Keeping pure `select` flat in the DAG retains full
  Ch. 3 demand recovery (`γ`-ordering) and Ch. 5 sharing/speculation freedom
  on pure subgraphs.

### Effects and state tokens

- Layer 1 is parameterized by a finite effect-token type `Eff` (instantiated
  with a single `State` token initially, and later with e.g. static storage
  slots `Slot k`, `Memory`, and `Exit/Revert` per Lawrence App. B.6).
- Each operation declares the subset of `Eff` tokens it consumes and produces
  linearly. Operations touching disjoint tokens have no edge between them in
  the DAG and reorder freely.
- Any operation that may `revert`, trap, or diverge threads the `Exit` token,
  preserving fault ordering (Lawrence App. B.6, fn. 3).
- Within a single token, algebraic effect laws (Román–Sobociński global state)
  apply locally. Dynamic alias-dependent reordering (e.g., `sstore(i, v)` vs.
  `sload(j)` on a shared `Memory` or mapping token) is a guarded rewrite
  justified by a semantic disjointness condition (`i ≠ j`).

### Responsibilities of Layer 1

- Canonicalization, GVN/CSE, dead-code elimination, algebraic simplification,
  and local global-state rewrites.
- Pure demand analysis and `γ`-ordering / proceduralization (lowering flat
  pure `select` subgraphs into control decisions).
- Region-level transforms: pure hoisting out of `γ`/`θ`, `γ`-splitting
  (Lawrence Ch. 7), and loop-invariant motion.

---

## Layer 2: Realization IR (`Int(Poly_*)` + `Para_×`)

Layer 2 represents an **explicit sequential realization** as an open
control-flow wiring diagram over typed polynomial boundaries.

### Structure

- **Polynomial boundaries.** A boundary `P = Σᵢ y^(Aᵢ)` is a finite list of
  control cases `i`, each carrying a typed product of live value ports `Aᵢ`
  (plus the active linear `Eff` tokens threaded along control).
- **Wiring diagrams (`W` and `W'`).** Represented as concrete, finite,
  inspectable routing tables—never nested separation-logic witnesses—mapping:
  ```text
  Q.in + Σᵢ (Mᵢ × Pᵢ.out)  ──►  Q.out + Σᵢ (Mᵢ × Pᵢ.in) + 1
  ```
  - **Backward port maps** express value copying, discarding, and routing
    (reuse sharing).
  - **Forward case maps and merge `∇`** express joins and **tail sharing**
    (two paths with the same continuation entering one box/block).
  - **Bypass polynomials `Mᵢ` (`Para_×`)** retain both live values and
    control cases across a shared box—directly capturing **stored
    continuations / return tags** (Lawrence §2.4.3, §5.1, Fig. 5.2(a)).
  - **Trace on `Poly_*`** encodes feedback/loops directly, so unpeeling,
    unrolling, and software pipelining (Lawrence §5.4) are distinct traced
    wirings of the same Layer 1 `θ`-loop.
  - **Double-category cells (`Int(Poly_*)`)** represent boundary adaptations
    (e.g., coalescing or permuting live ports) and step-by-step operational
    trajectories (`thm.operational`, `thm.adequacy`).

### Sequentialization and cost modeling

Sequentialization is the **pass from Layer 1 to Layer 2** (followed by optional
Layer 2 realization rewrites). It separates:
1. **Candidate generation / search** (heuristics, demand trees, sharing
   partitions, vertex cover, or solver-assisted search),
2. **Cost evaluation** on Layer 2 boundaries under an explicit machine model:
   - *Register machine* (Lawrence's counts for Figs. 5.6 and 5.7: static ops,
     dynamic ops per path, extra registers, moves, and bypass tags),
   - *EVM stack machine* (gas, bytecode size, stack depth, `DUP`/`SWAP`
     reach, and equal stack layouts at `∇` merges),
3. **Semantic certification** that the selected Layer 2 realization refines
   the Layer 1 RVSDG.

---

## Layer 3: Target Lowering

Layer 3 lowers a chosen Layer 2 wiring diagram to target code (EVMLean
bytecode or register-machine code):
- Assigns concrete registers or EVM stack layouts to every polynomial boundary
  case `Aᵢ`.
- Inserts moves / `DUP` / `SWAP` / spills to reconcile layouts at `∇` merges
  and `Para_×` bypass boundaries.
- **Required EVM bytecode representation (Rouvoet–Krebbers–Visser 2021):**
  Layer 2 `WiringDiagram`s lower into **intrinsically typed, co-contextual
  nameless-label `Bytecode`** indexed by stack-shape transitions `⟨ψ₁ { ψ₂ ⟩`
  and co-contextual label interfaces `K = (E, I)` (linear exports `E`, relevant
  imports `I`) composed via the proof-relevant separation algebra
  `K₁ • K₂ ≃ K` (`⊔`, `∪`, `Binds`), using separation-logic combinators
  (`∗`, `Emp`, framing) to assemble jumps, `JUMPDEST`s, branches, loops, and
  `Para_×` return labels without name capture or manual label tables.
- Only **closed** bytecode (`K = ([], [])`) is resolved/serialized to raw EVM
  bytes (`List UInt8`), guaranteeing by construction that every `JUMP`/`JUMPI`
  resolves to a uniquely bound `JUMPDEST` with matching stack shape—no
  `StackUnderflow`, `StackOverflow`, or `BadJumpDestination`, and gas
  sufficiency for terminating runs (per
  [NOTES.md](NOTES.md#stele-and-evm-failure-gas-and-loops))—and verified
  against real `EVMLean` (`Ethereum.EVM.D_J`, `Xstep`, `X`).

---

## Semantics, separation logic, and verification discipline

### Two-tier state semantics

In the operational semantics, machine states form an explicit **partial-state
separation algebra** `(Σ, •, ε)` (partial commutative monoid with separating
conjunction `∗`, magic wand `−∗`, and a small-footprint Frame Rule):
- **Static separation:** token-indexed partial footprints
  `(e : Eff) → Option (Part e)` instantiate `(Σ, •, ε)`, so Layer 1 operations
  touching disjoint static `Eff` tokens commute and frame automatically without
  global-state boilerplate.
- **Dynamic separation:** partial storage/memory maps (`Key ⇀ Val`) instantiate
  `(Σ, •, ε)` under disjoint union, so `i ↦ v₁ ∗ j ↦ v₂` implies `i ≠ j` and
  justifies guarded commutation rewrites (`sstore(i, v)` past `sload(j)`) on
  shared coarse tokens (`Storage`/`Memory`).

### Verification discipline

- **Computable compiler, `Prop` proofs first.** Every IR data structure,
  interpreter, analysis, sequentializer, and lowering pass is **constructive
  and executable in `Type`** (axiom-free, no `partial`/`unsafe`/`sorry`).
  Semantic correctness proofs (`Layer 1 ⟶ Layer 2 ⟶ Layer 3` refinement,
  rewrite soundness, independent source semantics) live in **`Prop`** while
  the IR and passes are actively evolving.
- **Compositional boundary lifting (required in M5).** `Prelude` stayed frozen
  during M1–M4 and was extended in M5 with `Prelude.Separation` (`PRSA`) and
  `Prelude.Container.Frame`. Once Layer 1–3 interfaces stabilize in M4, their
  internal pass and machine boundaries **must** be lifted in **M5** into
  `Prelude`'s constructive Aberlé `DepPoly`/`FreeDep`/`Machine` layer with
  small-footprint separation framing (leaving only the Mathlib-bound
  `EvmBridge` / `EquiVM` outer edges in `Prop`).

---

## Milestones

Milestones M1–M4 are gated on concrete compiler capabilities and `Prop`
soundness proofs—not premature verification plumbing—followed by M5 lifting the
stabilized boundaries into `Prelude`'s Aberlé layer:

1. **M1 — Core Layer 1 & Layer 2 + straight-line scheduling.**
   Concrete RVSDG + `Int(Poly_*)` types, operational interpreters, and
   scheduling of straight-line DAGs with linear `Eff` tokens.
   *Exit check:* `A → B` with independent effectful `C` has **one** canonical
   Layer 1 graph and emits all 3 valid schedules (`ABC`, `ACB`, `CAB`) as
   sound Layer 2 wirings; disjoint `Eff` tokens reorder freely.
2. **M2 — Pure `select` demand recovery & proceduralization.**
   Represent **Lawrence Figures 3.1 and 3.2** as single un-sequentialized
   Layer 1 graphs; implement demand-driven proceduralization (`Layer 1 → Layer 2`)
   emitting speculative, duplicating, and call-by-need realizations with
   soundness proofs.
3. **M3 — Sharing, bypassing, and cost comparison.**
   Represent **Lawrence Figures 5.2, 5.6, and 5.7** in Layer 1; produce all 5
   native Figure 5.7 arrangements plus the `Para_×` bypass realization in
   Layer 2; validate against Lawrence's register-machine cost table in
   [NOTES.md](NOTES.md#figure-57-incompatible-sharing-opportunities-and-speculation)
   and an EVM stack cost model.
4. **M4 — Loops, separation-algebra semantics, Stele, and Rouvoet EVM slice.**
   - `θ`-loop lowering to `Int(Poly_*)` trace covering **Lawrence Figures 5.8,
     5.9, and 5.10** (rolled, unpeeled, unrolled, pipelined, and loop-invariant
     hoisting).
   - Explicit **partial-state separation algebra** `(Σ, •, ε)` + small-footprint
     Frame Rule in `Sonatina/Semantics.lean` covering both static `Eff`
     footprints and dynamic storage/mapping separation
     (`i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j`).
   - Small Stele subset with an **independent** big-step semantics proven sound
     against Layer 1, bridged from the pinned `EquiVM` `Stele` AST.
   - End-to-end Layer 2 → **Rouvoet–Krebbers–Visser co-contextual nameless-label
     EVM `Bytecode`** (`K = (E, I)`, `K₁ • K₂ ≃ K`, intrinsic stack-shape and
     `JUMPDEST` safety) → raw EVM bytes verified against real `EVMLean`
     (`Ethereum.EVM.D_J`, `Xstep`, `X`), with cost comparison.
5. **M5 — Compositional Aberlé `DepPoly`/`FreeDep`/`Machine` lifting & separation framing.**
   - Connect `Signature` / `OpSem` / `Outcome` directly to
     `Prelude.Container.runtime` and `Prelude.Container.Machine` (reusing
     `Prelude` directly; no duplicate `Container`/`Free`/`DepPoly`/`Machine`
     definitions in `Sonatina/`).
   - Build a constructive, zero-axiom **small-footprint Frame combinator on
     `Prelude`'s `DepPoly`** using the `PMap` partial-state separation algebra
     (upgrading Aberlé's `DepPoly` from Hoare logic to separation logic).
   - Lift the stabilized **Layer 1 ↔ Layer 2** and **Layer 2 ↔ Layer 3
     (Rouvoet `Bytecode`)** refinement/safety contracts into composable
     `Prelude` `ImplDep`/`DepPoly` boundary specifications composed via
     `ImplDep.trans` / `VerifiedImpl.trans` (keeping only the Mathlib-dependent `EvmBridge` / `EquiVM`
     outer edges in `Prop`).

---

## Guardrails (explicit non-goals)

- **Do not encode Layer 1 as an ordered ANF/SSA tree with interchange proofs.**
  Unordered dependence is structural in Layer 1, not recovered by rewriting.
- **Do not embed Rouvoet `K₁ • K₂ ≃ K` splitting witnesses inside Layer 1.**
  Layer 1 must remain flat and directly analyzable for CSE, demand analysis,
  and sharing search.
- **Do not bypass Rouvoet's co-contextual `Bytecode` in Layer 3 with an untyped
  symbolic-label assembler.** Jump binding and stack-shape preservation at
  every `JUMPDEST` / `JUMP` / `JUMPI` must be enforced intrinsically via
  `K = (E, I)` and `K₁ • K₂ ≃ K` before byte serialization.
- **Do not conflate static `Eff` token maps with a full partial-state
  separation algebra.** Keep `(Σ, •, ε)` explicit in the semantics layer so
  both static token framing and dynamic alias separation (`i ≠ j`) share the
  same Frame Rule.
- **Do not couple M1–M4 IR exploration to `Type`-valued run isomorphisms, and
  do not phase out `Prelude`'s Aberlé layer.** Prove soundness in `Prop` during
  M1–M4, then lift the stabilized Layer 1–3 boundaries to `Prelude`'s
  `DepPoly`/`FreeDep`/`Machine` in M5; never duplicate `Prelude`'s container or
  machine types in `Sonatina/`.
- **Do not define a frontend's source contract via the emitted IR's runner.**
  Source semantics must be independent of compilation.
