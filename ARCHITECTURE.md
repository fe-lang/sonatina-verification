# Sonatina v2 Architecture

Sonatina v2 is a formally verified, multi-frontend, multi-backend compiler
infrastructure designed as a spiritual successor to Alan Lawrence's Value State
Dependence Graph (VSDG, 2007), targeting **Fe** and the Ethereum ecosystem
(with **EVM** as the primary backend, **EquiVM** as a formal reasoning bridge
and differential oracle, and secondary targets such as **RISC-V** to enforce
target independence).

Its central design decision is to **separate unordered dependence structure from
explicit control-flow realizations and target-level bytecode**, while unifying
all three layers under one constructive, zero-axiom **dependent separation
logic** in Lean 4:

```text
Frontends (Fe MIR / Sonatina v1 IR; EquiVM Stele oracle)
   │   raw AST ingestion → certified entry into Layer 1
   ▼
Layer 1: Dependence IR       (RVSDG + flat pure `select` + linear `Eff` tokens + `γ`/`θ`/`λ` regions)
   │   canonicalization, GVN/CSE, DCE, algebraic/global-state rewrites, storage promotion
   │   sequentialization = Layer 1 ──► Layer 2 (cost-guided, constructively certified)
   ▼
Layer 2: Realization IR      (`Int(Poly_★)` + `Para_×` open control-flow wiring diagrams)
   │   explicit schedules, branch order, tail sharing (`∇`), outlining (`Para_×`), loop cuts
   │   target-aware multi-objective cost evaluation (gas vs. bytecode size)
   ▼
Layer 3: Target Lowering     (Rouvoet co-contextual `Bytecode` + `VerifiedBytecode` → target bytes)
   │   stack/register allocation, verified memory spilling, trace layout, peepholes
   │   closed bytecode (`K.imp = []`) resolved once at the outer target bridge
   ▼
Outer Target Bridge (`Prop`)  (EvmBridge → `EVMLean` `Ξ` / EquiVM `Reasoning`; secondary targets)
```

Related documents:
- [docs/roadmap.md](docs/roadmap.md) — milestone status (`M1`–`M6` complete, `M7` active) and the `M8`–`M12` programme.
- [docs/API.md](docs/API.md) — `Prelude` foundations (`Identity`, `PRSA`, `Container`, `DepPoly`, `FreeDep`, `Frame`, `Loop`).
- [docs/optimizations.md](docs/optimizations.md) — VSDG, polynomial, separation-logic, and EVM optimization design.
- [docs/citation.md](docs/citation.md) — full bibliography, pinned external packages, and source SHA-256 provenance.
- [AGENTS.md](AGENTS.md) — constructivity rules, Lean 4 playbook, and verification workflow.

---

## Foundational formalisms

Each foundational theory owns a non-overlapping architectural role inside one
unified constructive type theory (`Prelude`):

| Reference | Role in Sonatina v2 |
| --- | --- |
| **Lawrence (2007)** & **Reissmann et al. (2020)** | Layer 1 RVSDG: unordered pure dependence DAGs, flat pure `select` demand recovery & `γ`-ordering (Ch. 3), reuse vs. tail sharing vs. stored-continuation outlining (Ch. 5), loop cuts (§5.4), and split linear state tokens (App. B.6–B.7). |
| **Román–Sobociński (2025)** | Algebraic effect semantics inside Layer 1 regions: cartesian pure subgraphs, centrality of pure operations, and local global-state equations (`get-get`, `put-get`, `put-put`, `get-put`, `get-discard`). |
| **Kondyrev–Spivak (2026)** | Layer 2 `Int(Poly_★)` + `Para_×`: polynomial boundaries `Σᵢ y^(Aᵢ)` (bridged to `Prelude.Container`), backward port maps (value reuse), forward case merges `∇` (tail sharing), bypass polynomials `Mᵢ` (`Para_×` stored continuations / outlining), traced loops, and boundary adaptations. |
| **Aberlé (2026)** | Constructive program & pass verification in `Type`: polynomial interfaces (`Container`), interaction trees (`Free`), dependent-polynomial contracts (`DepPoly`), verified computations/implementations (`FreeDep`, `ImplDep`, `VerifiedImpl`) composed via `VerifiedImpl.trans`, machines (`Machine`), and `(code, proof)` pairs (`VerifiedBytecode`). |
| **Rouvoet–Krebbers–Visser (2021)**, **Reynolds (2002)**, & **Tan–Appel (2006)** | Proof-relevant separation algebras (`Prelude.Separation.PRSA`, `∗`, `Stars`) unifying **all resource axes** — state tokens (`PMap`), dynamic storage & memory (`Heap`, `i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j`, product `PRSA`), and co-contextual label interfaces (`Intf L = (E, I)`, four-relation `Comp` over bags) — together with intrinsically typed `Bytecode` (`IStar Code`, `Target.RetTyped`), multi-entry/exit open fragments (`FragmentLink` via `Prelude.Loop`), Bekić flattening (`Chain.toChain`), and framed verified bytecode (`VerifiedBytecode.star`). |

---

## Layer 1: Dependence IR (RVSDG + flat pure `select`)

Layer 1 represents data and effect dependencies without fixing an execution
schedule for independent operations or an evaluation policy for pure
conditionals.

- **Hierarchical structured regions:** Functions (`λ`-regions in multi-function
  modules), effectful conditionals (`γ`-regions), and tail-controlled loops
  (`θ`-regions) have explicit typed value ports and linear effect tokens
  (`Signature Ty Eff`, parametric in value types, operations, and finite effect
  tokens, factored into composable dialects).
- **Unordered region bodies with flat pure `select`:**
  - Pure operations are copyable and discardable; independent pure nodes carry
    no ordering edge.
  - Pure conditionals (`select(p, a, b)`) remain flat inside the DAG so Ch. 3
    demand recovery (`γ`-ordering) and Ch. 5 speculation/sharing stay open.
  - Effectful operations and `γ`/`θ` regions thread their required subset of
    linear `Eff` tokens. Operations on disjoint tokens have no edge between them
    and commute freely under `Free.Congruence` up to `PRSA.Eqv`
    (`Sonatina.ScheduleCongruence`).
  - Operations that may trap, revert, or diverge thread an `Exit` token,
    preserving fault order structurally.
- **Constructive semantics & contracts:**
  - Runs live in `Type` (`Region.RunAtT` / `Region.RunT`) using `Prelude.Loop`
    for `θ`-loops (no clock or step index).
  - Pass contracts (`Region.runSpec`) are parametric in `(CVal, enc, CSt, Rel, Q)`
    so Layer 1 passes remain 100% frontend- and target-independent, composing
    via `VerifiedImpl.trans` and `passVerifiedEqv` (up to pointwise `StateEqv`,
    requiring no `funext`).
- **Intrinsic scope & type indexing:** Unordered dependence does *not* require
  untyped `Nat` tables. Flat stored-evidence indexing (`Prelude.Indexed`
  `Elem`/`All` for typed ports and `PRSA` for linear `Eff` tokens — avoiding
  both sequential ANF trees and generated dependent matchers) is the target
  representation inside `Sonatina.Core`, with untrusted/frontend ASTs validated
  at ingestion (probed in M8).

---

## Layer 2: Realization IR (`Int(Poly_★)` + `Para_×`)

Layer 2 represents an explicit sequential control-flow realization as a flat,
finite, inspectable open wiring diagram over typed polynomial boundaries
`P = Σᵢ y^(Aᵢ)`:

```text
Q.in + Σᵢ (Mᵢ × Pᵢ.out)  ──►  Q.out + Σᵢ (Mᵢ × Pᵢ.in) + 1
```

- **Unified control & sharing:** Value reuse (backward port maps), tail sharing
  (`∇` forward merges), stored-continuation outlining (`Para_×` bypass
  polynomials `Mᵢ`), and loop cuts (`unpeel`, `unrollK`, software pipelining)
  all inhabit one wiring representation rather than competing ad-hoc CFG passes.
- **Constructive semantics & pass certification:**
  - Diagram runs are `Prelude.Loop (Stepped ...)` in `Type` (`DiagramRun`).
  - Layer 2 transformations (tail sharing, selective per-loop unfolding,
    outlining) are certified uniformly via diagram homomorphisms / one-step
    simulations (`StepSim` → `Loop.elim`, `SharingRun`), packaged as zero-axiom
    `VerifiedImpl`s over `WiringDiagram.runSpec` (parametric in
    `(CVal, enc, CSt, Rel, Q)`).
  - Intrinsic typing via flat `Prelude.Container.Morphism` / `Fin`–`Elem`
    routing tables eliminates `Option` plumbing and extrinsic `Aligned`/`argCount`
    predicates while keeping diagrams flat and inspectable (probed in M8).
- **Cost-guided sequentialization:** Untrusted search generates candidate Layer
  1 schedules, demand realizations, sharing/outlining choices, and loop
  unfoldings, scored under multi-objective target cost models (`OptObjective`:
  dynamic gas vs. static bytecode size under EIP-170's 24 KB limit, including
  post-fallthrough and spill costs) and validated constructively by
  `Plan.verify`, `swapAdjacentRun`, `homCheck`, and `Bytecode.ofListing`.

- **The four products (not implicitly identified):** polynomial coproduct `+`
  combines control alternatives; port tensor `⊗` places values beside one
  another (whiskering keeps bypass context); discrete-case polynomial product
  `×` pairs bypass cases with box cases (`M × P`); and polynomial substitution
  `∘` composes functors. The `+` notation inherited by `Int(Poly_★)` does not
  make it cocartesian.

### Design invariants (`N1`–`N6`)

Six compiler-theory observations govern the translation from Layer 1 to Layer 3:

- **N1 (Whole-component scheduling hides admissible schedules):** Composing
  `(A; B)` and independent `C` as indivisible blocks omits `A C B`. Schedules
  must be derived from source dependencies, not an expression grammar
  (`Sonatina.Checks.M1`, `Sonatina.Checks.ScheduleCongruence`).
- **N2 (A retained value is not a retained control distinction):** A polynomial
  route chooses its destination case from its source case, never from data
  values. Sharing a box across incompatible continuations (Lawrence Fig. 5.7)
  requires an explicit `Para_×` bypass case / return tag, extra test, or static
  duplication (`Sonatina.Certify.untagged_four_op_obstruction`).
- **N3 (Equal final stores can conceal an invalid transformation):** Moving a
  state read `h` past a state-writing predicate `P` can preserve final store
  while altering the returned value. Sharing laws must guard on operation
  effects and observe returned values (`Sonatina.Proceduralize`,
  `Sonatina.Checks.M2`).
- **N4 (Exact resolution of silent routing needs finite control, not finite
  data):** Finite control bounds silent-routing cycles by the number of cases
  regardless of data types, requiring no fuel cutoff (`Sonatina.Wiring.PolyMap.traceExact`).
- **N5 (Retained positions expose a storage obligation):** A bypass keeps a
  value logically live, not physically allocated. Cost accounts must name their
  machine model (register moves vs. EVM stack `DUP`/`SWAP`/spills;
  `Sonatina.Cost`, `EvmBridge.Checks.Cost`).
- **N6 (Data incidence and operation order are different information):** Pure
  dependency incidence defines a family of admissible realizations; operation
  order is one realization choice (`Sonatina.Schedule`,
  `Sonatina.ScheduleCongruence`).

---

## Layer 3: Target Lowering & Co-Contextual Bytecode

Layer 3 lowers a Layer 2 wiring diagram to target machine code through a
target-parametric, intrinsically typed bytecode layer:

- **Target-parametric co-contextual `Bytecode` (Rouvoet–Krebbers–Visser 2021):**
  - Parameterized by `Target` (instructions, stack/register transition types
    `plainPost`/`jumpPost`/`retPost`, sizes, encoding).
  - `Bytecode ψ₁ ψ₂ K` (`IStar Code`) is indexed by pre/post machine shapes and
    co-contextual label interfaces `K = (E, I)` (linear exports `E`, relevant
    imports `I`) composed over the bag-based four-relation `PRSA (Intf L)`.
  - Dynamic returns from `Para_×` shared code use `Point.ret` / `Instr.ret` with
    explicit return-label references typed by `Target.RetTyped`, ensuring every
    dynamic jump target has a matching shape and a bound `JUMPDEST`.
  - Only **closed** bytecode (`K.imp = []`) is resolved/serialized to bytes via
    name erasure (`Bytecode.erase` → `Bytecode.resolve`), guaranteeing
    stack/register and jump-destination safety by construction.
- **Constructive structural semantics & dual-axis framing:**
  - Open fragments link cyclically via `Prelude.Loop` (`FragmentLink`,
    `Sound.link` — no clock/fuel), flattened to single-loop position execution
    by one direction of the Bekić identity (`Chain.toChain`, zero axioms).
  - `VerifiedBytecode` pairs typed bytecode with its verification in `Type`;
    `VerifiedBytecode.star` applies `Prelude.Container.Frame` (`Framed.ofLocal`,
    `LocalAt`) uniformly across every code point (plain, label, jump, return).
- **EVM backend (`Backend.Evm`):**
  - Product `PRSA` (`Heap Nat Nat × Heap Nat Nat`) separates contract storage
    (`Layout.Holds L s ∗ F`) from word-aligned / region-framed memory
    (`MemCells 0 spill ∗ MemF`, return buffer, and later dynamic linear memory /
    Keccak scratch).
  - In-place `DUP`/`SWAP`/`POP` stack-shuffle synthesis certified by `StackRun`;
    arbitrary >16 live values handled by boundary-window / liveness-colored
    spilling certified by `MemStackRun` (`K = 0` zero-overhead fast path when
    `maxLive ≤ 16`).
  - Layer 3 optimizations (fallthrough, loop-aware block reordering, jump
    threading, dead-block removal, local peepholes) and entry/exit wrapping live
    on `Bytecode.runSpec` / `VerifiedBytecode` (completed in M8), so
    `closed_adequate` translates closed structural runs to concrete machine runs
    **once** at the outer target bridge.

---

## Dual-axis dependent separation logic & verification architecture

### 1. One constructive separation logic (`Prelude.Separation` + `Prelude.Container.Frame`)
All resource reasoning uses `Prelude.PRSA` in `Type` (zero axioms, `.refl`-checked
witness elimination on arbitrary symbolic values):
- **State axis:** `PRSA.cell` + `PRSA.pi` yields `PMap` for static `Eff` tokens,
  dynamic storage `Heap Nat Nat`, dynamic memory `Heap Nat Nat`, and their
  product `PRSA`, with `DepPoly.frame`, `FreeDep.frame`, `ImplDep.frame`,
  `Evidence.frame`, `Machine.Local`, `Loop.frame`, and Reynolds `Stars`/`Others`.
  Disjointness `i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j` and `Free.Congruence` up to `PRSA.Eqv`
  justify local commutation and schedule independence without `funext`.
- **Control axis:** `PRSA (Intf L)` governs co-contextual label binding and
  composition of `Bytecode` and `VerifiedBytecode`.

### 2. Untrusted search + zero-axiom constructive validators
Optimization heuristics (schedulers, demand/sharing/unfolding search, stack &
spill synthesizers, block layout, e-graphs) are **untrusted**. Every accepted
transformation must pass a small, zero-axiom constructive validator producing
`Type`-valued evidence (`passVerifiedEqv`, `swapAdjacentRun`, `Plan.verify`,
`homCheck`/`SharingRun`, `StackRun`, `MemStackRun`, `Bytecode.ofListing`).

### 3. Single `VerifiedImpl.trans` pipeline & strict `Prop` quarantine
- **Internal pipeline (100% `Type`-valued, zero axioms):** Every compiler pass
  enters the pipeline exclusively as a zero-axiom `VerifiedImpl` (or
  `VerifiedBytecode` combinator) composing via `VerifiedImpl.trans`:
  `Frontend → Layer 1 passes → Layer 1→2 → Layer 2 passes → Layer 2→3 → Layer 3 passes + wrapper`.
- **Outer bridge (`Prop` quarantine):** Only the outer semantic adequacy and
  external-VM bridges (`closed_adequate`, `EvmBridge` against `EVMLean` `Ξ` and
  EquiVM `Reasoning`, and external frontend semantics bridges) live in `Prop` —
  with **zero `sorry`, zero `native_decide`, and zero `Lean.ofReduceBool`**.
- **Mechanical enforcement:** `scripts/audit.py` enforces zero forbidden
  keywords/raised limits, strict library import walls, axiom-guard coverage, and
  `Prop` quarantine; automated dependency checks verify that top-level
  `EvmBridge` theorems transitively flow through the composed `VerifiedImpl`
  pipeline, `VerifiedBytecode.star`, `Chain.toChain`, and `closed_adequate`.

---

## Library boundaries

Target modular Lake package structure (enforced by `scripts/audit.py`; split
completed in M8):

| Library | Imports | Role & Axiom Policy |
| --- | --- | --- |
| `Prelude` | Lean `Init` only | Frozen constructive foundations (`Identity`, `PRSA`, `Container`, `DepPoly`, `FreeDep`, `Machine`, `Frame`, `Loop`). Zero axioms. |
| `Sonatina.Core` | `Prelude` only | Frontend- and target-independent Layer 1, Layer 2, generic Layer 3 (`Bytecode`, `VerifiedBytecode`, `ChainPositions`), generic `PRSA` separation, and Pass SDK. Zero axioms on all executable defs and `VerifiedImpl`s. |
| `Backend.Evm` (and secondary `Backend.*`) | `Prelude`, `Sonatina.Core` | Target opcodes, machine, product `PRSA`, lowering, shuffle/spill synthesizers + validators, layout/peepholes, and function/contract wrappers. Zero axioms on all executable defs and `VerifiedImpl`s. |
| `Frontend.*` (`Stele`, future `Fe`) | `Prelude`, `Sonatina.Core`, frontend AST (`EquiVM` / Fe wire IR) | Independent source semantics and zero-axiom elaboration into Layer 1. |
| `EvmBridge` | `Sonatina.Core`, `Backend.Evm`, `Frontend.*`, `EVMLean`, `EquiVM`, `Mathlib` | Outer `Prop` soundness theorems against real `Ethereum.EVM.Ξ`, multi-contract / substate framing, and `solc --via-ir` benchmarks. Zero `sorry` / `native_decide` / `Lean.ofReduceBool`. |

---

## Guardrails

1. **No sequential ANF trees or `Comp` witnesses inside Layer 1.** Unordered
   dependence is structural in Layer 1, not recovered by rewriting. Flat
   intrinsic scope/type indexing (`Elem`/`All`/linear `Eff` `PRSA`) is
   encouraged; baking execution order into Layer 1 is forbidden.
2. **No untyped label assemblers bypassing Rouvoet `Bytecode` in Layer 3.**
   Jump binding, stack/register shapes, and `Para_×` dynamic return targets
   (`Target.RetTyped`) must be enforced intrinsically via `K = (E, I)` and
   `K₁ • K₂ ≃ K` with `K.imp = []` before byte serialization.
3. **No conventional `Prop` PC-simulations or `PLift`-wrapped `Prop` proofs
   inside internal compiler passes.** Every internal pass enters the pipeline as
   a zero-axiom `Type`-valued `VerifiedImpl` or `VerifiedBytecode` transform;
   `closed_adequate` runs once at the outer target bridge.
4. **No untrusted search inside the trusted proof burden.** Separate heuristic
   candidate generation from small, zero-axiom constructive validators.
5. **Keep `Sonatina.Core` strictly frontend- and target-independent.** Never
   import `Mathlib`, `EquiVM`, `EVMLean`, EVM word assumptions, or
   frontend-specific types into `Sonatina.Core`.
6. **Keep source semantics independent of compilation.** Never define a
   frontend's source contract via the emitted IR's runner.
7. **Reuse `Prelude` directly.** Never duplicate `Identity`, `PRSA`, `Container`,
   `DepPoly`, `FreeDep`, `Machine`, `Frame`, or `Loop` in compiler libraries,
   and do not extend `Prelude` without explicit approval.
