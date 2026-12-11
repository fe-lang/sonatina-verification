# Sonatina v2 Architecture

Sonatina v2 separates unordered dependence analysis from sequential control-flow wiring and low-level bytecode generation across three conceptual layers, combining **Aberlé's** dependent-polynomial Hoare logic with **Rouvoet's** proof-relevant separation algebras (`PRSA`) into a **dependent separation logic** over state and control resources. Current baseline status and build order live in [ROADMAP.md](ROADMAP.md); literature bibliography and PDF SHA-256 provenance live in [CITATIONS.md](CITATIONS.md).

```text
  [planned]  Source Frontend ──(0 axioms, O(N))──► Layer 1: Structured RVSDG + Linear Effects
                                                       │  schedule equivalence / effect commutation
                                                       ▼
                                                   Layer 2: Control Wiring (Int(Poly_★) + Para_×)
                                                       │  framed polynomial composition
                                                       ▼
  [target]   EVM Machine Semantics ◄────────────── Layer 3: Co-Contextual Nameless Bytecode (Intf)
                   │
                   ▼  [planned]
             EvmBridge (Prop soundness vs. Ethereum.EVM.Ξ & EquiVM Stele semantics)
```

*Implemented today on `HEAD`:* the `Prelude` container/`PRSA`/frame core, static/dynamic effect separation machines, and `Backend.Evm` (`Word`, `EvmCode`, `EvmMachine`). Layers 1–3, the frontend, and `EvmBridge` remain open to clean-room design and verification-universe lock-in ([ROADMAP.md](ROADMAP.md)).

## Dependent Separation Logic (Aberlé + Rouvoet Synthesis)

- **Polynomial Hoare Verification + Frame Upgrade (Aberlé 2026 + Sonatina synthesis):** Aberlé (2026) formalizes interfaces (`Poly` / `Container`), interaction trees (`Free`), module implementations (`Impl`), polynomial Hoare triples `{C(a)} f(a) {D(a, -, -)}` (`DepPoly`), verified computations (`FreeDep`), verified implementations (`ImplDep`), and coinductive operational semantics (`Mealy` / `DepMealy`). To support separation framing over stateful resources, Sonatina synthesizes an explicit runtime carrier with early stop (`Container.runtime`, `Machine`) together with behavioral congruences (`Free.Congruence`) and a PRSA frame rule (`Prelude.Container.Frame`): splitting `Pre` with separating conjunction (`∗`) lets `Post`'s dependence on the precondition witness pin the untouched frame resource inside `Framed` without restating frame invariants. Whether `DepPoly`/`FreeDep`/`ImplDep` stay in `Type` or move to zero-axiom `Prop` is an open gate ([ROADMAP.md](ROADMAP.md)).
- **Proof-Relevant Separation Algebras (`PRSA`, Rouvoet et al. CPP 2020 / POPL 2021; Thesis 2021):** A `PRSA` satisfies five mandatory laws relative to `Eqv` (`idLeft`, `idLeftInv`, `comm`, lazy `assoc*`, and `resp`), omitting functionality and cancellativity.
  - *State tier (implemented):* Static linear `Eff` token maps (`PState`) and dynamic keyed cells (`Heap K V`) compose over pointwise/cell `PRSA`s, giving small-footprint framed reads/writes and disjoint-key commutation.
  - *Control tier (planned):* Bag-based co-contextual label interfaces `K = E ⥮ I` (`Intf`, lists up to permutation `≈`) compose via Rouvoet's ternary `_•_≃_` (`comp` over `Binds` + disjoint exports `⊔` + overlapping imports `∪`, proved a `PRSA` via generalized `cross-split`, inverse `cross-split`, and positivity of `⊔`/`∪`). Neither exports nor imports weaken (zero dead labels); exports never contract (`⊔`) while `Binds` allows re-export (`E' ∪ ∆ ≃ E`); imports contract freely (`∪`).

## Three-Layer Design

- **Layer 1 — Dependence IR (Structured RVSDG + Linear Effects, planned):** Reissmann-style structured region DAGs (`op`, flat pure `select`, structured `γ` conditionals, structured `θ` tail-loops) extended with finite linear effect footprints (inspired by Lawrence App. B.6's split-chunk sketch). Pure ops (`effects = []`) are freely copyable, discardable, and reorderable; effectful ops satisfy small-footprint locality. Intra-region scheduling commutes pure or disjoint-effect operations constructively via `Free.Congruence` and disjoint-location separation.
- **Layer 2 — Control Wiring (`Int(Poly_★)` + `Para_×`, planned):** Outer boundary `Q = (Q⁻, Q⁺)` and inner boxes `Pᵢ = (Pᵢ⁻, Pᵢ⁺)` are pairs of polynomials (control positions × data-slot sets). Morphisms in `W' := Para_×(Int(Poly_★))` are total `Poly`-maps:
  ```text
  Q⁻ + Σᵢ (Mᵢ × Pᵢ⁺)  ──►  Q⁺ + Σᵢ (Mᵢ × Pᵢ⁻) + 1
  ```
  where `Mᵢ = Σⱼ y^(Bᵢ,ⱼ)` are `Para_×` bypass polynomials and `+ 1` is partiality basepoint `★`. Exact Kondyrev–Spivak operators: (1) coproduct `(0, +)` (control choice; non-cocartesian tensor on `Int(Poly_★)`, inducing commutative-monoid branch merges `∇_a : a + a → a`); (2) Cartesian product `(1, ×)` (`Poly^≅`-actegory action `M × P = (M × P⁻, M × P⁺)` pairing control tags and parallel live wires via `y^A × y^B ≅ y^{A + B}`); and (3) traced operadic nesting `◦ₙ`. Operational loop execution (`Prelude.Loop` or successor trace) realizes reuse sharing, tail sharing (`∇`), outlining (`Para_×` bypasses), and loop unpeeling/unrolling constructively.
- **Layer 3 & EVM Target (`Backend.Evm` implemented; Layer 3 planned):** `Backend.Evm` provides 256-bit modular words (`Word`), big-endian `Opcode` encoding & offset indexing (`EvmCode`), and an inductive bounded-gas EVM state machine (`EvmMachine`: word-aligned memory, `activeWords`, upper-bound `gasBound`, deterministic fuel-bounded execution, `WellFormed`, `Ends.{complete,det}`). Planned Layer 3 uses Rouvoet co-contextual `Bytecode` (`IStar` over `PRSA (Intf α)`), extended beyond Rouvoet's flat JVM stack typing with nested return-PC frames, explicit hardfork `PUSH0` selection, and verified stack/spill synthesis. Because Rouvoet's nameless `_•_≃_` proofs carry the jump graph at runtime (`Assemble`), fast `O(N)` emission decouples flat indexed bytecode emission from the verification layer while semantic proofs stay erased (`Prop`) or off the executable emission path.

## Compiler-Theory Invariants (`N1`–`N6`)

1. **N1 (Dependence-first scheduling within regions):** Intra-region order follows dependence edges rather than source expression grouping; structured `γ`/`θ` boundaries stay atomic unless moved via explicit speculation, un-tail-sharing, or pipelining (Lawrence §5.5.6, §6.3.3).
2. **N2 (Values vs. control):** Wiring routes strictly on finite control positions (`P⁻`/`P⁺` and `Para_×` tags), never dynamically on runtime data values; incompatible continuations require explicit bypasses, predicate re-tests, or static duplication.
3. **N3 (Observation over stores):** Equivalence must observe returned values, ordered effect outcomes (including reverts/stops), and termination, not merely final memory or storage.
4. **N4 (Finite-position trace resolution):** Silent internal routing over finite Layer 2 positions resolves or detects dead internal cycles in `≤ |U(1)|` steps independent of data or fuel; runtime fuel/gas governs executed box fillers (contrast Kondyrev–Spivak Theorem 4.18).
5. **N5 (Logical bypasses vs. physical storage):** Layer 2 bypasses capture logical liveness only; Layer 3 lowering and cost models explicitly account for bounded EVM stack access (`DUP1..16`/`SWAP1..16`, 1024 depth), memory spills, `activeWords`, and gas.
6. **N6 (Incidence vs. order):** Layer 1 unordered dependence incidence stays strictly separated from Layer 2 control trajectories and scheduling order.

## Semantic Contracts (Lawrence, Stele, & EVM)

- **Lawrence VSDG/RVSDG & Reissmann RVSDG (UCAM-CL-TR-705; ACM TACO 2020):**
  - *IR distinction:* Lawrence defines flat VSDG (§2.6) and PDG-equivalent RVSDG (§5.5: binary `γ`-nets, `iter` nodes, partition `H`, explicit `MOV`s); Reissmann et al. (2020) defines structured hierarchical `γ`/`θ`/`λ` RVSDGs adopted in Layer 1.
  - *State linearity & exceptions (App. B.4–B.7):* Non-`γ` ops consume at most one incoming state (state `γ` takes two); chunked state (App. B.6) motivates finite effect footprints + separation logic. Structured `γ` regions prevent speculating guarded operations (App. B.7), while total EVM `DIV`/`MOD` needs explicit zero guards where source semantics revert on zero.
  - *Sharing & loop cuts (§5.2–5.4, Figs. 5.6–5.10):* Reuse sharing (`⇝ʳ`) hoists early (may speculate); tail sharing (`⇝ᵗ`) merges late (may duplicate in df-PDG; `γ` tail-sharing obeys the §5.3 same-dependants rule and disjoint speculative write registers); Figs. 5.8–5.10 unify loop unrolling, unpeeling, software pipelining, and LICM as isomorphic cuts on infinite loop trees.
- **Stele, `EVMLean`, & `EquiVM` target contracts & proof gotchas:**

| Topic | Source | Constraint / Divergence |
| --- | --- | --- |
| Arithmetic & div/mod | EquiVM `Stele/Semantics/ValueOps.lean`; EVMLean `Ethereum/UInt256.lean` | Stele `add`/`sub`/`mul` are unbounded integers and `div`/`mod`/`sdiv`/`srem` revert on zero; EVM `DIV`/`MOD` are modular and return `0` on zero, requiring explicit zero guards. |
| Exceptions & limits | EVMLean `Ethereum/{Exception,Instr}.lean`; EIP-170 | Handle `OutOfFuel`, `InvalidInstruction`, `OutOfGass`, `BadJumpDestination`, `StackOverflow`/`Underflow` (1024 depth; `DUP16`/`SWAP16`), `InvalidMemoryAccess`, and `StaticModeViolation`; enforce 4-byte selectors, unique storage/overloads, and EIP-170 `≤ 24,576` B. |
| Gas & termination | EVMLean `Ethereum/Theory/NoOutOfFuel.lean`; EquiVM `Stele/Refine.lean` | Fuel `> gas` prevents `OutOfFuel`. Because `outOfGas` trivializes refinement, `EvmBridge` soundness must prove an explicit finite gas bound `< 2^256` and backward termination preservation across loops. |
| Revert & framing | EquiVM `Stele/Semantics/Exec.lean`, `Stele/Refine.lean` | Effects before revert stay ordered; success must frame non-owner accounts, owner `nonce`/`balance`/`code`/`tstorage`, and `Substate` (`logSeries`, `selfDestructSet`, `refundBalance`, plus `STATICCALL` `I.perm = false`). |
| `EquiVM` proof traps | EquiVM `Reasoning/Memory.lean` *(in `EvmBridge`)* | **Never** apply `EquiVM` lemmas proved with `native_decide` (e.g., `Reasoning.Memory.zero_toByteArray_eq_zeroes32`). `ByteArray.zeroes` is `@[irreducible]` in `EquiVM` — rewrite via `ByteArray_zeroes_size` and `byteArray_zeroes_toList`. |

## Optimization Architecture (Planned)

Search algorithms (e-graphs, schedulers, loop unrollers, stack/spill synthesizers) remain outside the TCB. Every candidate transformation is certified constructively without axioms — state equivalence, single-location global-state laws (Román–Sobociński §4) composed across disjoint keys via separation logic, `Free.Congruence` reorderings, framed `∇`/`Para_×`/loop witnesses, symbolic spill validation, and gas-monotone peepholes — falling back to the unoptimized baseline whenever validation fails.
