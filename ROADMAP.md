# Sonatina v2 Roadmap

## Current Baseline (`main`)

Active libraries on disk (`39` Lean files, verified with `python3 scripts/verify.py`):
- **`Prelude` & `PreludeTests`:** Container, `PRSA`, explicit-carrier `Machine`, `DepPoly`/`FreeDep`/`ImplDep`, `Loop`, and frame-rule foundations *(under active foundation audit — not frozen)*.
- **`Sonatina.Core`:** `Signature`, `Semantics`, `OperationMachine`, `StateSeparation`, `HeapMachine`, `IteratedSeparation`, and `Checks.StateSeparation`.
- **`Backend.Evm`:** `Word`, `EvmCode`, `EvmMachine`, and `Checks.EvmMachine`.

Earlier prototypes are archived locally off `main` for reference only: `archive/m6-prototype` (`f38f5a8`) and `shelf/m7.1-region-opt` (`23f64d9`).

## Open Design Gates

1. **Foundation coherence against primary literature (unfrozen `Prelude`):** Audit the four unverified seams where `Prelude` diverged from Aberlé / Rouvoet / Kondyrev–Spivak (`Machine` vs. coinductive `Mealy`/`DepMealy` + parallel sum `∥`; `Prelude.Loop` vs. `Int(Poly_★)`/`Para_×`; `PRSA` on non-functional `Intf`; `Type` vs. `Prop` proof universe).
2. **Proof-universe lock-in (`Option Y` vs `Option X`):** Empirically compare keeping `DepPoly`/`FreeDep`/`ImplDep` in `Type` (`Option Y`) against keeping `PRSA`/IR/bytecode/`Pre` proof-relevant in `Type` while placing postconditions and verification proofs in zero-axiom `Prop` (`Option X`), using isolated scratch probes before building Layers 1–3.
3. **Single Aberlé–Rouvoet 3-layer pipeline:** Compose frontend → Layer 1 (RVSDG + linear effects) → Layer 2 (`Int(Poly_★)` + `Para_×`) → Layer 3 (Rouvoet co-contextual bytecode → EVM) → `EvmBridge` cleanly with decoupled `O(N)` emission and zero `Prop` bypasses ([ARCHITECTURE.md](ARCHITECTURE.md)).

## Build Order

### 1. Foundation Coherence & Proof-Universe Lock-In *(Next)*
- [ ] **Coherence audit:** Run a focused read-only check comparing unfrozen `Prelude` against the primary papers across the four open seams above; refactor any genuine abstraction mismatch before building atop it.
- [ ] **Vertical-slice scratch probe (`Option Y` vs `Option X`):** Follow the design-fork protocol in [AGENTS.md](AGENTS.md) on one tiny slice (1 typed loop + 1 framed storage slot → Layer 2 wiring → Rouvoet nameless `Intf`/`Bytecode` → EVM execution + `O(N)` emission) against fixed positive/negative controls and erasure inspection.
- [ ] **Author lock-in:** Record the chosen `Prelude` design and proof-universe policy here before writing Layer 1–3 library modules.

### 2. Core IR & Layer 3 Lowering
- [ ] **Layer 1 & Layer 2:** Intrinsically typed structured RVSDG with linear effect footprints + behavioral schedule congruence, lowering cleanly into Layer 2 `Int(Poly_★)` + `Para_×` wiring diagrams with framed compositional correctness.
- [ ] **Rouvoet Layer 3 & EVM lowering:** Realize the Layer 3 and EVM lowering design in [ARCHITECTURE.md](ARCHITECTURE.md) (`Intf α` bag `PRSA`, decoupled `O(N)` emission, nested `.ret` stack typing, hardfork `PUSH0` config, and verified stack/spill synthesis).

### 3. Frontend & Soundness Bridge (`Frontend` + `EvmBridge`)
- [ ] **Zero-axiom `O(N)` frontend & semantics bridge:** Executable elaboration plus modular `EvmBridge` soundness vs. `Ethereum.EVM.Ξ` and `EquiVM` satisfying all contracts in [ARCHITECTURE.md](ARCHITECTURE.md), with negative kernel rejection tests.

### 4. Real-`Ξ` Parity, Scaling & Cost Calibration
- [ ] Verify end-to-end `Ξ` execution on core control-flow benchmarks (Lawrence Figs. 5.7–5.10, loops, >16 live variables with spilling, and 60+ statement / 200+ opcode scaling inputs) and calibrate the EVM cost model against `Ξ`.
- [ ] Complete a full source-to-target statement-only signature review before starting `M7+`.

## Post-Foundation Programme (`M7`–`M12`)

- **M7 — Certified VSDG optimizer & search:** Port Layer 1 rewrites, global-state laws, and `θ`-slot promotion from `shelf/m7.1-region-opt`; add stack-aware topological scheduling, loop unrolling, `Para_×` outlining, EIP-170-bounded search, block trace layout, jump threading, EVM peepholes, and `Ξ` benchmarks.
- **M8 — `solc --via-ir` benchmark harness (`scripts/bench_solc.py`):** Reproducible bytecode size and `Ξ` gas comparisons vs. `solc --via-ir --optimize`, with `EquiVM` as behavioral oracle.
- **M9 — Multi-function IR (`λ`-regions), composable dialects, region memory `PRSA`, & 2nd backend:** Whole-module RVSDG with calls/inlining, factored operation dialects, byte/region memory `PRSA`, and a minimal verified secondary backend (e.g. RISC-V-32I).
- **M10 — Whole-contract EVM surface:** ABI dispatcher/codecs, initcode, bitwise/signed/context ops, `KECCAK256` `mapping`/array key separation, `LOG0`–`LOG4`, `CALL`/`STATICCALL`, and verified ERC-20 & Vault/AMM contracts on `Ξ`.
- **M11 — Fe frontend integration & competitive codegen:** Fe MIR / Sonatina v1 → Layer 1 bridge, standalone CLI binary, liveness-colored spill slots, boundary coalescing, and validated e-graph saturation.
- **M12 — Trusted-core sign-off & `v1.0` release:** Final TCB audit of core specs and `EvmBridge` theorem statements with reproducible benchmarks and proof-carrying CI.
