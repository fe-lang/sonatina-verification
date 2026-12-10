# Sonatina v2 Roadmap

This document tracks milestone completion (`M1`–`M6`), the active milestone
(`M7`), and the post-M7 programme (`M8`–`M12`) toward a modular, verified,
multi-frontend, multi-backend compiler infrastructure for **Fe** and the
Ethereum ecosystem.

See [ARCHITECTURE.md](../ARCHITECTURE.md) for the target architecture and
guardrails, [HANDOFF.md](../HANDOFF.md) for the live checkpoint and locked-in
decisions, and [docs/optimizations.md](optimizations.md) for optimization
details.

---

## Completed milestones (`M1`–`M6`)

- **M1 — Core Layer 1 & Layer 2 + straight-line scheduling.** Unordered RVSDG
  DAGs, `Int(Poly_★)` open wiring diagrams, linear `Eff` tokens, and certified
  straight-line schedules (`ABC`/`ACB`/`CAB`).
- **M2 — Pure `select` demand recovery & proceduralization.** Flat pure `select`
  nodes, demand analysis, speculative/duplicating/call-by-need lowering, and
  `Plan.verify` covering Lawrence Figs. 3.1 and 3.2.
- **M3 — Sharing, `Para_×` bypassing, & cost models (`4744458`).** Direct Layer
  2 certification (`certifyPure`), Observation N2 obstruction proof, register
  and EVM cost models, and all Lawrence Fig. 5.7 arrangements.
- **M4 — Loops, separation semantics, Stele, & Rouvoet EVM slice (`cefc39e`).**
  `θ`-loops and certified homomorphism unfolding (Lawrence Figs. 5.8–5.10),
  MiniStele + EquiVM `Frontend`, Rouvoet co-contextual `Bytecode` over bags,
  fallthrough, and end-to-end `EvmBridge` proofs against real `Ethereum.EVM.Ξ`.
- **M5 — Constructive Aberlé + Rouvoet dependent separation logic (`26557f1`).**
  `Prelude.Separation` (`PRSA`) + `Prelude.Container.Frame`, dual-axis
  `VerifiedBytecode` + `VerifiedBytecode.star`, `Chain.toChain` (Bekić for
  `Prelude.Loop`), zero-axiom `Type`-valued `VerifiedImpl.trans` composition
  across all three layers (`RegionContract` → `DiagramContract` →
  `BytecodeContract`), `Free.Congruence` schedule independence up to `PRSA.Eqv`,
  and retirement of M4's `Prop` separation layer.
- **M6 — EVM stack allocation, shuffle synthesis, & verified memory spilling
  (`a6a3d94`, `1bd8d73`).** In-place `DUP`/`SWAP`/`POP` synthesizer certified by
  `StackRun` (−13% to −59% real `Ξ` gas), `MLOAD` + word-aligned random-access
  `MSTORE` + slice `RETURN` + exact expansion gas (`Machine.activeWords`) with
  zero `Lean.ofReduceBool`, product `PRSA` (`storage × memory`), boundary-window
  spilling (`MemStackRun`, `K = 0` fast path), and a 20-variable Stele contract
  + 18-variable `Para_×` shared box verified end-to-end on real `Ξ`.

---

## Active milestone (`M7`)

### M7 — Polynomial-guided VSDG optimizer & certified search
- **M7.1 — Constructive Layer 1 optimizer (`Region.runSpec` `VerifiedImpl`s):**
  `StateEqv` / `passVerifiedEqv`, target-independent `PureRule` constant folding
  & algebraic identities, pure GVN/CSE, backward DCE + `γ`/`θ` dead-port pruning
  + `projectOuts`, and Román–Sobociński global-state storage passes (`get-get`,
  `put-get`, `put-put`, `θ`-loop storage-slot register promotion).
- **M7.2 — Stack-aware scheduling & cost-guided Layer 2 search:**
  Constructive adjacent-swap scheduler (`swapAdjacentRun` for
  `.op`/`.select`/`.gamma`/`.theta`), constructive `Motion.hoistTheta` and
  `Plan.verify` lifts, natural loop detection + `unrollK` + `Para_×` outlining,
  and an untrusted search driver scoring post-fallthrough + spill-aware bytecode
  under `OptObjective` (strict monotonic non-regression, EIP-170 `maxBytes`).
- **M7.3 — Layer 3 block layout & peepholes + `Ξ` comparison suite:**
  Loop-aware trace block reordering (preserving `Bytecode.closedOf`), jump
  threading, dead-block removal, local EVM peepholes, and side-by-side
  unoptimized vs. optimized `Ethereum.EVM.Ξ` benchmarks via
  `compileFunctionOpt` / `compileTransitionOpt`.

---

## Post-M7 programme (`M8`–`M12`)

### M8 — Consolidation, modular libraries, intrinsic IR probes, mechanical enforcement, & `solc --via-ir` benchmarks
*Immediate priority after M7: harden the foundation before scaling to whole
contracts and Fe.*

1. **Step 0 — Scratch probes for intrinsically typed flat Layer 1 & Layer 2:**
   - Probe **intrinsically typed Layer 2 (`TypedWiringDiagram`)** using flat
     `Prelude.Container.Morphism` / `Fin`–`Elem` port maps (testing totality of
     `step`, removal of `Aligned`/`argCount`, and ergonomics of `Sharing`/`EvmLower`).
   - Probe **intrinsically typed Layer 1 (`TypedRegion`)** using flat
     stored-evidence `Elem`/`All` ports + `PRSA` linear `Eff` tokens (testing
     `swapAdjacentRun` via `Elem.swap`, totality of `lowerRegion`, and
     elaboration/kernel performance).
   - Decide from measured timing/RSS/ergonomics whether to promote one or both
     into `Sonatina.Core` (with raw ASTs only at untrusted/frontend ingestion).
2. **Library modularization & legacy cleanup:**
   - Split flat `Sonatina/` into strict Lake libraries: `Prelude`,
     `Sonatina.Core` (zero EVM/Stele references), `Backend.Evm`,
     `Frontend.Stele`, and `EvmBridge`.
   - Retire remaining M1–M4 `Prop` duplicates superseded by M5–M7 constructive
     layers and clean up module APIs and build times.
3. **Close internal verification seams & lock the `VerifiedImpl` pipeline:**
   - Lift Layer 3 post-passes (`EvmFallthrough` + M7.3 `EvmListingOpt`) and
     `EvmFunction` entry/exit wrapping onto `Bytecode.runSpec` /
     `VerifiedBytecode`, moving `closed_adequate` to run **once** at the outer
     `EvmBridge` edge.
   - Lift `MiniStele → Layer 1` onto a zero-axiom `VerifiedImpl` feeding
     `Region.lowerRegionVerified` (and optionally prove `Frontend.Stele` →
     `MiniStele` against EquiVM's `Stele.ExecStmt`).
   - Standardize the Pass SDK (`RegionPass`, `DiagramPass`, `BytecodePass`,
     `PassPipeline`) so every internal pass must enter the compiler as a
     zero-axiom `VerifiedImpl`.
4. **Mechanical architectural enforcement (`scripts/audit.py` + dependency check):**
   - Strict `Prop`-axiom quarantine outside `EvmBridge/` and a tiny explicit
     allowlist (`closed_adequate`, `ListingTypedForm`, external frontend bridges).
   - Enforce library import walls (`Sonatina.Core` free of `Backend.*`/`Frontend.*`).
   - Add an automated Lean dependency-graph check asserting that top-level
     `EvmBridge` theorems (`transition_Xi_returns`, etc.) transitively depend on
     the composed `VerifiedImpl.trans` pipeline, `VerifiedBytecode.star`,
     `Chain.toChain`, and `closed_adequate`.
5. **Head-to-head `solc --via-ir` benchmark harness (`scripts/bench_solc.py`):**
   - Reproducible byte-size and real `Ethereum.EVM.Ξ` gas benchmarks comparing
     Sonatina v2 (unoptimized vs. optimized) directly against
     `solc --via-ir --optimize`, with EquiVM as behavioral oracle.

### M9 — Multi-function IR (`λ`-regions), composable dialects, region-memory `PRSA`, & 2nd backend check
*Build the target-independent IR surface required by Fe and multiple backends.*

- **Whole-module RVSDG (`Module` + `λ`-regions + internal calls):** Verified
  internal calls, cross-function inlining, dead-function elimination, and
  whole-module 24 KB EIP-170 budgeting bridged to Layer 2 `Para_×` outlining.
- **Composable dialect signatures:** Factor monolithic op enums into composable
  `Signature` dialects (integer/bitwise/shift arithmetic, structured products &
  sums, storage, memory, calls/events/context).
- **Generalized byte/region memory `PRSA`:** Composable disjoint memory regions
  (`spill frame ∗ Keccak scratch ∗ linear allocator ∗ ABI buffer`) reusable
  across EVM and non-EVM targets.
- **Minimal 2nd backend proof-of-portability:** Small verified secondary backend
  (e.g., **RISC-V-32I** slice, aligning with Ethereum's RISC-V/zkVM trajectory,
  or abstract register machine) compiling shared Layer 1/2 programs through
  `Sonatina.Core`'s `Target`, `Bytecode`, and `VerifiedImpl.trans`.

### M10 — Whole-contract EVM surface area (real ERC-20 / Vault / AMM on `Ξ`)
- Multi-function ABI selector dispatcher, standard ABI calldata/returndata
  codecs, and deployment initcode/constructor wrapper.
- Full bitwise, shift, signed, and tx/block context opcodes (`AND`/`OR`/`XOR`/
  `NOT`/`SHL`/`SHR`/`SAR`/`SLT`/`SGT`/`SDIV`/`SMOD`, `CALLER`, `ADDRESS`,
  `TIMESTAMP`, `NUMBER`, `CHAINID`, `BALANCE`).
- `mapping(K => V)` + `KECCAK256` (disjoint key separation in `Layout.Holds`),
  `LOG0`–`LOG4` events, revert payloads, dynamic linear memory allocator, and
  external `CALL`/`STATICCALL` with multi-account and reentrancy framing in
  `EvmBridge`.
- **Exit check:** Complete multi-function **ERC-20** and **Vault / AMM**
  contracts compiled end-to-end via EquiVM Stele → `Sonatina.Core` →
  `Backend.Evm` → real `Ethereum.EVM.Ξ`, benchmarked against `solc --via-ir`.

### M11 — Fe frontend integration, standalone CLI, & competitive codegen
- **Fe MIR / Sonatina v1 IR → Sonatina v2 Layer 1 bridge:** Ingest Fe's lowered
  IR directly (keeping Fe's Rust frontend for parsing, traits, and typechecking;
  keeping EquiVM Stele as an independent reference frontend and oracle), plus a
  standalone `lake exe sonatina` CLI emitting deployed EVM bytecode and
  verifiable proof certificates.
- **Competitive codegen passes** guided by the `solc --via-ir` benchmarks:
  liveness-guided spill-slot coloring + rematerialization (replacing fixed
  `W = 12` spilling), `Int(Poly_★)` boundary permutation coalescing across `∇`
  merges and loop headers, and e-graph algebraic saturation validated by
  `PureRule`.

### M12 — Trusted-core audit, proof-carrying CI, & ecosystem release
- Audit and hand-verify the small trusted computing base (`Prelude`,
  `Sonatina.Core` contract definitions, `EvmBridge` theorem statements against
  `EVMLean`), keeping untrusted search outside the TCB.
- Ship a `v1.0` release, reproducible `solc --via-ir` benchmark suite, technical
  paper / EF grant deliverable, and proof-carrying verification workflow for
  production Fe contracts.
