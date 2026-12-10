# Handoff & M5 Status

Current checkpoint: commit `277fcb8` on `main` (unpushed). All five libraries build cleanly (`3611` jobs, `0` warnings, `0` violations under `scripts/audit.py`, `891` `#print axioms` guards).

## Completed

- **M1–M4 (`cefc39e`):** Layer 1 RVSDG + flat pure `select` + linear `Eff` tokens, demand recovery & proceduralization, Layer 2 `Int(Poly_*)` + `Para_×` wirings + certified homomorphism sharing/per-loop unfolding (Lawrence Figs. 3.1, 3.2, 5.2, 5.6–5.10), MiniStele + EquiVM `Frontend`, Rouvoet co-contextual nameless-label `Bytecode` over bags, fallthrough pass, and end-to-end `EvmBridge` proofs against real `Ethereum.EVM.Ξ` with cost tables.
- **M5 Steps 1–5 (`f0a1d56`, `037f1cd`):**
  - `Prelude.Separation` (`PRSA`, `Star`, `Join`, `cell`, `pi`) and `Prelude.Container.Frame` (`DepPoly.frame`, `FreeDep.frame`, `ImplDep.frame`, `Evidence.frame`, `Machine.Local`, `Loop.frame`), all axiom-free and `.refl`-checked on arbitrary values in `PreludeTests.Frame`.
  - State separation (`OperationMachine`, `StateSeparation`, `HeapMachine`, `IteratedSeparation`, `EvmSeparation` with `Layout.Holds` as `Stars` of points-to).
  - Control-axis verified bytecode (`LabelRoute`, `FragmentLink` via `Prelude.Loop`, `VerifiedBytecode`, `BytecodeFrame` with `VerifiedBytecode.star`, `EvmStructural`, `EvmStructuralSound` with general `closed_adequate`).
  - `Point.ret` with `Target.RetTyped` / `evmRetPost` (rejecting empty reference lists and wrong target stack shapes), emitted by `EvmLower` for `Para_×` shared-code returns and preserved by `EvmFallthrough`.
- **M5 Step 6 items 1–2 + cleanup (`7c4f849`, `277fcb8`):**
  - `Chain.toChain` (Bekić for `Prelude.Loop`, 225 zero-axiom lines) and all 16 EVM operations as zero-axiom `Type`-valued `VerifiedOp`s over `Layout.Holds` (`EvmVerifiedOperations`).
  - `EvmLowerSound.lean` retargeted from PCs to bytecode positions (`2456 → 1058` lines); `Layout.RelFrom` and its 12 restated operation theorems deleted; dead `shuffle_goes` family and `Placed.middle` deleted.
  - `EvmBridge`'s `transition_Xi_returns`, `transition_Xi_reverts`, and `function_Xi_returns` depend directly on `Chain.toChain`, `VerifiedBytecode.star`, `EvmVerifiedOperations`, and `closed_adequate`.

## Next up (remaining M5 work)

### 1. Step 6 item 3 — `Type`-valued Layer 2 → Layer 3 & Layer 2 → Layer 2 `VerifiedImpl.trans`
- Lift Layer 2 runs to `Prelude.Loop (Rel.graph step)` with a zero-axiom `Type`-valued `StepSim` (`Loop.elim`) for:
  - **Layer 2 → Layer 2:** `Hom` / `Sharing.share` / `Sharing.unfold`, parametric in `(CSt : Type)` and `(Rel : State Part → CSt → Type)`.
  - **Layer 2 → Layer 3:** `EvmLower` (rebuilding the box simulation — stack shuffles, routes, landings, branches — in `Type` with zero axioms, replacing `Sim`, `BoxesAt`, `Prop` `OpCode.Sound`, `PointsAt.goes_*`, and `Bytecode.Goes`; `lowerDiagram_goes` becomes a projection).
- Compose both boundaries cleanly via `VerifiedImpl.trans` with zero axioms.
- Probe one full box `StepSim` (shuffle + framed op + branch/return landing) axiom-free before rewriting all six Layer 2 → 3 modules (`EvmLowerSound`, `EvmLowerEquations`, `EvmPositions`, `EvmStackRun`, `EvmOpCodeSound`, `BytecodePositions`).

### 2. Step 7 — Schedule seam & Layer 1 → Layer 2 lifting
- Lift `RunSeq` / `RunSeqAt` once into `Type` (`Free` computations + `Prelude.Loop` for `θ`), giving a zero-axiom Layer 1 → Layer 2 `VerifiedImpl` parametric in `(CSt, Rel)` that composes with Layer 2 → Layer 2 and Layer 2 → Layer 3 via `VerifiedImpl.trans`.
- Prove schedule independence via a `Free.Congruence` up to `PRSA.Eqv` (pointwise runtime equivalence; requires no change to `Prelude`) and precondition-relative commutation of disjoint footprints.
- Retire M4's now-redundant `Prop` `SepAlg`/`Triple`/`Local` layer in `Sonatina/Semantics.lean` once its consumers move.

## Locked-in design decisions (do not relitigate without asking)

1. **Parameterized middle contract (`DiagramRunRel`):** Because `Heap Nat Nat` has no decode back to `State EvmPart`, put the abstract run + `Rel s h` in `Pre` and `Halt ⊕ (Exit × Outputs × CSt)` in `Pos`, **parameterized by `(CSt : Type)` and `(Rel : State Part → CSt → Type)`**. Layer 1 and Layer 2 passes stay 100% target-independent (`h`/`h'` passed through unchanged); instantiating `CSt := State Part, Rel := (· ≡ ·)` recovers the pure abstract contract, and `CSt := Heap Nat Nat, Rel := (Layout.Holds L · ∗ F)` meets Layer 2 → Layer 3 directly for `VerifiedImpl.trans`.
2. **Certifying typed-form precondition in `lowerVerified`:** `lowerVerified` takes `(K, b)` and `Bytecode.ofListing (lowerDiagram d) ≡ some ⟨K, b⟩` in `Pre`. Concrete diagrams discharge this by `.refl` with zero axioms; universal `Prop` completeness uses `lowerDiagram_typedForm`. Do **not** rewrite `ListingTypedForm` axiom-free unless explicitly requested.
3. **Layer 3 representation choices:** Keep `returnsDistinct` in `listingOk`; keep empty return-ref rejection in `Entry.returnOn`; keep global `addr : L → Nat`; keep a single `IStar` bytecode representation (no separate tree type); keep `EvmFallthroughSound` at machine level (`toChain → closed_adequate → EvmFallthroughSound → EvmBridge`); keep `Layout.Holds` as `Stars` of points-to and `DecidableEq Nat` on `Heap`.

## Post-M5 backlog (toward a practical EVM compiler)

Once M5 closes out: (1) stack allocation + verified memory spilling beyond `DUP16`/`SWAP16` reach, (2) real EVM surface area (ABI selector dispatch, linear memory, `KECCAK256`/mappings/dynamic arrays, `CALL`/`LOG`/revert data, multi-account world-state framing), (3) untrusted cost-guided optimization search validated by `Plan` + `homCheck`, and (4) broader bytecode peephole passes beyond `EvmFallthrough`.

## Quick verification

```sh
python3 scripts/audit.py
python3 scripts/guarded_build.py
```
