# Handoff & Milestone Status

Milestones **M1–M5 are complete.** All five libraries build cleanly under `scripts/guarded_build.py`, and `scripts/audit.py` reports `0` violations across `140` Lean files with `1128` `#print axioms` guards (`40` of them expect axioms: `Prop` theorems only).

## Completed

- **M1–M4 (`cefc39e`):** Layer 1 RVSDG + flat pure `select` + linear `Eff` tokens, demand recovery & proceduralization, Layer 2 `Int(Poly_*)` + `Para_×` wirings + certified homomorphism sharing/per-loop unfolding (Lawrence Figs. 3.1, 3.2, 5.2, 5.6–5.10), MiniStele + EquiVM `Frontend`, Rouvoet co-contextual nameless-label `Bytecode` over bags, fallthrough pass, and end-to-end `EvmBridge` proofs against real `Ethereum.EVM.Ξ` with cost tables.
- **M5 Steps 1–5 (`f0a1d56`, `037f1cd`):**
  - `Prelude.Separation` (`PRSA`, `Star`, `Join`, `cell`, `pi`) and `Prelude.Container.Frame` (`DepPoly.frame`, `FreeDep.frame`, `ImplDep.frame`, `Evidence.frame`, `Machine.Local`, `Loop.frame`), all axiom-free and `.refl`-checked on arbitrary values in `PreludeTests.Frame`.
  - State separation (`OperationMachine`, `StateSeparation`, `HeapMachine`, `IteratedSeparation`, `EvmSeparation` with `Layout.Holds` as `Stars` of points-to).
  - Control-axis verified bytecode (`LabelRoute`, `FragmentLink` via `Prelude.Loop`, `VerifiedBytecode`, `BytecodeFrame` with `VerifiedBytecode.star`, `EvmStructural`, `EvmStructuralSound` with general `closed_adequate`).
  - `Point.ret` with `Target.RetTyped` / `evmRetPost` (rejecting empty reference lists and wrong target stack shapes), emitted by `EvmLower` for `Para_×` shared-code returns and preserved by `EvmFallthrough`.
- **M5 Step 6 (`7c4f849`, `277fcb8`, `1b61126`, `ea9e316`):**
  - `Chain.toChain` (Bekić for `Prelude.Loop`) and all 16 EVM operations as zero-axiom `Type`-valued `VerifiedOp`s over `Layout.Holds` (`EvmVerifiedOperations`).
  - Layer 2 run & pass contracts (`LoopSimulation`, `DiagramRun`, `SharingRun`, `DiagramContract`, `BytecodeContract`, `Checks/DiagramRun`).
  - Zero-axiom `Type`-valued Layer 2 → Layer 3 simulation and verified contract (`ListNat`, `BytecodePositions`, `EvmStackRun`, `EvmLowerEquations`, `EvmPositions`, `EvmLowerSound`, `EvmLowerContract`, `EvmOpCodeSound`): `Bytecode.Goes`, `StackRun`, `OpCode.Sound` for all 16 EVM ops over `Layout.Framed L F`, `StepView`/`BoxesAt.stepSim`/`lowerDiagram_run`, `EvmLower.lowerVerified`/`LowerCond`/`lowerDiagramVerified`/`evmLowerVerified`, and `EvmLower.evmShareThenLower := (shareVerified fuel).trans (evmLowerVerified …)` kernel-checked in `Checks/EvmLowerSim` and `Checks/EvmLowerContract` (on `oneAddDiagram` through `Fragment.chain`, `sharedBranchDiagram` with `Para_×` shared code, `sumLoop`, and `twoAdds`).
  - Downstream `Prop` theorems (`lowerDiagram_goes(_stop)`, `lowerDiagram_runs/_stops(_placed/_assemble)`, `evmLower_runs/_stops(_placed/_assemble)`) proved as projections (`Runs`/`Stops` → `runs_iff_run`/`stops_iff_run` → `lowerDiagram_run` → `closed_adequate`), keeping `EvmFunctionSound`, `Frontend`, and `EvmBridge` green.
- **M5 Step 7 (Layer 1 → Layer 2 lifting, schedule congruence, and retirement of `Prop` separation layer):**
  - `ControlRun` & `RegionRun`: constructive Layer 2 control-combinator runs (`DiagRun`, `wireRun`, `opBoxRun`, `branchRun`, `seqRun`, `iterateRun`, `condRun`), `Type`-valued Layer 1 RVSDG runs (`Region.ThetaRunT := Prelude.Loop`, `RunAtT`, `RunT`, `runnerAtT`), `Region.lowerRegionRun` forward simulation into Layer 2, `Prop` projections (`runAtT_to_runSeqAt`, `runT_to_runSeq`), and constructive `Free` bridge (`Region.runAt1ToFree`).
  - `RegionContract` & `Checks/RegionContract`: target-independent Layer 1 → Layer 2 `VerifiedImpl` (`Region.runSpec`, `Region.lowerRegionVerified`, `Region.lowerThenShare`) parametric in `(CVal, enc, CSt, Rel, Q)`, composing end-to-end across all three layers via `VerifiedImpl.trans` (`(Region.lowerRegionVerified ...).trans (evmShareThenLower ...)`) with symbolic `.refl` checks and a `kernel_rfl` check on `sumLoopRegion` (paired with negative rejection).
  - `ScheduleCongruence` & `Checks/ScheduleCongruence`: `Prelude.Container.Free.Congruence` up to `PRSA.Eqv` (`eqvCongruenceOn`, `eqvRequestGuarded`, `localCommute`, `partialCommute`, `heapStoreStoreCommute`) with zero changes to `Prelude`, direct interoperability with `Prelude.Container.Free.Congruence.Commute.bind`, and general topological-schedule independence (`schedulesEqv`) checked symbolically on `M1.abcRegion` (`ABC`, `ACB`, `CAB` over a partial state owning only `slot0`), EVM disjoint-slot regions (`twoStoreRegion`), and `Heap.machine`.
  - Retired the `Prop` `SepAlg`/`LawfulSepAlg`/`ExclJoin`/`Cmd`/`Triple`/`Local` layer from `Sonatina/Semantics.lean` and deleted `Sonatina/Checks/Separation.lean` (kept `Semantics` axiom guards live in `Sonatina/Checks/StateSeparation.lean`; `Sonatina/Checks/MiniStele.lean` array commutation checks run directly on `OpSem.stepOutcome`).

## Locked-in design decisions (do not relitigate without asking)

1. **Parameterized middle contract (`WiringDiagram.runSpec` in `Sonatina.DiagramContract` and `Region.runSpec` in `Sonatina.RegionContract`):** Because `Heap Nat Nat` has no decode back to `State EvmPart`, put the abstract run + `Rel s h` in `Pre` and `Halt ⊕ (Exit × Outputs × CSt)` in `Pos`, **parameterized by `(CSt : Type)` and `(Rel : State Part → CSt → Type)`**. Layer 1 and Layer 2 passes stay 100% target-independent (`h`/`h'` passed through unchanged); instantiating `CSt := State Part, Rel := (· ≡ ·)` recovers the pure abstract contract, and `CSt := Heap Nat Nat, Rel := (Layout.Holds L · ∗ F)` meets Layer 2 → Layer 3 directly for `VerifiedImpl.trans`.
2. **Certifying typed-form precondition in `lowerVerified`:** `lowerVerified` takes `(K, b)` and `Bytecode.ofListing (lowerDiagram d) ≡ some ⟨K, b⟩` in `Pre`. Concrete diagrams discharge this by `.refl` with zero axioms; universal `Prop` completeness uses `lowerDiagram_typedForm`. Do **not** rewrite `ListingTypedForm` axiom-free unless explicitly requested.
3. **Layer 3 representation choices:** Keep `returnsDistinct` in `listingOk`; keep empty return-ref rejection in `Entry.returnOn`; keep global `addr : L → Nat`; keep a single `IStar` bytecode representation (no separate tree type); keep `EvmFallthroughSound` at machine level (`toChain → closed_adequate → EvmFallthroughSound → EvmBridge`); keep `Layout.Holds` as `Stars` of points-to and `DecidableEq Nat` on `Heap`.
4. **Route of Layer 2 → Layer 3:** the compiled diagram flows through `VerifiedBytecode`, `Chain.toChain` (Bekić for `Prelude.Loop`), and `closed_adequate` into `EvmBridge`; the Layer 2 run supplies termination, and `VerifiedBytecode.sound` is partial correctness. Every `Type`-valued verified code point is strictly axiom-free. The unoptimized lowered listing always has a closed typed form.
5. **`Prelude` additions of M5** (`PRSA`, `Join`, `cell`, `pi`, `Machine.Local.run`/`impl`, `Loop.frame`) stay; `Stars` stays in `Sonatina/IteratedSeparation.lean`; `Star` stays at `Type`. Further `Prelude` changes need approval.
6. **Schedule seam:** `Free.Congruence` up to `PRSA.Eqv` (`Sonatina.ScheduleCongruence`) with precondition-relative commutation of disjoint footprints (`localCommute`, `partialCommute`, `schedulesEqv`); `Outcome` stays with its `Halt ⊕ α` isomorphism at the bridge.
7. **Values and call condition of the run contract:** `runSpec` is also parametric in concrete values with an encoding `(CVal, enc : Tagged Val → CVal)` and in a call condition `Q : RunCall → Type`, which carries the per-diagram facts of a pass (for the lowering: typed form, bounds, operation soundness).
8. **`StepSim`** stays in `Sonatina.LoopSimulation`; it does not move into `Prelude`.
9. **`StackRun`** stays an inductive family in `Type`.

## Post-M5 backlog (toward a practical EVM compiler)

1. Stack allocation + verified memory spilling beyond `DUP16`/`SWAP16` reach.
2. Real EVM surface area (ABI selector dispatch, linear memory, `KECCAK256`/mappings/dynamic arrays, `CALL`/`LOG`/revert data, multi-account world-state framing).
3. Untrusted cost-guided optimization search validated by `Plan` + `homCheck` (see [docs/optimizations.md](docs/optimizations.md)).
4. Broader bytecode peephole passes beyond `EvmFallthrough`.

## Quick verification

```sh
python3 scripts/audit.py
python3 scripts/guarded_build.py
```
