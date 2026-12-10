# Handoff & M5 Status

All five libraries build cleanly under `scripts/guarded_build.py`, and `scripts/audit.py` reports `0` violations with `1076` `#print axioms` guards (`40` of them expect axioms: `Prop` theorems only).

## Completed

- **M1–M4 (`cefc39e`):** Layer 1 RVSDG + flat pure `select` + linear `Eff` tokens, demand recovery & proceduralization, Layer 2 `Int(Poly_*)` + `Para_×` wirings + certified homomorphism sharing/per-loop unfolding (Lawrence Figs. 3.1, 3.2, 5.2, 5.6–5.10), MiniStele + EquiVM `Frontend`, Rouvoet co-contextual nameless-label `Bytecode` over bags, fallthrough pass, and end-to-end `EvmBridge` proofs against real `Ethereum.EVM.Ξ` with cost tables.
- **M5 Steps 1–5 (`f0a1d56`, `037f1cd`):**
  - `Prelude.Separation` (`PRSA`, `Star`, `Join`, `cell`, `pi`) and `Prelude.Container.Frame` (`DepPoly.frame`, `FreeDep.frame`, `ImplDep.frame`, `Evidence.frame`, `Machine.Local`, `Loop.frame`), all axiom-free and `.refl`-checked on arbitrary values in `PreludeTests.Frame`.
  - State separation (`OperationMachine`, `StateSeparation`, `HeapMachine`, `IteratedSeparation`, `EvmSeparation` with `Layout.Holds` as `Stars` of points-to).
  - Control-axis verified bytecode (`LabelRoute`, `FragmentLink` via `Prelude.Loop`, `VerifiedBytecode`, `BytecodeFrame` with `VerifiedBytecode.star`, `EvmStructural`, `EvmStructuralSound` with general `closed_adequate`).
  - `Point.ret` with `Target.RetTyped` / `evmRetPost` (rejecting empty reference lists and wrong target stack shapes), emitted by `EvmLower` for `Para_×` shared-code returns and preserved by `EvmFallthrough`.
- **M5 Step 6 (`7c4f849`, `277fcb8`, `1b61126`, and Layer 2 → Layer 3 lowering commit):**
  - `Chain.toChain` (Bekić for `Prelude.Loop`) and all 16 EVM operations as zero-axiom `Type`-valued `VerifiedOp`s over `Layout.Holds` (`EvmVerifiedOperations`).
  - Layer 2 run & pass contracts (`LoopSimulation`, `DiagramRun`, `SharingRun`, `DiagramContract`, `BytecodeContract`, `Checks/DiagramRun`).
  - Zero-axiom `Type`-valued Layer 2 → Layer 3 simulation and verified contract (`ListNat`, `BytecodePositions`, `EvmStackRun`, `EvmLowerEquations`, `EvmPositions`, `EvmLowerSound`, `EvmLowerContract`, `EvmOpCodeSound`): `Bytecode.Goes`, `StackRun`, `OpCode.Sound` for all 16 EVM ops over `Layout.Framed L F`, `StepView`/`BoxesAt.stepSim`/`lowerDiagram_run`, `EvmLower.lowerVerified`/`LowerCond`/`lowerDiagramVerified`/`evmLowerVerified`, and `EvmLower.evmShareThenLower := (shareVerified fuel).trans (evmLowerVerified …)` kernel-checked in `Checks/EvmLowerSim` and `Checks/EvmLowerContract` (on `oneAddDiagram` through `Fragment.chain`, `sharedBranchDiagram` with `Para_×` shared code, `sumLoop`, and `twoAdds`).
  - Downstream `Prop` theorems (`lowerDiagram_goes(_stop)`, `lowerDiagram_runs/_stops(_placed/_assemble)`, `evmLower_runs/_stops(_placed/_assemble)`) re-proved as projections (`Runs`/`Stops` → `runs_iff_run`/`stops_iff_run` → `lowerDiagram_run` → `closed_adequate`), keeping `EvmFunctionSound`, `Frontend`, and `EvmBridge` green.

## Next up (remaining M5 work)

### 1. Step 7 — Schedule seam & Layer 1 → Layer 2 lifting
- Lift `RunSeq` / `RunSeqAt` once into `Type` (`Free` computations + `Prelude.Loop` for `θ`), giving a zero-axiom Layer 1 → Layer 2 `VerifiedImpl` parametric in `(CSt, Rel)` that composes with Layer 2 → Layer 2 and Layer 2 → Layer 3 via `VerifiedImpl.trans`.
- Prove schedule independence via a `Free.Congruence` up to `PRSA.Eqv` (pointwise runtime equivalence; requires no change to `Prelude`) and precondition-relative commutation of disjoint footprints.
- Retire M4's now-redundant `Prop` `SepAlg`/`Triple`/`Local` layer in `Sonatina/Semantics.lean` once its consumers move.

## Locked-in design decisions (do not relitigate without asking)

1. **Parameterized middle contract (`WiringDiagram.runSpec` in `Sonatina.DiagramContract`):** Because `Heap Nat Nat` has no decode back to `State EvmPart`, put the abstract run + `Rel s h` in `Pre` and `Halt ⊕ (Exit × Outputs × CSt)` in `Pos`, **parameterized by `(CSt : Type)` and `(Rel : State Part → CSt → Type)`**. Layer 1 and Layer 2 passes stay 100% target-independent (`h`/`h'` passed through unchanged); instantiating `CSt := State Part, Rel := (· ≡ ·)` recovers the pure abstract contract, and `CSt := Heap Nat Nat, Rel := (Layout.Holds L · ∗ F)` meets Layer 2 → Layer 3 directly for `VerifiedImpl.trans`.
2. **Certifying typed-form precondition in `lowerVerified`:** `lowerVerified` takes `(K, b)` and `Bytecode.ofListing (lowerDiagram d) ≡ some ⟨K, b⟩` in `Pre`. Concrete diagrams discharge this by `.refl` with zero axioms; universal `Prop` completeness uses `lowerDiagram_typedForm`. Do **not** rewrite `ListingTypedForm` axiom-free unless explicitly requested.
3. **Layer 3 representation choices:** Keep `returnsDistinct` in `listingOk`; keep empty return-ref rejection in `Entry.returnOn`; keep global `addr : L → Nat`; keep a single `IStar` bytecode representation (no separate tree type); keep `EvmFallthroughSound` at machine level (`toChain → closed_adequate → EvmFallthroughSound → EvmBridge`); keep `Layout.Holds` as `Stars` of points-to and `DecidableEq Nat` on `Heap`.
4. **Route of Layer 2 → Layer 3:** the compiled diagram flows through `VerifiedBytecode`, `Chain.toChain` (Bekić for `Prelude.Loop`), and `closed_adequate` into `EvmBridge`; the Layer 2 run supplies termination, and `VerifiedBytecode.sound` is partial correctness. Every `Type`-valued verified code point is strictly axiom-free. The unoptimized lowered listing always has a closed typed form. Keep the M4 `Prop` theorems until their `Type` replacements compile and project into `EvmBridge`; a `def` in `Type` that consumes a `Prop` theorem inherits its axioms, so an adapter from a `Prop` theorem is not a route to data.
5. **`Prelude` additions of M5** (`PRSA`, `Join`, `cell`, `pi`, `Machine.Local.run`/`impl`, `Loop.frame`) stay; `Stars` stays in `Sonatina/IteratedSeparation.lean`; `Star` stays at `Type`. Further `Prelude` changes need approval.
6. **Schedule seam (Step 7):** `Free.Congruence` up to `PRSA.Eqv` with precondition-relative commutation of disjoint footprints; no further probe needed. Retire the `Prop` `SepAlg`/`Triple`/`Local` layer once all consumers are on the `Type` layer; keep `Outcome` with its `Halt ⊕ α` isomorphism at the bridge.
7. **Values and call condition of the run contract:** `runSpec` is also parametric in concrete values with an encoding `(CVal, enc : Tagged Val → CVal)` and in a call condition `Q : RunCall → Type`, which carries the per-diagram facts of a pass (for the lowering: typed form, bounds, operation soundness).
8. **`StepSim`** stays in `Sonatina.LoopSimulation`; it does not move into `Prelude`.
9. **`StackRun`** stays an inductive family in `Type`.

## Post-M5 backlog (toward a practical EVM compiler)

Once M5 closes out: (1) stack allocation + verified memory spilling beyond `DUP16`/`SWAP16` reach, (2) real EVM surface area (ABI selector dispatch, linear memory, `KECCAK256`/mappings/dynamic arrays, `CALL`/`LOG`/revert data, multi-account world-state framing), (3) untrusted cost-guided optimization search validated by `Plan` + `homCheck`, and (4) broader bytecode peephole passes beyond `EvmFallthrough`.

## Quick verification

```sh
python3 scripts/audit.py
python3 scripts/guarded_build.py
```
