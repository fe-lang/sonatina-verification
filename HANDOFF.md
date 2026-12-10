# Handoff & M5 Status

Current checkpoint: commit `3bf4933` on `main` (unpushed), plus the uncommitted working tree below. All five libraries build cleanly under `scripts/guarded_build.py`, and `scripts/audit.py` reports `0` violations with `1008` `#print axioms` guards (`44` of them expect axioms: `Prop` theorems only).

Uncommitted in the working tree:
- New library modules `Sonatina/LoopSimulation.lean`, `Sonatina/DiagramRun.lean`, `Sonatina/SharingRun.lean`, `Sonatina/DiagramContract.lean`, `Sonatina/BytecodeContract.lean`, and the check module `Sonatina/Checks/DiagramRun.lean` (kernel checks and 117 axiom guards), imported from `Sonatina.lean`; rows in `README.md`.
- `scripts/audit.py`: every `#print axioms` must be the command of a `#guard_msgs in`; every module must be imported (directly or through other modules) by a check module of its library; the count of guards that expect axioms is printed.
- `scripts/guarded_build.py`: `--lean FILE` (one file under the guard, default cap 1.2 GB), `--root DIR` and `--olean OUT` (a module outside the libraries, with `DIR/out` on `LEAN_PATH`); the group is killed on SIGTERM/SIGHUP and when its memory cannot be read; `killpg` on a group whose members have exited is not an error; the Lean process count matches the executable name.
- `AGENTS.md`: the Lean playbook (axiom sources with the measured core-lemma list, data never out of `∃`, elaborator costs and their causes, bisection), guard and scratch-file rules, and a section on design and reporting discipline.
- `Probes/Probe/*.lean` (untracked): the pending Layer 2 → Layer 3 modules of Step 6 item 3, described below.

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

Scope (decided): Layer 2 → Layer 3 as a `Type`-valued, zero-axiom `Loop`/`StepSim` simulation that replaces `Sim`, the `BoxesAt` simulation lemmas, the `Prop` `OpCode.Sound`, `PointsAt.goes_*`, and `Bytecode.Goes`; `lowerDiagram_goes` becomes a projection into `closed_adequate` → `EvmBridge`. Layer 2 → Layer 2 (`Hom`, sharing, unfolding) is a `StepSim`/`VerifiedImpl`, and the two boundaries compose by `VerifiedImpl.trans`. Gate: one full box step (stack shuffle, framed operation, branch or return landing) axiom-free before the six modules are rewritten.

**Done, in the library (uncommitted):**
- `LoopSimulation`: `StepSim F G I O` (fields `exit`, `next` with a `Prelude.Steps` path of continues), `StepSim.run` by `Loop.elim`, `refl`, `trans`, `Loop.afterSteps`.
- `DiagramRun`: one step of a diagram as a function `step sem asBool w : Config → Option (End ⊕ Config)` (`End := Halt ⊕ (Nat × List (Tagged Val) × State Part)`; no step at a fault or an ill-formed diagram), `Stepped` (its graph), `Run := Loop (Stepped …)`, `entryConfig`, `runner`; `Prop` bridges `runs_iff_run`, `stops_iff_run` to `Trajectory`.
- `SharingRun`: `HomAt`/`ClosedAt` (`Prop`, lookups by `nth?`) from `homCheck`/`closedCheck`; `HomAt.forward`/`backward` as `StepSim`s; `shareRun`, `unpeelRun`, `unroll2Run`.
- `DiagramContract`: `RunCall`, `RunInterface S Val Part CVal CSt` (`Pos := Halt ⊕ (Nat × List CVal × CSt)`), `Matches enc Rel`, `RunPre`, `runSpec sem asBool enc Rel Q`, `passVerified`, `shareVerified`, `unpeelVerified`, `unroll2Verified`, `shareThenUnpeel`.
- `BytecodeContract`: `Bytecode.Call`, `Bytecode.RunInterface`, `Bytecode.runSpec addr sem` (`Pre` a response with a run from the start; `Post` the identity with it).
- `Checks/DiagramRun`: `sumLoop` runs found and computed by the kernel (`19` steps, exit `0`, output `10`), runs moved through `unpeel` and `share`, the composite `shareThenUnpeel` makes one call (`.refl`), both instances of the contract.

**Pending, in `Probes/Probe/` (untracked, outside the build and the audit; all compile, every declaration axiom-free except as noted):**

| Module | Content | Replaces |
| --- | --- | --- |
| `Goes` | `PointsAt` (listing tail under `∃`), `Chain.advance`, `Bytecode.Goes := Steps (Rel.graph (Chain.advance …)).continues`, `Goes.refl/trans/single/loop/runs`, `Bytecode.runsOfLoop`, `goes_*` steps at a position, `label_split_unique` axiom-free | `BytecodePositions` |
| `StackRunType` | `StackRun` (inductive family in `Type`), `ofCode`, the stack runs of `copyCode`, `removeCode`, `pops`, `shuffle`, identities of the plain steps of `evmSemantics` | `EvmStackRun` |
| `EvmPositionsType` | `PointsAt.goes_*` into `Goes`, `Layout.Framed L F s h := PRSA.Star (Layout.Holds L s) F h`, `VerifiedOp.goes/stops`, `OpCode.Sound` as a structure in `Type`, `sound_binary` | `EvmPositions`, part of `EvmOpCodeSound` |
| `LowerEquationsType`, `LowerEquationsCheck` | equations of `lowerDiagram` with `PSigma` witnesses, `listingOk`/keys/binders facts; kernel checks on `sumLoop` | `EvmLowerEquations` (the `Prop` theorems `_wellShaped`, `_references`, `_returns_nodup`, `_typedForm`, `_size` stay) |
| `LowerRoutesType` | `landingStack`, `jumpStack`, `Sim` and `BoxesAt` as structures in `Type`, entry lemmas, `gather_order`/`gather_route`, `Landing.jump_goes`, `BoxesAt.transfer_sim`, `boxesAt_of_listing`, `lowerDiagram_entry_sim` | the route half of `EvmLowerSound` |
| `LowerEnds`, `LowerContract`, `PassCompose` | `EvmLower.Ends enc Rel mem` (end of a diagram run vs bytecode response), `decode`, `lowerImpl` (lowers, types the listing, one bytecode call), `TypedForm`, `lowerVerified` taking the run map `runMap` as an argument, `shareThenLower := (shareVerified fuel).trans (lowerVerified …)` with a `.refl` check | — |
| `OpCodeSoundType` | **incomplete, does not compile** (4 errors): `sound_*` of the 16 operations, `evmOpCode_sound` | rest of `EvmOpCodeSound` |

Compile one with `python3 scripts/guarded_build.py --lean Probes/Probe/M.lean --root Probes --olean Probes/out/Probe/M.olean --max-gb 1` in import order (`Goes`, `StackRunType`, `LowerEquationsType`, `EvmPositionsType`, `LowerRoutesType`, `LowerEnds`, `LowerContract`, `PassCompose`); each takes 2–5 s and under 0.5 GB.

**Remaining work, in order:**
1. **The box step (the gate), not started:** `Probes/Probe/LowerSimType.lean` — `StepView sem asBool w c r` (an inductive family with one constructor per way `step` has a result, carrying the lookups by `nth?`, the operation outcome as `≡`, and `routeVals`), `stepView : step … c ≡ some r → StepView …` with no catch-all case; `BoxesAt.op_entry` with data witnesses; `BoxesAt.stepSim : StepSim (Stepped sem asBool w) (Rel.graph (Chain.advance (Code.response addr (evmSemantics cd)) b)) (Sim w enc Rel addr b mem) (Ends enc Rel mem)` (content of `step_sim`, `stop_sim`, and the end of `lowerDiagram_goes` in `Sonatina/EvmLowerSound.lean`); `lowerDiagram_run` = entry path (`lowerDiagram_entry_sim`) + `StepSim.run` joined by `Loop.afterSteps`, then `Bytecode.runsOfLoop`. A branch chooses taken/skipped by a `match` on the Boolean, never from the `Prop` `enc v ≠ 0 ↔ bv = true`. `Sim.before` and an entry's `before` are equal only by `label_split_unique` (`Prop`): identify the positions by a function `(m n : Nat) → m = n → m ≡ n` defined by recursion on the numbers (`identityOfNatEq` in `Goes`), so transports reduce on closed positions.
2. Finish `OpCodeSoundType` (`sound_const`, `_callvalue`, `_isZero`, `_sload`, `_sstore`, `_aload`, `_astore`, `_assertNonZero`, `evmOpCode_sound`, `evmAsBool_wordOf`).
3. Instantiate `lowerVerified`: the call condition `Q` (typed form as data, `closed`, the address bound, injectivity of `addr` on binders, per-box `OpCode.Sound`, `inCase ≡ 0`, argument count), `runMap := lowerDiagram_run`, `enc := wordOf`, `Rel := Layout.Framed L F`; the composite `shareVerified.trans lowerVerified` with a kernel check on `sumLoop`.
4. Library integration: one shared module for the axiom-free list/`Nat` facts duplicated across the probes (`lengthAppendSingle`, `succAdd`, `appendNil`, `nth?_lt`, `nth?_map`, …); the probes as library modules replacing the six (`BytecodePositions`, `EvmStackRun`, `EvmPositions`, `EvmLowerEquations`, `EvmLowerSound`, `EvmOpCodeSound`); the `Prop` theorems used downstream (`lowerDiagram_goes(_stop)`, `evmLower_runs/_stops(_placed/_assemble)` in `EvmFunctionSound`, `Checks/EvmLower`, `Checks/EvmVerifiedOperations`, `Frontend`, `EvmBridge`) keep their statements and are re-proved as projections (`Runs` → `runs_iff_run` → `lowerDiagram_run` → `closed_adequate`); guards in `Checks/`; then `audit.py` and `guarded_build.py`.

**Facts to keep in mind:**
- `VerifiedImpl.trans` leaves `(lowerImpl a').bind Free.pure` on a symbolic call; the `.refl` check states that form and `Free.bindPure` gives the agreement with `lowerImpl a'`.
- `State.set_eq_self` holds at each argument only (the function equality needs `funext`).

### 2. Step 7 — Schedule seam & Layer 1 → Layer 2 lifting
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
