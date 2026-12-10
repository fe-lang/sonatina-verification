import Sonatina.Schedule

/-!
# Milestone M1 Checks

Validates all Milestone M1 exit criteria from `ARCHITECTURE.md`:
1. `A → B` with independent effectful `C` (Lawrence §2.2.2): one unordered Layer 1 RVSDG,
   all 3 valid schedules (`ABC`, `ACB`, `CAB`) emitted as Layer 2 `Para_×(Int(Poly_★))` wiring
   diagrams with minimal live bypasses, and universal soundness via `Region.schedules_agree`.
2. Diamond with shared/repeated operand + discarded effectful value (NOTES.md).
3. Disjoint linear `Eff` tokens (`slot0`, `slot1`, Lawrence App. B.6): independent slots
   reorder freely with identical global state, while operations on the same slot stay ordered.
4. Exact finite-control trace on `Poly_★` (`PolyMap.traceExact`, NOTES.md N4): exit resolution,
   missing route, and silent cycle detection.
5. Axiom audit verifying all executable IR/pass definitions depend on zero axioms.
-/

set_option autoImplicit false

namespace Sonatina.Checks.M1

/-! ### Test signature with two disjoint storage slots (`slot0`, `slot1`) -/

inductive SlotEff where
  | slot0
  | slot1
  deriving DecidableEq, Repr

inductive Op where
  | add
  | mul
  | load (slot : SlotEff)
  | store (slot : SlotEff)
  deriving DecidableEq, Repr

def sig : Signature Unit SlotEff where
  Op := Op
  inVals
    | .add => [(), ()]
    | .mul => [(), ()]
    | .load _ => []
    | .store _ => [()]
  outVals
    | .add => [()]
    | .mul => [()]
    | .load _ => [()]
    | .store _ => []
  effects
    | .add => []
    | .mul => []
    | .load s => [s]
    | .store s => [s]

abbrev Val (_ : Unit) := Nat
abbrev Part (_ : SlotEff) := Nat

def mkNat (n : Nat) : Tagged Val := ⟨(), n⟩

def asBoolNone : Tagged Val → Option Bool := fun _ => none

set_option backward.match.sparseCases false in
def opSem : OpSem sig Val Part where
  eval
    | .add, [⟨(), a⟩, ⟨(), b⟩], [] => some ([mkNat (a + b)], [])
    | .mul, [⟨(), a⟩, ⟨(), b⟩], [] => some ([mkNat (a * b)], [])
    | .load slot, [], [⟨slot', v⟩] =>
        if slot' = slot then some ([mkNat v], [⟨slot, v⟩]) else none
    | .store slot, [⟨(), x⟩], [⟨slot', _⟩] =>
        if slot' = slot then some ([], [⟨slot, x⟩]) else none
    | _, _, _ => none

theorem opSem_lawful : opSem.Lawful where
  out_typed o args fp outs fp' _ he := by
    unfold opSem at he; dsimp only at he; split at he
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · simp at he; rcases he with ⟨_, rfl, _⟩; exact ⟨rfl, trivial⟩
    · simp at he; rcases he with ⟨_, rfl, _⟩; trivial
    · cases he
  footprint_sub o args fp outs fp' he p hp := by
    unfold opSem at he; dsimp only at he; split at he
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · simp at he; rcases he with ⟨_, _, rfl⟩; simp [sig] at hp ⊢; subst hp; rfl
    · simp at he; rcases he with ⟨_, _, rfl⟩; simp [sig] at hp ⊢; subst hp; rfl
    · cases he
  footprint_nodup o args fp outs fp' he := by
    unfold opSem at he; dsimp only at he; split at he
    · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · simp at he; rcases he with ⟨_, _, rfl⟩; simp
    · simp at he; rcases he with ⟨_, _, rfl⟩; simp
    · cases he
  footprint_complete o args fp outs fp' he e heff := by
    unfold opSem at he; dsimp only at he; split at he
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff; subst heff
      simp at he; rcases he with ⟨_, _, rfl⟩
      exact ⟨_, List.mem_cons_self ..⟩
    · simp [sig] at heff; subst heff
      simp at he; rcases he with ⟨_, _, rfl⟩
      exact ⟨_, List.mem_cons_self ..⟩
    · cases he

/-! ### Check 1: `A → B` with independent effectful `C` (Lawrence §2.2.2) -/

/-- One canonical unordered Layer 1 RVSDG:
- Node 0 (`A`): `x + y` (pure)
- Node 1 (`B`): `A * y` (pure, depends on Node 0)
- Node 2 (`C`): `load slot0` (effectful, independent of `A` and `B`)
Outputs: `(B, C)` and final `slot0`. -/
def abcRegion : Region sig :=
  .mk
    [(), ()]
    [.slot0]
    [ .op .add [.arg 0, .arg 1] []
    , .op .mul [.res 0 0, .arg 1] []
    , .op (.load .slot0) [] [(.slot0, .entry .slot0)] ]
    [.res 1 0, .res 2 0]
    [(.slot0, .after 2 .slot0)]

/-- Exactly the 3 dependency-respecting schedules: `ABC`, `ACB`, `CAB`. -/
example : abcRegion.allSchedules = [[0, 1, 2], [0, 2, 1], [2, 0, 1]] := rfl

/-- Extract the executed sequence of operations from a Layer 2 `WiringDiagram`. -/
def boxOps (w : WiringDiagram sig) : List Op :=
  w.boxes.filterMap fun b => match b.kind with | .op o => some o | .branch _ => none

example : (abcRegion.toWiring [0, 1, 2]).map boxOps = some [.add, .mul, .load .slot0] := rfl
example : (abcRegion.toWiring [0, 2, 1]).map boxOps = some [.add, .load .slot0, .mul] := rfl
example : (abcRegion.toWiring [2, 0, 1]).map boxOps = some [.load .slot0, .add, .mul] := rfl

theorem abcRegion_wf : abcRegion.WellFormedOp where
  opOnly u nd h := by
    match u with
    | 0 => simp [abcRegion] at h; subst h; exact ⟨_, _, _, rfl⟩
    | 1 => simp [abcRegion] at h; subst h; exact ⟨_, _, _, rfl⟩
    | 2 => simp [abcRegion] at h; subst h; exact ⟨_, _, _, rfl⟩
    | _ + 3 => simp [abcRegion] at h
  inEffs_nodup := by decide
  outEffs_keys := rfl
  outVals_typed ref href := by
    simp [abcRegion] at href
    rcases href with rfl | rfl <;> rfl
  outEffs_produced p hp := by
    simp [abcRegion] at hp
    subst hp
    exact ⟨rfl, .load .slot0, [], [(.slot0, .entry .slot0)], rfl, List.mem_cons_self ..⟩
  node_wf u o vs es h := by
    match u with
    | 0 =>
      simp [abcRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by decide, rfl, rfl, fun p hp => nomatch hp⟩
    | 1 =>
      simp [abcRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by decide, rfl, rfl, fun p hp => nomatch hp⟩
    | 2 =>
      simp [abcRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by decide, rfl, rfl, ?_⟩
      intro p hp; simp at hp; subst hp
      exact ⟨rfl, List.mem_cons_self ..⟩
    | _ + 3 => simp [abcRegion] at h
  eff_linear_nodes u₁ u₂ o₁ o₂ vs₁ vs₂ es₁ es₂ e ref h₁ h₂ hm₁ hm₂ := by
    match u₁, u₂ with
    | 2, 2 => rfl
    | 0, _ => simp [abcRegion] at h₁; rcases h₁ with ⟨_, _, rfl⟩; cases hm₁
    | 1, _ => simp [abcRegion] at h₁; rcases h₁ with ⟨_, _, rfl⟩; cases hm₁
    | _ + 3, _ => simp [abcRegion] at h₁
    | 2, 0 => simp [abcRegion] at h₂; rcases h₂ with ⟨_, _, rfl⟩; cases hm₂
    | 2, 1 => simp [abcRegion] at h₂; rcases h₂ with ⟨_, _, rfl⟩; cases hm₂
    | 2, _ + 3 => simp [abcRegion] at h₂
  eff_linear_exit u o vs es e ref h hm hout := by
    match u with
    | 0 => simp [abcRegion] at h; rcases h with ⟨_, _, rfl⟩; cases hm
    | 1 => simp [abcRegion] at h; rcases h with ⟨_, _, rfl⟩; cases hm
    | 2 =>
      simp [abcRegion] at h hout; rcases h with ⟨_, _, rfl⟩
      simp at hm; rcases hm with ⟨rfl, rfl⟩
      simp at hout
    | _ + 3 => simp [abcRegion] at h

/-- Universal declarative evaluation of `abcRegion` for arbitrary inputs `x, y` and state `s`. -/
theorem abcRegion_eval (x y : Nat) (s : State Part) :
    abcRegion.Eval opSem [mkNat x, mkNat y] s [mkNat ((x + y) * y), mkNat (s .slot0)] s := by
  refine ⟨{
    valOf := fun
      | .arg 0 => some (mkNat x)
      | .arg 1 => some (mkNat y)
      | .res 0 0 => some (mkNat (x + y))
      | .res 1 0 => some (mkNat ((x + y) * y))
      | .res 2 0 => some (mkNat (s .slot0))
      | _ => none
    effOf := fun
      | .slot0, .entry .slot0 => some (s .slot0)
      | .slot0, .after 2 .slot0 => some (s .slot0)
      | _, _ => none
    arg_eq := fun i hi => by
      match i with
      | 0 => rfl
      | 1 => rfl
      | _ + 2 => simp at hi; omega
    entry_eq := fun e he => by
      simp [abcRegion] at he; subst he; rfl
    node_eq := fun u o vs es h => by
      match u with
      | 0 =>
        simp [abcRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat x, mkNat y], [], [mkNat (x + y)], [], rfl, rfl, rfl,
          fun p => by cases p <;> rfl, fun _ _ hp => nomatch hp⟩
      | 1 =>
        simp [abcRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat (x + y), mkNat y], [], [mkNat ((x + y) * y)], [], rfl, rfl, rfl,
          fun p => by cases p <;> rfl, fun _ _ hp => nomatch hp⟩
      | 2 =>
        simp [abcRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[], [⟨.slot0, s .slot0⟩], [mkNat (s .slot0)], [⟨.slot0, s .slot0⟩],
          rfl, rfl, rfl,
          fun p => by cases p <;> rfl,
          fun e v hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; rfl⟩
      | _ + 3 => simp [abcRegion] at h
  }, rfl, ?_, fun _ _ => rfl⟩
  intro e ref h
  simp [abcRegion] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

theorem abc_sched_valid (sched : List NodeId)
    (h : sched = [0, 1, 2] ∨ sched = [0, 2, 1] ∨ sched = [2, 0, 1]) :
    abcRegion.ValidSchedule sched := by
  rcases h with rfl | rfl | rfl <;>
  · refine ⟨by decide, fun u => by match u with | 0 | 1 | 2 => simp [abcRegion] | _ + 3 => simp [abcRegion], ?_⟩
    intro i j u v nd hi hj hnd hdep
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
      simp at hi hj
      subst hi; subst hj
      simp [abcRegion] at hnd
      subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
      try omega
    | _ + 3, _ => simp at hi
    | _, _ + 3 => simp at hj

/-- All three schedules of `abcRegion` compile to Layer 2 `Int(Poly_★)` wirings that agree
universally for all inputs `x, y` and all initial states `s`. -/
theorem abc_all_schedules_sound (x y : Nat) (s : State Part)
    (sched : List NodeId)
    (h : sched = [0, 1, 2] ∨ sched = [0, 2, 1] ∨ sched = [2, 0, 1]) :
    ∃ w, abcRegion.toWiring sched = some w ∧
      w.exec opSem asBoolNone 4 0 [mkNat x, mkNat y] s =
        some (0, [mkNat ((x + y) * y), mkNat (s .slot0)], s, [0, 1, 2]) := by
  have hlen : sched.length = 3 := by rcases h with rfl | rfl | rfl <;> rfl
  have hargs : TypedVals abcRegion.inVals [mkNat x, mkNat y] := ⟨rfl, rfl, trivial⟩
  have hsound := Region.toWiring_sound opSem opSem_lawful asBoolNone abcRegion_wf
    hargs (abcRegion_eval x y s) (abc_sched_valid sched h)
  simpa [hlen] using hsound

/-! ### Check 2: Diamond with shared/repeated operand + discarded effectful value -/

/-- Diamond: `A = x + y`, `B = A * A` (repeated operand!), `C = store slot0 A`, `D = B + y`. -/
def diamondRegion : Region sig :=
  .mk
    [(), ()]
    [.slot0]
    [ .op .add [.arg 0, .arg 1] []
    , .op .mul [.res 0 0, .res 0 0] []
    , .op (.store .slot0) [.res 0 0] [(.slot0, .entry .slot0)]
    , .op .add [.res 1 0, .arg 1] [] ]
    [.res 3 0]
    [(.slot0, .after 2 .slot0)]

/-- Schedules: `A` first, then `B` and `C` interleave, `D` after `B` (3 total: `ABCD`, `ABDC`, `ACBD`). -/
example : diamondRegion.allSchedules = [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3]] := rfl

/-- Target-relevant cost differentiation across schedules of the same unordered RVSDG:
scheduling `store slot0 A` before `B = A * A` (`ACBD`) drops `A` from `B`'s bypass `M`,
reducing peak live ports from `4` (`ABCD` / `ABDC`) to `3` (`ACBD`). -/
example : (diamondRegion.toWiring [0, 1, 2, 3]).map WiringDiagram.peakLivePorts = some 4 := rfl
example : (diamondRegion.toWiring [0, 1, 3, 2]).map WiringDiagram.peakLivePorts = some 4 := rfl
example : (diamondRegion.toWiring [0, 2, 1, 3]).map WiringDiagram.peakLivePorts = some 3 := rfl

/-- Helper to observe `(exitCase, outVals, slot0, log)` of a Layer 2 wiring on `(x, y)` and
initial `slot0 = s0`. -/
def runObs (w : WiringDiagram sig) (fuel x y s0 : Nat) :
    Option (Nat × List Nat × Nat × List Nat) :=
  match w.exec opSem asBoolNone fuel 0 [mkNat x, mkNat y] (fun _ => s0) with
  | none => none
  | some (c, vs, sOut, log) => some (c, vs.map Sigma.snd, sOut .slot0, log)

/-- All three schedules of `diamondRegion` compute `(3 + 4)^2 + 4 = 53` and store `7` into `slot0`. -/
example : (diamondRegion.toWiring [0, 1, 2, 3]).bind (fun w => runObs w 5 3 4 99) =
    some (0, [53], 7, [0, 1, 2, 3]) := rfl
example : (diamondRegion.toWiring [0, 1, 3, 2]).bind (fun w => runObs w 5 3 4 99) =
    some (0, [53], 7, [0, 1, 2, 3]) := rfl
example : (diamondRegion.toWiring [0, 2, 1, 3]).bind (fun w => runObs w 5 3 4 99) =
    some (0, [53], 7, [0, 1, 2, 3]) := rfl

/-- Discarded effectful value: `A = load slot0` (result unused!), `B = x + y`. -/
def discardRegion : Region sig :=
  .mk
    [(), ()]
    [.slot0]
    [ .op (.load .slot0) [] [(.slot0, .entry .slot0)]
    , .op .add [.arg 0, .arg 1] [] ]
    [.res 1 0]
    [(.slot0, .after 0 .slot0)]

/-- Both schedules execute `load slot0` once even though its value is discarded. -/
example : discardRegion.allSchedules = [[0, 1], [1, 0]] := rfl
example : (discardRegion.toWiring [0, 1]).map boxOps = some [.load .slot0, .add] := rfl
example : (discardRegion.toWiring [1, 0]).map boxOps = some [.add, .load .slot0] := rfl
example : (discardRegion.toWiring [0, 1]).bind (fun w => runObs w 3 10 20 42) =
    some (0, [30], 42, [0, 1]) := rfl
example : (discardRegion.toWiring [1, 0]).bind (fun w => runObs w 3 10 20 42) =
    some (0, [30], 42, [0, 1]) := rfl

/-! ### Check 3: Disjoint `Eff` tokens vs. shared `Eff` token (Lawrence App. B.6) -/

/-- Two writes to **disjoint** storage slots (`slot0` and `slot1`): no edge between them! -/
def disjointStoreRegion : Region sig :=
  .mk
    [(), ()]
    [.slot0, .slot1]
    [ .op (.store .slot0) [.arg 0] [(.slot0, .entry .slot0)]
    , .op (.store .slot1) [.arg 1] [(.slot1, .entry .slot1)] ]
    []
    [(.slot0, .after 0 .slot0), (.slot1, .after 1 .slot1)]

/-- Disjoint `Eff` tokens reorder freely: both `[0, 1]` and `[1, 0]` are valid schedules! -/
example : disjointStoreRegion.allSchedules = [[0, 1], [1, 0]] := rfl

/-- Two operations on the **same** token (`store slot0`, then `load slot0`): strictly ordered! -/
def sameSlotRegion : Region sig :=
  .mk
    [()]
    [.slot0]
    [ .op (.store .slot0) [.arg 0] [(.slot0, .entry .slot0)]
    , .op (.load .slot0) [] [(.slot0, .after 0 .slot0)] ]
    [.res 1 0]
    [(.slot0, .after 1 .slot0)]

/-- Same-slot operations admit only `[0, 1]`. -/
example : sameSlotRegion.allSchedules = [[0, 1]] := rfl

theorem disjointStoreRegion_wf : disjointStoreRegion.WellFormedOp where
  opOnly u nd h := by
    match u with
    | 0 => simp [disjointStoreRegion] at h; subst h; exact ⟨_, _, _, rfl⟩
    | 1 => simp [disjointStoreRegion] at h; subst h; exact ⟨_, _, _, rfl⟩
    | _ + 2 => simp [disjointStoreRegion] at h
  inEffs_nodup := by decide
  outEffs_keys := rfl
  outVals_typed ref href := by simp [disjointStoreRegion] at href
  outEffs_produced p hp := by
    simp [disjointStoreRegion] at hp
    rcases hp with rfl | rfl
    · exact ⟨rfl, .store .slot0, [.arg 0], [(.slot0, .entry .slot0)], rfl, List.mem_cons_self ..⟩
    · exact ⟨rfl, .store .slot1, [.arg 1], [(.slot1, .entry .slot1)], rfl, List.mem_cons_self ..⟩
  node_wf u o vs es h := by
    match u with
    | 0 =>
      simp [disjointStoreRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by decide, rfl, rfl, ?_⟩
      intro p hp; simp at hp; subst hp
      exact ⟨rfl, by simp [disjointStoreRegion]⟩
    | 1 =>
      simp [disjointStoreRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨by decide, rfl, rfl, ?_⟩
      intro p hp; simp at hp; subst hp
      exact ⟨rfl, by simp [disjointStoreRegion]⟩
    | _ + 2 => simp [disjointStoreRegion] at h
  eff_linear_nodes u₁ u₂ o₁ o₂ vs₁ vs₂ es₁ es₂ e ref h₁ h₂ hm₁ hm₂ := by
    match u₁, u₂ with
    | 0, 0 => rfl
    | 1, 1 => rfl
    | 0, 1 =>
      simp [disjointStoreRegion] at h₁ h₂
      rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, rfl⟩
      simp at hm₁ hm₂
      rcases hm₁ with ⟨rfl, _⟩; rcases hm₂ with ⟨hcontr, _⟩; cases hcontr
    | 1, 0 =>
      simp [disjointStoreRegion] at h₁ h₂
      rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, rfl⟩
      simp at hm₁ hm₂
      rcases hm₁ with ⟨rfl, _⟩; rcases hm₂ with ⟨hcontr, _⟩; cases hcontr
    | _ + 2, _ => simp [disjointStoreRegion] at h₁
    | _, _ + 2 => simp [disjointStoreRegion] at h₂
  eff_linear_exit u o vs es e ref h hm hout := by
    match u with
    | 0 =>
      simp [disjointStoreRegion] at h hout
      rcases h with ⟨_, _, rfl⟩; simp at hm; rcases hm with ⟨rfl, rfl⟩
      simp at hout
    | 1 =>
      simp [disjointStoreRegion] at h hout
      rcases h with ⟨_, _, rfl⟩; simp at hm; rcases hm with ⟨rfl, rfl⟩
      simp at hout
    | _ + 2 => simp [disjointStoreRegion] at h

theorem disjointStoreRegion_eval (x y : Nat) (s : State Part) :
    disjointStoreRegion.Eval opSem [mkNat x, mkNat y] s []
      ((s.set .slot0 x).set .slot1 y) := by
  refine ⟨{
    valOf := fun
      | .arg 0 => some (mkNat x)
      | .arg 1 => some (mkNat y)
      | _ => none
    effOf := fun
      | .slot0, .entry .slot0 => some (s .slot0)
      | .slot1, .entry .slot1 => some (s .slot1)
      | .slot0, .after 0 .slot0 => some x
      | .slot1, .after 1 .slot1 => some y
      | _, _ => none
    arg_eq := fun i hi => by
      match i with | 0 => rfl | 1 => rfl | _ + 2 => simp at hi; omega
    entry_eq := fun e he => by
      simp [disjointStoreRegion] at he
      rcases he with rfl | rfl <;> rfl
    node_eq := fun u o vs es h => by
      match u with
      | 0 =>
        simp [disjointStoreRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat x], [⟨.slot0, s .slot0⟩], [], [⟨.slot0, x⟩], rfl, rfl, rfl,
          fun _ => rfl, fun e v hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; rfl⟩
      | 1 =>
        simp [disjointStoreRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat y], [⟨.slot1, s .slot1⟩], [], [⟨.slot1, y⟩], rfl, rfl, rfl,
          fun _ => rfl, fun e v hp => by simp at hp; rcases hp with ⟨rfl, rfl⟩; rfl⟩
      | _ + 2 => simp [disjointStoreRegion] at h
  }, rfl, ?_, fun e he => by cases e <;> simp [disjointStoreRegion] at he⟩
  intro e ref h
  simp [disjointStoreRegion] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [State.set]
  · simp [State.set]

/-- Both orders `[store0, store1]` and `[store1, store0]` produce the exact same final global
state for arbitrary `x, y, s` via `Region.schedules_agree`. -/
theorem disjoint_stores_agree (x y : Nat) (s : State Part) :
    ∃ w₁ w₂,
      disjointStoreRegion.toWiring [0, 1] = some w₁ ∧
      disjointStoreRegion.toWiring [1, 0] = some w₂ ∧
      w₁.exec opSem asBoolNone 3 0 [mkNat x, mkNat y] s =
        some (0, [], (s.set .slot0 x).set .slot1 y, [0, 1]) ∧
      w₂.exec opSem asBoolNone 3 0 [mkNat x, mkNat y] s =
        some (0, [], (s.set .slot0 x).set .slot1 y, [0, 1]) := by
  have hv01 : disjointStoreRegion.ValidSchedule [0, 1] := by
    refine ⟨by decide, fun u => by match u with | 0 | 1 => simp [disjointStoreRegion] | _ + 2 => simp [disjointStoreRegion], ?_⟩
    intro i j u v nd hi _ hnd hdep
    match i with
    | 0 | 1 =>
      simp at hi; subst hi
      simp [disjointStoreRegion] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
    | _ + 2 => simp at hi
  have hv10 : disjointStoreRegion.ValidSchedule [1, 0] := by
    refine ⟨by decide, fun u => by match u with | 0 | 1 => simp [disjointStoreRegion] | _ + 2 => simp [disjointStoreRegion], ?_⟩
    intro i j u v nd hi _ hnd hdep
    match i with
    | 0 | 1 =>
      simp at hi; subst hi
      simp [disjointStoreRegion] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
    | _ + 2 => simp at hi
  have hargs : TypedVals disjointStoreRegion.inVals [mkNat x, mkNat y] := ⟨rfl, rfl, trivial⟩
  exact Region.schedules_agree opSem opSem_lawful asBoolNone disjointStoreRegion_wf
    hargs (disjointStoreRegion_eval x y s) hv01 hv10

/-! ### Check 4: Exact finite-control trace on `Poly_★` (NOTES.md N4) -/

/-- `f : (A + U) ⇀ (B + U)` with `nA = 3`, `nB = 1`, `nU = 2`:
- Case `a = 0` routes to `u = 0` (swapping ports `[1, 0]`), which routes to `u = 1`
  (copying port 0 `[0, 0]`), which exits to `b = 0` with `[1, 0]` → net ports `[1, 1]`.
- Case `a = 1` routes to `u = 0`? Here we route `a = 1` into a 2-node silent cycle `u = 0 ↔ u = 1`
  via a separate map below.
- Case `a = 2` is a missing route (`none`). -/
def traceSample : PolyMap :=
  [ some ⟨1, [1, 0]⟩    -- a = 0 → u = 0 (target 1 = nB + 0)
  , some ⟨2, [0]⟩       -- a = 1 → u = 1 (target 2 = nB + 1)
  , none                -- a = 2 → missing
  , some ⟨2, [0, 0]⟩    -- u = 0 (idx 3 = nA + 0) → u = 1
  , some ⟨0, [1, 0]⟩ ]  -- u = 1 (idx 4 = nA + 1) → exit b = 0

example : PolyMap.traceExact 3 1 2 traceSample =
    [ .exited ⟨0, [1, 1]⟩
    , .exited ⟨0, [0, 0]⟩
    , .missing ] := rfl

/-- Closed silent routing cycle `u = 0 → u = 1 → u = 0` returns `.cycle` (no invented result). -/
def traceCycleSample : PolyMap :=
  [ some ⟨1, [0]⟩       -- a = 0 → u = 0
  , some ⟨2, [0]⟩       -- u = 0 → u = 1
  , some ⟨1, [0]⟩ ]     -- u = 1 → u = 0 (cycle!)

example : PolyMap.traceExact 1 1 2 traceCycleSample = [.cycle] := rfl

/-! ### Check 5: Axiom audit (every executable IR & pass declaration is axiom-free) -/

/-- info: 'Sonatina.applyFootprint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.applyFootprint

/-- info: 'Sonatina.OpSem.stepGlobal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepGlobal

/-- info: 'Sonatina.Boundary.toContainer' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Boundary.toContainer

/-- info: 'Sonatina.PolyMap.comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PolyMap.comp

/-- info: 'Sonatina.PolyMap.apply' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PolyMap.apply

/-- info: 'Sonatina.PolyMap.traceExact' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PolyMap.traceExact

/-- info: 'Sonatina.PolyMap.trace' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PolyMap.trace

/-- info: 'Sonatina.WiringDiagram.peakLivePorts' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.peakLivePorts

/-- info: 'Sonatina.WiringDiagram.exec' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.exec

/-- info: 'Sonatina.Node.deps' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Node.deps

/-- info: 'Sonatina.Region.valRefType?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.valRefType?

/-- info: 'Sonatina.Region.allSchedules' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.allSchedules

/-- info: 'Sonatina.Region.toWiring' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.toWiring

end Sonatina.Checks.M1
