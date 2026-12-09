import Sonatina.Checks.M1

/-!
# Checks of the separation algebra

1. The dynamic tier on `Heap Nat Nat`: a read and a write of an owned key, the fault at a key
   that a part does not own, the framed small axiom of a write, `i ↦ v₁ ∗ j ↦ v₂ ⇒ i ≠ j`, and
   the guarded commutation of a write at `i` past a read at `j ≠ i` on a total storage map.
2. The static tier on the two-slot signature of `Sonatina.Checks.M1`: the step of an operation
   on a partial state that owns one slot, the framed small axiom of a store, and the
   commutation of operations with disjoint slots on a total state.
3. Axiom audit of the executable definitions of `Sonatina.Semantics`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.Separation

open Sonatina.SepAlg
open Sonatina.Checks.M1 (SlotEff Part Val mkNat opSem opSem_lawful)

/-! ### 1. Dynamic tier: keys inside one coarse token -/

/-- The part that owns the key `1` only. -/
def cell1 : Heap Nat Nat := PMap.single 1 10

/-- A total storage map, as the partial map that owns each key. -/
def storage : Heap Nat Nat := PMap.total fun k => 10 * k

/-- A read of an owned key gives its value. -/
example : (PMap.load 1 cell1).map Prod.fst = .ok 10 := rfl

/-- A read of a key that the part does not own is a fault. -/
example : (PMap.load 2 cell1).map Prod.fst = .fault := rfl

/-- A write of an owned key changes the value at the key. -/
example : (PMap.store 1 7 cell1).map (fun r => r.2 1) = .ok (some 7) := rfl

/-- A write of a key that the part does not own is a fault. -/
example : (PMap.store 2 7 cell1).map (fun r => r.2 2) = .fault := rfl

/-- The small axiom of a write, framed by a cell at another key. -/
example (w v u : Nat) :
    Triple (PMap.pointsTo 1 w ∗ PMap.pointsTo 2 u) (PMap.store (A := fun _ : Nat => Nat) 1 v)
      (fun _ => PMap.pointsTo 1 v ∗ PMap.pointsTo 2 u) :=
  (PMap.store_triple (A := fun _ : Nat => Nat) 1 w v).frame
    (PMap.store_local (A := fun _ : Nat => Nat) 1 v) _

/-- Two cells that join have different keys. -/
example (h : Heap Nat Nat) (i j v₁ v₂ : Nat)
    (hs : (PMap.pointsTo i v₁ ∗ PMap.pointsTo j v₂) h) : i ≠ j :=
  PMap.pointsTo_star_ne hs

/-- The guarded commutation on a coarse storage token: a write at `i` passes a read at `j`
under `i ≠ j`. -/
theorem sstore_sload_comm (m : Nat → Nat) {i j : Nat} (hij : i ≠ j) (v : Nat) :
    (PMap.store i v).andThen (PMap.load j) (PMap.total m : Heap Nat Nat) =
      ((PMap.load j).andThen (PMap.store i v) (PMap.total m)).map
        fun r => (r.1.swap, r.2) :=
  PMap.store_load_comm (A := fun _ : Nat => Nat) (p := PMap.total m) hij rfl rfl v

/-- The write at `1` and then the read at `2`: the read gives the stored value of key `2`. -/
example : ((PMap.store 1 7).andThen (PMap.load 2) storage).map (fun r => (r.1.2, r.2 1)) =
    .ok (20, some 7) := rfl

/-- The read at `2` and then the write at `1`: the same value and the same final map. -/
example : ((PMap.load 2).andThen (PMap.store 1 7) storage).map (fun r => (r.1.1, r.2 1)) =
    .ok (20, some 7) := rfl

/-- The write at `1` and then a read at the same key gives the written value. -/
example : ((PMap.store 1 7).andThen (PMap.load 1) storage).map (fun r => r.1.2) = .ok 7 := rfl

/-! ### 2. Static tier: the slots of `Sonatina.Checks.M1` as tokens -/

/-- The partial state that owns `slot0` only. -/
def own0 (n : Nat) : PState Part := PMap.single .slot0 n

/-- A store to `slot0` runs on the part that owns `slot0`. -/
example : (opSem.stepPartial (.store .slot0) [mkNat 7] (own0 1)).map
    (fun r => (r.2 .slot0, r.2 .slot1)) = .ok (some 7, none) := rfl

/-- A load of `slot1` has a fault on the part that owns `slot0` only. -/
example : (opSem.stepPartial (.load .slot1) [] (own0 1)).map (fun r => r.2 .slot1) =
    .fault := rfl

/-- The small axiom of a store: `{slot0 ↦ w} store slot0 x {slot0 ↦ x}`. -/
theorem store0_triple (w x : Nat) :
    Triple (PMap.pointsTo SlotEff.slot0 w) (opSem.stepPartial (.store .slot0) [mkNat x])
      (fun _ => PMap.pointsTo SlotEff.slot0 x) := by
  intro s hs
  have hs : s = PMap.single SlotEff.slot0 w := hs
  subst hs
  exact PMap.set_single (A := Part) SlotEff.slot0 w x

/-- The store, framed by the part of `slot1`. -/
example (w x u : Nat) :
    Triple (PMap.pointsTo SlotEff.slot0 w ∗ PMap.pointsTo SlotEff.slot1 u)
      (opSem.stepPartial (.store .slot0) [mkNat x])
      (fun _ => PMap.pointsTo SlotEff.slot0 x ∗ PMap.pointsTo SlotEff.slot1 u) :=
  opSem.frame opSem_lawful (store0_triple w x) _

/-- A store to `slot0` and a load of `slot1` commute on each total state. -/
example (s : State Part) (x : Nat) :
    (opSem.stepOutcome (.store .slot0) [mkNat x]).andThen (opSem.stepOutcome (.load .slot1) []) s =
      ((opSem.stepOutcome (.load .slot1) []).andThen
        (opSem.stepOutcome (.store .slot0) [mkNat x]) s).map fun r => (r.1.swap, r.2) :=
  opSem.stepOutcome_comm opSem_lawful
    (o₁ := Sonatina.Checks.M1.Op.store .slot0) (o₂ := Sonatina.Checks.M1.Op.load .slot1)
    (fun e h₁ h₂ => by
      simp only [Sonatina.Checks.M1.sig, List.mem_singleton] at h₁ h₂
      rw [h₁] at h₂
      cases h₂)
    [mkNat x] [] s (fun h => by cases h) (fun h => by cases h)

/-- The step of an operation on a total state has the result of `stepGlobal`. -/
example (s : State Part) :
    opSem.stepOutcome (.load .slot1) [] s = .ok ([mkNat (s .slot1)], s) ↔
      opSem.stepGlobal (.load .slot1) [] s = some ([mkNat (s .slot1)], s) :=
  (opSem.stepGlobal_eq_some_iff _ _ _ _).symm

/-! ### 3. Axiom audit -/

/-- info: 'Sonatina.Outcome.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Outcome.map

/-- info: 'Sonatina.Cmd.andThen' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Cmd.andThen

/-- info: 'Sonatina.instSepAlgPMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.instSepAlgPMap

/-- info: 'Sonatina.PMap.total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.total

/-- info: 'Sonatina.PMap.restrict' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.restrict

/-- info: 'Sonatina.PMap.single' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.single

/-- info: 'Sonatina.PMap.set' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.set

/-- info: 'Sonatina.PMap.readList' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.readList

/-- info: 'Sonatina.PMap.writeList' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.writeList

/-- info: 'Sonatina.PMap.load' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.load

/-- info: 'Sonatina.PMap.store' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.store

/-- info: 'Sonatina.readFootprint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.readFootprint

/-- info: 'Sonatina.applyFootprint' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.applyFootprint

/-- info: 'Sonatina.OpSem.outcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.outcome

/-- info: 'Sonatina.OpSem.stepGlobal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepGlobal

/-- info: 'Sonatina.OpSem.stepOutcome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepOutcome

/-- info: 'Sonatina.OpSem.stepPartial' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepPartial

end Sonatina.Checks.Separation
