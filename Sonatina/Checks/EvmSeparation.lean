import Sonatina.EvmSeparation

/-!
# Checks of the heap machine and of the storage of a layout

1. The heap machine on a heap with the keys `1` and `2`, at arbitrary values. The part with the
   key `1` runs a write with the key `2` as the frame: the checks eliminate the part of the
   last heap, its composition with the frame, and the condition of the key `1`. The separation
   of the two keys gives the commutation of the write at `1` with the read at `2`, and the
   identity of the two runs is `.refl`.
2. The storage of a layout with the slots `5` and `6` and one array of two words at the base
   `10`, at an arbitrary state of the tokens. The whole storage has the key `7` in addition,
   with an arbitrary word. A write of the slot `5` and a write of the index `1` of the array
   run on the whole storage with the key `7` as the frame. The checks eliminate the part of the
   last storage at the keys of the layout, the composition with the frame at the key `7`, the
   conjunction of the layout at the state with the write of the token, and the cell of the key
   `7` that the layout does not own.
3. Axiom audit of the definitions of `Sonatina.HeapMachine`, of
   `Sonatina.IteratedSeparation`, and of the storage of `Sonatina.EvmSeparation`.

The kernel compares the two sides of each identity.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmSeparation

open Prelude Prelude.Container
open scoped Prelude

/-- The heap with one key. -/
abbrev one (k v : Nat) : Heap Nat Nat := PMap.single k v

/-! ### 1. The heap machine -/

/-- The heap with the keys `1` and `2`. -/
def two (a b : Nat) : Heap Nat Nat := PMap.set (one 2 b) 1 a

/-- The heap with the two keys is the composition of the heaps with one key. -/
def twoSep (a b : Nat) : PRSA.Sep (one 1 a) (one 2 b) (two a b) :=
  PMap.singleSep 1 a (one 2 b) .refl

/-- `1 ↦ a ∗ 2 ↦ b`. -/
def star (a b : Nat) : PRSA.Star (Heap.PointsTo 1 a) (Heap.PointsTo 2 b) (two a b) :=
  { px := PRSA.eqvRefl (one 1 a), sep := twoSep a b, qx := PRSA.eqvRefl (one 2 b) }

set_option smartUnfolding false in
/-- The evidence of the framed specification at a write of the key `1`: a part of the last
heap, its composition with the frame, and the condition of the key `1`. -/
def framedStore (a b x : Nat) :
    (part : Heap Nat Nat) × PRSA.Sep part (one 2 b) (PMap.set (two a b) 1 x) ×
      Heap.PointsTo 1 x part :=
  Heap.framed (Heap.PointsTo 2 b) (.store 1 x, two a b)
    { px := ⟨a, PRSA.eqvRefl (one 1 a)⟩, sep := twoSep a b, qx := PRSA.eqvRefl (one 2 b) }

set_option smartUnfolding false in
example (a b x : Nat) : (framedStore a b x).1 1 ≡ some x := .refl

set_option smartUnfolding false in
example (a b x : Nat) : (framedStore a b x).1 2 ≡ none := .refl

set_option smartUnfolding false in
/-- The composition of the part with the frame, at the key of the frame. -/
def framedStoreJoin (a b x : Nat) : some b ≡ some b := (framedStore a b x).2.1 2

set_option smartUnfolding false in
example (a b x : Nat) : framedStoreJoin a b x ≡ .refl := .refl

set_option smartUnfolding false in
/-- The condition of the key `1`, at the key `1`. -/
def framedStoreCell (a b x : Nat) : some x ≡ some x := (framedStore a b x).2.2 1

set_option smartUnfolding false in
example (a b x : Nat) : framedStoreCell a b x ≡ .refl := .refl

/-- A write at the key `1`, and then a read at the key `2`. -/
def storeLoad (x : Nat) : Free (Heap.container Nat Nat) Nat :=
  .request (.store 1 x) fun _ => .request (.load 2) fun u => .pure u

/-- A read at the key `2`, and then a write at the key `1`. -/
def loadStore (x : Nat) : Free (Heap.container Nat Nat) Nat :=
  .request (.load 2) fun u => .request (.store 1 x) fun _ => .pure u

/-- The two orders have one run, from the separation of the two keys. -/
def commuted (a b x : Nat) :
    Heap.machine.run (storeLoad x) (two a b) ≡ Heap.machine.run (loadStore x) (two a b) :=
  Heap.commuteOfStar (star a b) x (fun _ u => .pure u) (two a b)

set_option smartUnfolding false in
example (a b x : Nat) :
    Heap.machine.run (storeLoad x) (two a b) ≡ .inr (b, PMap.set (two a b) 1 x) := .refl

set_option smartUnfolding false in
example (a b x : Nat) : commuted a b x ≡ .refl := .refl

/-! ### 2. The storage of a layout -/

/-- A refutation from a decision that is not a yes. -/
def refuteOf {α : Type} : (d : Dec α) → d.isYes ≡ false → Refute α
  | .yes _, e => fun _ => Identity.transport (fun b => bif b then Unit else Empty) e ()
  | .no r, _ => r

/-- Two slots, and one array of two words. -/
def lay : Layout := ⟨[5, 6], [(10, 2)]⟩

section

variable (s : State EvmPart)

/-- The heap of the index `0` of the array. -/
def arr0 : Heap Nat Nat := one (10 + 0) (s (.array 10 2) 0)

/-- The heap of the array. -/
def arr1 : Heap Nat Nat := PMap.set (arr0 s) (10 + 1) (s (.array 10 2) 1)

/-- The conjunction of the indices of the array. -/
def cells : Stars (Layout.CellAt 10 (s (.array 10 2))) (Layout.indices 2) (arr1 s) :=
  { px := PRSA.eqvRefl (one (10 + 1) (s (.array 10 2) 1)),
    sep := PMap.singleSep (10 + 1) (s (.array 10 2) 1) (arr0 s) .refl,
    qx := { px := PRSA.eqvRefl (arr0 s), sep := PRSA.idRight (arr0 s),
            qx := PRSA.eqvRefl (PRSA.unit : Heap Nat Nat) } }

/-- The conjunction of the arrays. -/
def arrays : Stars (Layout.ArrayAt s) lay.arrays (arr1 s) :=
  { px := cells s, sep := PRSA.idRight (arr1 s),
    qx := PRSA.eqvRefl (PRSA.unit : Heap Nat Nat) }

/-- The heap of the slots. -/
def slotHeap : Heap Nat Nat := PMap.set (one 6 (s (.slot 6))) 5 (s (.slot 5))

/-- The conjunction of the slots. -/
def slots : Stars (Layout.SlotAt s) lay.slots (slotHeap s) :=
  { px := PRSA.eqvRefl (one 5 (s (.slot 5))),
    sep := PMap.singleSep 5 (s (.slot 5)) (one 6 (s (.slot 6))) .refl,
    qx := { px := PRSA.eqvRefl (one 6 (s (.slot 6))),
            sep := PRSA.idRight (one 6 (s (.slot 6))),
            qx := PRSA.eqvRefl (PRSA.unit : Heap Nat Nat) } }

/-- The storage of the layout at the state. -/
def part : Heap Nat Nat := PMap.set (PMap.set (arr1 s) 6 (s (.slot 6))) 5 (s (.slot 5))

/-- The conjunction of the layout. -/
def holds : Layout.Holds lay s (part s) :=
  { px := slots s,
    sep := PMap.setSep (PMap.setSep (PRSA.idLeft (arr1 s)) 6 (s (.slot 6)) .refl) 5
      (s (.slot 5)) .refl,
    qx := arrays s }

/-- The whole storage: the storage of the layout, and the key `7` with a word. -/
def whole (w : Nat) : Heap Nat Nat := PMap.set (part s) 7 w

/-- The whole storage is the composition of the storage of the layout and the key `7`. -/
def wholeSep (w : Nat) : PRSA.Sep (part s) (one 7 w) (whole s w) :=
  PRSA.comm (PMap.singleSep 7 w (part s) .refl)

/-- The layout does not own the key `7`. -/
def unowned7 : Layout.Unowned lay 7 :=
  (.cons (refuteOf (decideEq 7 5) .refl) (.cons (refuteOf (decideEq 7 6) .refl) .nil),
    .cons (.cons (refuteOf (decideEq 7 (10 + 1)) .refl)
      (.cons (refuteOf (decideEq 7 (10 + 0)) .refl) .nil)) .nil)

/-! #### A write of the slot `5` -/

set_option smartUnfolding false in
example (w x : Nat) :
    Heap.machine (.store 5 x, whole s w) ≡ .inr (⟨⟩, PMap.set (whole s w) 5 x) := .refl

set_option smartUnfolding false in
/-- The evidence of the framed specification at the write of the slot `5`. -/
def slotResult (w x : Nat) :
    (p₁' : Heap Nat Nat) × PRSA.Sep p₁' (one 7 w) (PMap.set (whole s w) 5 x) ×
      Layout.Holds lay (s.set (.slot 5) x) p₁' :=
  Layout.framed lay (fun _ => Unit) (.store 5 x, whole s w)
    { px := ⟨s, .slot 5 .here, .refl, holds s⟩, sep := wholeSep s w, qx := () }

set_option smartUnfolding false in
example (w x : Nat) : (slotResult s w x).1 5 ≡ some x := .refl

set_option smartUnfolding false in
example (w x : Nat) : (slotResult s w x).1 6 ≡ some (s (.slot 6)) := .refl

set_option smartUnfolding false in
example (w x : Nat) : (slotResult s w x).1 11 ≡ some (s (.array 10 2) 1) := .refl

set_option smartUnfolding false in
example (w x : Nat) : (slotResult s w x).1 7 ≡ none := .refl

set_option smartUnfolding false in
/-- The composition with the frame, at the key of the frame. -/
def slotJoin (w x : Nat) : some w ≡ some w := (slotResult s w x).2.1 7

set_option smartUnfolding false in
example (w x : Nat) : slotJoin s w x ≡ .refl := .refl

-- The conjunction of the layout: the heap of the slot `5`, and its condition at the key `5`.
set_option smartUnfolding false in
example (w x : Nat) : (slotResult s w x).2.2.px.left 5 ≡ some x := .refl

set_option smartUnfolding false in
/-- The condition of the slot `5` in the conjunction of the layout, at the key `5`. -/
def slotCell (w x : Nat) : some x ≡ some x := (slotResult s w x).2.2.px.px 5

set_option smartUnfolding false in
example (w x : Nat) : slotCell s w x ≡ .refl := .refl

set_option smartUnfolding false in
/-- The key `7` keeps its cell. -/
def slotKept (w x : Nat) : some w ≡ some w :=
  Layout.storeKeeps (.slot 5 .here) x (wholeSep s w) (holds s) unowned7

set_option smartUnfolding false in
example (w x : Nat) : slotKept s w x ≡ .refl := .refl

/-! #### A write of the index `1` of the array -/

set_option smartUnfolding false in
/-- The evidence of the framed specification at the write of the index `1` of the array. -/
def indexResult (w x : Nat) :
    (p₁' : Heap Nat Nat) × PRSA.Sep p₁' (one 7 w) (PMap.set (whole s w) (10 + 1) x) ×
      Layout.Holds lay (s.set (.array 10 2) (setIndex (s (.array 10 2)) 1 x)) p₁' :=
  Layout.framed lay (fun _ => Unit) (.store (10 + 1) x, whole s w)
    { px := ⟨s, .index 10 2 .here 1 .here, .refl, holds s⟩, sep := wholeSep s w, qx := () }

set_option smartUnfolding false in
example (w x : Nat) : (indexResult s w x).1 11 ≡ some x := .refl

set_option smartUnfolding false in
example (w x : Nat) : (indexResult s w x).1 10 ≡ some (s (.array 10 2) 0) := .refl

set_option smartUnfolding false in
example (w x : Nat) : (indexResult s w x).1 5 ≡ some (s (.slot 5)) := .refl

set_option smartUnfolding false in
/-- The condition of the other index of the array in the conjunction of the layout, at its
key. -/
def indexCell (w x : Nat) : some (s (.array 10 2) 0) ≡ some (s (.array 10 2) 0) :=
  (indexResult s w x).2.2.qx.px.qx.px 10

set_option smartUnfolding false in
example (w x : Nat) : indexCell s w x ≡ .refl := .refl

set_option smartUnfolding false in
/-- The key `7` keeps its cell. -/
def indexKept (w x : Nat) : some w ≡ some w :=
  Layout.storeKeeps (.index 10 2 .here 1 .here) x (wholeSep s w) (holds s) unowned7

set_option smartUnfolding false in
example (w x : Nat) : indexKept s w x ≡ .refl := .refl

end

end Sonatina.Checks.EvmSeparation

/-! ### 3. Axiom audit -/

/-- info: 'Sonatina.Heap.machineLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.machineLocal

/-- info: 'Sonatina.Heap.framed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.framed

/-- info: 'Sonatina.Heap.pointsToStarNe' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.pointsToStarNe

/-- info: 'Sonatina.Heap.storeLoadCommute' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.storeLoadCommute

/-- info: 'Sonatina.Heap.commuteOfStar' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.commuteOfStar

/-- info: 'Sonatina.Heap.loadUnder' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.loadUnder

/-- info: 'Sonatina.Heap.storeUnder' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.storeUnder

/-- info: 'Sonatina.Stars.focus' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Stars.focus

/-- info: 'Sonatina.Stars.unfocus' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Stars.unfocus

/-- info: 'Sonatina.Others.mapWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Others.mapWith

/-- info: 'Sonatina.Layout.Access.load' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.Access.load

/-- info: 'Sonatina.Layout.Access.store' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.Access.store

/-- info: 'Sonatina.Layout.evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.evidence

/-- info: 'Sonatina.Layout.framed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.framed

/-- info: 'Sonatina.Layout.storeKeeps' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Layout.storeKeeps

/-- info: 'Sonatina.Checks.EvmSeparation.commuted' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmSeparation.commuted

/-- info: 'Sonatina.Checks.EvmSeparation.slotResult' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmSeparation.slotResult

/-- info: 'Sonatina.Checks.EvmSeparation.indexResult' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmSeparation.indexResult

/-- info: 'Sonatina.Checks.EvmSeparation.slotKept' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmSeparation.slotKept
