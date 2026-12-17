import Sonatina.Resources.HeapMachine
import Sonatina.Resources.IteratedSeparation

/-!
# Checks for partial maps, heap framing and iterated separation
-/

set_option autoImplicit false

universe k v f r x a

namespace Sonatina.Checks.StateSeparation

open Prelude Prelude.Container

/-! ### Partial-map separation -/

theorem checkFrameFreeHigh {a b c : Option (ULift.{1} Nat)} (j : PRSA.Join a b c) (h : a ≠ none) :
    b = none :=
  PMap.frameFree j h

theorem checkSetSepUpdated (v w u : Nat) :
    ((PMap.setSep (A := fun _ : Bool => Nat)
      (PMap.singleSep true v (PMap.single false w) rfl) true u rfl) false) =
      ⟨⟨rfl⟩⟩ :=
  rfl

theorem checkSetSepUpdatedTrue (v w u : Nat) :
    ((PMap.setSep (A := fun _ : Bool => Nat)
      (PMap.singleSep true v (PMap.single false w) rfl) true u rfl) true) =
      ⟨⟨rfl⟩⟩ :=
  rfl

theorem checkSetSepRead (w u : Nat) :
    ((PMap.single (A := fun _ : Bool => Nat) false w).set true u) true = some u :=
  rfl

def checkHighHeapSingle (k : ULift.{1} Nat) (v : ULift.{1} Nat) :
    Heap.PointsTo k v (PMap.single k v) :=
  Heap.PointsTo.single k v

theorem checkPMapSetSame (p : PMap (fun _ : Bool => Nat)) (i : Bool) (v : Nat) :
    p.set i v i = some v :=
  PMap.set_same p i v

theorem checkPMapSetOther (p : PMap (fun _ : Bool => Nat)) {i j : Bool} (h : j ≠ i) (v : Nat) :
    p.set i v j = p j :=
  PMap.set_other p h v

theorem checkPMapSingleSame (i : Bool) (v : Nat) :
    PMap.single (A := fun _ : Bool => Nat) i v i = some v :=
  PMap.single_same (A := fun _ : Bool => Nat) i v

theorem checkPMapSingleOther {i j : Bool} (h : j ≠ i) (v : Nat) :
    PMap.single (A := fun _ : Bool => Nat) i v j = none :=
  PMap.single_other (A := fun _ : Bool => Nat) h v

/-! ### Framed heap load, store, separation refutation, and commutation -/

section HeapChecks

def checkLoadUnder {F : Heap Nat Nat → Type f} (k w : Nat) {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.LoadOk w (PRSA.Star (Heap.PointsTo k w) F) (Heap.machine (.load k, p)) :=
  Heap.loadUnder h id

theorem checkLoadEmptyFrame (w : Nat) :
    (Heap.loadUnder (k := 5) (w := w) (F := PRSA.Emp)
      { px := PRSA.eqvRefl _
        sep := PRSA.idRight (PMap.single (A := fun _ : Nat => Nat) 5 w)
        qx := PRSA.eqvRefl _ } id).1 = ⟨rfl⟩ :=
  rfl

def checkStoreUnder {F : Heap Nat Nat → Type f} (k w v : Nat) {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.StoreOk (PRSA.Star (Heap.PointsTo k v) F) (Heap.machine (.store k v, p)) :=
  Heap.storeUnder v h id

theorem checkDisjointKeys {i j v₁ v₂ : Nat} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo i v₁) (Heap.PointsTo j v₂) p) : i ≠ j :=
  Heap.pointsToStarNe h

theorem checkCollidingKeysEmpty {v₁ v₂ : Nat} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo 5 v₁) (Heap.PointsTo 5 v₂) p) : False :=
  Heap.pointsToStarNe h rfl

def checkJoinExclusiveEmpty {x y : Nat} {c : Option Nat} (j : PRSA.Join (some x) (some y) c) :
    Empty :=
  j.elim

theorem checkCommute {α : Type a} {i j v₁ v₂ : Nat} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo i v₁) (Heap.PointsTo j v₂) p) (v : Nat) :
    (Heap.machine (K := Nat) (V := Nat)).congruence (α := α) |>.Commute (.store i v) (.load j) :=
  Heap.commuteOfStar h v

theorem checkMissingKey : Heap.machine (.load 7, PMap.single (A := fun _ : Nat => Nat) 5 42) = Sum.inl () :=
  rfl

def checkPointsToResp {k v : Nat} {a b : Heap Nat Nat}
    (e : PRSA.Eqv a b) (h : Heap.PointsTo k v a) : Heap.PointsTo k v b :=
  Heap.PointsTo.resp e h

section Elimination

variable {K : Type k} {V : Type v} [DecidableEq K]
  {k : K} {w : V} {F : Heap K V → Type f} {p : Heap K V}

def checkLoadOkElim (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.LoadOk.Witness w (PRSA.Star (Heap.PointsTo k w) F) (Heap.machine (.load k, p)) :=
  Heap.LoadOk.elim (Heap.loadUnder h id)

def checkStoreOkElim (v : V) (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.StoreOk.Witness (PRSA.Star (Heap.PointsTo k v) F) (Heap.machine (.store k v, p)) :=
  Heap.StoreOk.elim (Heap.storeUnder v h id)

end Elimination

theorem checkMachineLoadStar {k w : Nat} {F : Heap Nat Nat → Type f} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.machine (.load k, p) = .inr (w, p) :=
  Heap.machine_load_of_star h

theorem checkMachineStoreStar {k w : Nat} (v : Nat) {F : Heap Nat Nat → Type f} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.machine (.store k v, p) = .inr (⟨⟩, PMap.set p k v) :=
  Heap.machine_store_of_star v h

def checkLoadUnderEq {k w : Nat} {F : Heap Nat Nat → Type f} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    PRSA.Star (Heap.PointsTo k w) F p :=
  Heap.loadUnder_eq h id

def checkStoreUnderEq {k w : Nat} (v : Nat) {F : Heap Nat Nat → Type f} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    PRSA.Star (Heap.PointsTo k v) F (PMap.set p k v) :=
  Heap.storeUnder_eq v h id

end HeapChecks

/-! ### Iterated separating conjunction (`Stars`) -/

section IteratedChecks

variable {R : Type r} [PRSA R] {X : Type x}

theorem checkFocusUnfocusHere (P : X → R → Type a) (x : X) (xs : List X) {r : R}
    (h : Stars P (x :: xs) r) :
    Stars.unfocus P (x :: xs) .here (Stars.focus P (x :: xs) .here h) = h :=
  Stars.unfocusFocus_here P x xs h

def threeHeap : Heap Nat Nat :=
  (((PMap.single (A := fun _ : Nat => Nat) 30 31).set 20 21).set 10 11)

def threeStars : Stars (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] threeHeap :=
  { px := PRSA.eqvRefl _
    sep := PMap.singleSep 10 11 ((PMap.single 30 31).set 20 21) rfl
    qx :=
      { px := PRSA.eqvRefl _
        sep := PMap.singleSep 20 21 (PMap.single 30 31) rfl
        qx :=
          { px := PRSA.eqvRefl _
            sep := PRSA.idRight (PMap.single 30 31)
            qx := ⟨PRSA.eqvRefl (fun _ => none)⟩ } } }

theorem checkUnfocusThereAllCells :
    let rt :=
      Stars.unfocus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here)
        (Stars.focus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here) threeStars)
    (rt.left 10 = some 11) ∧ (rt.qx.left 20 = some 21) ∧ (rt.qx.qx.left 30 = some 31) :=
  ⟨rfl, rfl, rfl⟩

theorem checkFocusThereValue :
    (Stars.focus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here)
      threeStars).left 20 = some 21 :=
  rfl

theorem checkUnfocusThereValue :
    (Stars.unfocus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here)
      (Stars.focus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here)
        threeStars)).qx.left 20 = some 21 :=
  rfl

def checkStarsMapWith :
    Stars (fun k s => ULift.{1} (Heap.PointsTo k (k + 1) s)) [10, 20, 30] threeHeap :=
  Stars.mapWith (l := fun _ => none) (fun _ {_ _} _ px => ⟨px⟩) [10, 20, 30]
    (PRSA.idLeft threeHeap) threeStars

def checkOthersMapWith :
    Others (fun k s => ULift.{1} (Heap.PointsTo k (k + 1) s)) [10, 20, 30] (.there .here)
      ((Stars.focus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here) threeStars).right) :=
  Others.mapWith (l := fun _ => none) (fun _ {_ _} _ px => ⟨px⟩) [10, 20, 30] (.there .here)
    (PRSA.idLeft _)
    (Stars.focus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here) threeStars).qx

def checkLoadUnderStarsHigh (P : Nat → Heap Nat Nat → Type 1) (k w : Nat) (xs : List Nat)
    {p : Heap Nat Nat} (h : PRSA.Star (Heap.PointsTo k w) (Stars P xs) p) :
    Heap.LoadOk w (PRSA.Star (Heap.PointsTo k w) (Stars P xs)) (Heap.machine (.load k, p)) :=
  Heap.loadUnder h id

end IteratedChecks

/-- info: 'Sonatina.PMap.set' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.set

/-- info: 'Sonatina.Heap.machineLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.machineLocal

/-- info: 'Sonatina.Heap.framed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.framed

/-- info: 'Sonatina.Heap.pointsToStarNe' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.pointsToStarNe

/-- info: 'Sonatina.Heap.loadUnder' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.loadUnder

/-- info: 'Sonatina.Heap.storeUnder' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.storeUnder

/-- info: 'Sonatina.Heap.commuteOfStar' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.commuteOfStar

/-- info: 'Sonatina.Stars.focus' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Stars.focus

/-- info: 'Sonatina.Stars.unfocus' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Stars.unfocus

/-- info: 'Sonatina.Stars.mapWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Stars.mapWith

/-- info: 'Sonatina.PMap.frameFree' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.frameFree

/-- info: 'Sonatina.PMap.setSep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.setSep

/-- info: 'Sonatina.Others.mapWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Others.mapWith

/-- info: 'Sonatina.Checks.StateSeparation.checkUnfocusThereValue' does not depend on any axioms -/
#guard_msgs in
#print axioms checkUnfocusThereValue

/-- info: 'Sonatina.Checks.StateSeparation.checkFocusUnfocusHere' does not depend on any axioms -/
#guard_msgs in
#print axioms checkFocusUnfocusHere

/-- info: 'Sonatina.Checks.StateSeparation.checkUnfocusThereAllCells' does not depend on any axioms -/
#guard_msgs in
#print axioms checkUnfocusThereAllCells

/-- info: 'Sonatina.Checks.StateSeparation.checkSetSepUpdatedTrue' does not depend on any axioms -/
#guard_msgs in
#print axioms checkSetSepUpdatedTrue

/-- info: 'Sonatina.Checks.StateSeparation.checkHighHeapSingle' does not depend on any axioms -/
#guard_msgs in
#print axioms checkHighHeapSingle

/-- info: 'Sonatina.Stars.unfocusFocus_here' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Stars.unfocusFocus_here

/-- info: 'Sonatina.Heap.PointsTo.single' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.PointsTo.single

/-- info: 'Sonatina.PMap.set_same' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.set_same

/-- info: 'Sonatina.PMap.set_other' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.set_other

/-- info: 'Sonatina.PMap.single_same' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.single_same

/-- info: 'Sonatina.PMap.single_other' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.single_other

/-- info: 'Sonatina.Heap.PointsTo.resp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.PointsTo.resp

/-- info: 'Sonatina.Heap.LoadOk.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.LoadOk.elim

/-- info: 'Sonatina.Heap.StoreOk.elim' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.StoreOk.elim

/-- info: 'Sonatina.Heap.machine_load_of_star' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.machine_load_of_star

/-- info: 'Sonatina.Heap.machine_store_of_star' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.machine_store_of_star

/-- info: 'Sonatina.Heap.loadUnder_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.loadUnder_eq

/-- info: 'Sonatina.Heap.storeUnder_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.storeUnder_eq

namespace HiddenRead

open Heap (outside avoids)

/-- The sent heap owns only false. The retained heap owns only true. -/
def sent (a : Nat) : Heap Bool Nat := PMap.single false a
def kept (b : Nat) : Heap Bool Nat := PMap.single true b
def whole (a b : Nat) : Heap Bool Nat := (kept b).set false a

def split (a b : Nat) : PRSA.Sep (sent a) (kept b) (whole a b) :=
  PMap.singleSep (A := fun _ : Bool => Nat) false a (kept b) rfl

private def readDiscard (key : Bool) : Free (Heap.container Bool Nat) Unit :=
  .request (.load key) fun _ => .pure ()

theorem indistinguishable (a b : Nat) :
    Heap.machine.run (readDiscard false) (whole a b) =
    Heap.machine.run (readDiscard true) (whole a b) := rfl

theorem allowed (a : Nat) :
    Heap.machine.run (readDiscard false) (sent a) = .inr ((), sent a) := rfl

theorem denied (a : Nat) : Heap.machine.run (readDiscard true) (sent a) = .inl () := rfl

/-- Locality holds even for the call that fails on the sent heap. -/
def stillLocal (a b : Nat) :
    LocalAt (fun _ : Unit => Unit) (kept b)
      (Heap.machine.run (readDiscard true) (sent a))
      (Heap.machine.run (readDiscard true) (whole a b)) :=
  Heap.machineLocal.run (readDiscard true) (split a b)

def onlyOwn (a b : Nat) :
    FreeDep (outside (kept b)) (fun _ => Unit) ((readDiscard false).thread (whole a b)) :=
  avoids (readDiscard false) (split a b) (allowed a)

/-- A protected cell remains inaccessible even when the retained frame
also contains another cell. -/
def protectedSubheap (a b c : Nat) :
    let shared : Heap Nat Nat := PMap.single 2 c
    let frame := shared.set 1 b
    let read : Free (Heap.container Nat Nat) Nat := .request (.load 0) .pure
    FreeDep (outside shared) (fun _ => Unit) (read.thread (frame.set 0 a)) :=
  Heap.protects (PMap.singleSep (A := fun _ : Nat => Nat) 0 a ((PMap.single 2 c).set 1 b) rfl)
    ⟨PMap.single 1 b, PMap.singleSep (A := fun _ : Nat => Nat) 1 b (PMap.single 2 c) rfl⟩
    (.request (.load 0) .pure) (out := (a, PMap.single 0 a)) rfl

theorem cannotPeek (a b : Nat)
    (h : FreeDep (outside (kept b)) (fun _ => Unit) ((readDiscard true).thread (whole a b))) :
    False :=
  nomatch h.parts.1.down

end HiddenRead

end Sonatina.Checks.StateSeparation
