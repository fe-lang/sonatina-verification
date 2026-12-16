import Sonatina.Resources.HeapMachine
import Sonatina.Resources.IteratedSeparation

/-!
# Checks for partial maps, heap framing and iterated separation
-/

set_option autoImplicit false

universe k v f r x a

namespace Sonatina.Checks.StateSeparation

open Prelude Prelude.Container
open scoped Prelude

/-! ### Partial-map separation -/

def checkFrameFreeHigh {a b c : Option (ULift.{1} Nat)} (j : PRSA.Join a b c) (h : a ≠ none) :
    b ≡ none :=
  PMap.frameFree j h

def checkSetSepUpdated (v w u : Nat) :
    ((PMap.setSep (A := fun _ : Bool => Nat)
      (PMap.singleSep true v (PMap.single false w) .refl) true u .refl) false) ≡
      .refl :=
  .refl

def checkSetSepUpdatedTrue (v w u : Nat) :
    ((PMap.setSep (A := fun _ : Bool => Nat)
      (PMap.singleSep true v (PMap.single false w) .refl) true u .refl) true) ≡
      .refl :=
  .refl

def checkSetSepRead (w u : Nat) :
    ((PMap.single (A := fun _ : Bool => Nat) false w).set true u) true ≡ some u :=
  .refl

def checkHighHeapSingle (k : ULift.{1} Nat) (v : ULift.{1} Nat) :
    Heap.PointsTo k v (PMap.single k v) :=
  Heap.PointsTo.single k v

def checkPMapSetSame (p : PMap (fun _ : Bool => Nat)) (i : Bool) (v : Nat) :
    p.set i v i ≡ some v :=
  PMap.set_same p i v

def checkPMapSetOther (p : PMap (fun _ : Bool => Nat)) {i j : Bool} (h : Refute (j ≡ i)) (v : Nat) :
    p.set i v j ≡ p j :=
  PMap.set_other p h v

def checkPMapSingleSame (i : Bool) (v : Nat) :
    PMap.single (A := fun _ : Bool => Nat) i v i ≡ some v :=
  PMap.single_same (A := fun _ : Bool => Nat) i v

def checkPMapSingleOther {i j : Bool} (h : Refute (j ≡ i)) (v : Nat) :
    PMap.single (A := fun _ : Bool => Nat) i v j ≡ none :=
  PMap.single_other (A := fun _ : Bool => Nat) h v

/-! ### Framed heap load, store, separation refutation, and commutation -/

section HeapChecks

def checkLoadUnder {F : Heap Nat Nat → Type f} (k w : Nat) {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.LoadOk w (PRSA.Star (Heap.PointsTo k w) F) (Heap.machine (.load k, p)) :=
  Heap.loadUnder h id

example (w : Nat) :
    (Heap.loadUnder (k := 5) (w := w) (F := PRSA.Emp)
      { px := fun _ => .refl
        sep := PRSA.idRight (PMap.single (A := fun _ : Nat => Nat) 5 w)
        qx := fun _ => .refl } id).1.down ≡ .refl :=
  .refl

def checkStoreUnder {F : Heap Nat Nat → Type f} (k w v : Nat) {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.StoreOk (PRSA.Star (Heap.PointsTo k v) F) (Heap.machine (.store k v, p)) :=
  Heap.storeUnder v h id

def checkDisjointKeys {i j v₁ v₂ : Nat} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo i v₁) (Heap.PointsTo j v₂) p) : Refute (i ≡ j) :=
  Heap.pointsToStarNe h

def checkCollidingKeysEmpty {v₁ v₂ : Nat} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo 5 v₁) (Heap.PointsTo 5 v₂) p) : Empty :=
  Heap.pointsToStarNe h .refl

def checkJoinExclusiveEmpty {x y : Nat} {c : Option Nat} (j : PRSA.Join (some x) (some y) c) :
    Empty :=
  j.elim

def checkCommute {α : Type a} {i j v₁ v₂ : Nat} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo i v₁) (Heap.PointsTo j v₂) p) (v : Nat) :
    (Heap.machine (K := Nat) (V := Nat)).congruence (α := α) |>.Commute (.store i v) (.load j) :=
  Heap.commuteOfStar h v

example : Heap.machine (.load 7, PMap.single (A := fun _ : Nat => Nat) 5 42) ≡ Sum.inl () :=
  .refl

def checkPointsToResp {k v : Nat} {a b : Heap Nat Nat}
    (e : PRSA.Eqv a b) (h : Heap.PointsTo k v a) : Heap.PointsTo k v b :=
  Heap.PointsTo.resp e h

section Elimination

variable {K : Type k} {V : Type v} [DecidableEq K]
  {k : K} {w : V} {F : Heap K V → Type f} {p : Heap K V}

def checkLoadOkElim (h : PRSA.Star (Heap.PointsTo k w) F p) :
    (res : V × Heap K V) × (Heap.machine (.load k, p) ≡ .inr res) ×
      ULift.{v} (res.1 ≡ w) × ULift.{v} (PRSA.Star (Heap.PointsTo k w) F res.2) :=
  Heap.LoadOk.elim (Heap.loadUnder h id)

def checkStoreOkElim (v : V) (h : PRSA.Star (Heap.PointsTo k w) F p) :
    (res : PUnit.{v + 1} × Heap K V) × (Heap.machine (.store k v, p) ≡ .inr res) ×
      PRSA.Star (Heap.PointsTo k v) F res.2 :=
  Heap.StoreOk.elim (Heap.storeUnder v h id)

end Elimination

def checkMachineLoadStar {k w : Nat} {F : Heap Nat Nat → Type f} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.machine (.load k, p) ≡ .inr (w, p) :=
  Heap.machine_load_of_star h

def checkMachineStoreStar {k w : Nat} (v : Nat) {F : Heap Nat Nat → Type f} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.machine (.store k v, p) ≡ .inr (⟨⟩, PMap.set p k v) :=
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

def checkFocusUnfocusHere (P : X → R → Type a) (x : X) (xs : List X) {r : R}
    (h : Stars P (x :: xs) r) :
    Stars.unfocus P (x :: xs) .here (Stars.focus P (x :: xs) .here h) ≡ h :=
  Stars.unfocusFocus_here P x xs h

def threeHeap : Heap Nat Nat :=
  (((PMap.single (A := fun _ : Nat => Nat) 30 31).set 20 21).set 10 11)

def threeStars : Stars (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] threeHeap :=
  { px := fun _ => .refl
    sep := PMap.singleSep 10 11 ((PMap.single 30 31).set 20 21) .refl
    qx :=
      { px := fun _ => .refl
        sep := PMap.singleSep 20 21 (PMap.single 30 31) .refl
        qx :=
          { px := fun _ => .refl
            sep := PRSA.idRight (PMap.single 30 31)
            qx := ⟨PRSA.eqvRefl (fun _ => none)⟩ } } }

def checkUnfocusThereAllCells :
    let rt :=
      Stars.unfocus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here)
        (Stars.focus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here) threeStars)
    (rt.px 10, rt.qx.px 20, rt.qx.qx.px 30) ≡ (.refl, .refl, .refl) :=
  .refl

def checkFocusThereValue :
    ((Stars.focus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here)
      threeStars).px 20) ≡ .refl :=
  .refl

def checkUnfocusThereValue :
    ((Stars.unfocus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here)
      (Stars.focus (fun k => Heap.PointsTo k (k + 1)) [10, 20, 30] (.there .here)
        threeStars)).qx.px 20) ≡ .refl :=
  .refl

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

/-- info: 'Sonatina.Heap.loadLoadCommute' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.loadLoadCommute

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

variable {K : Type k} {V : Type v} {A : Type a} [DecidableEq K]

private def key : Heap.Op K V → K
  | .load i | .store i _ => i

/-- The selected key is outside the retained heap. Follow only the machine's actual reply. -/
def outside (frame : Heap K V) : DepPoly ((Heap.container K V).runtime (Heap K V) Unit) where
  Pre q := frame (key q.1) ≡ none
  Post q _ d := Heap.machine q ≡ d

private def freeKey {p f w : Heap K V} (σ : PRSA.Sep p f w)
    (op : Heap.Op K V) {r : (Heap.container K V).Pos op × Heap K V}
    (success : Heap.machine (op, p) ≡ .inr r) : f (key op) ≡ none :=
  PMap.frameFree (σ (key op)) fun missing => by
    cases op with
    | load i =>
      change p i = none at missing
      change Heap.loadOut (p i) p ≡ .inr r at success
      rw [missing] at success
      exact (Identity.inlNotInr success).elim
    | store i x =>
      change p i = none at missing
      change Heap.storeOut (p i) (p.set i x) ≡ .inr r at success
      rw [missing] at success
      exact (Identity.inlNotInr success).elim

/-- Successful execution on the sent heap excludes access to the retained keys
at every load and store along the actual whole-heap execution. -/
def avoids : (x : Free (Heap.container K V) A) → {p f w : Heap K V} → PRSA.Sep p f w →
    {out : A × Heap K V} → Heap.machine.run x p ≡ .inr out →
    FreeDep (outside f) (fun _ => Unit) (x.thread w)
  | .pure _, _, _, _, _, _, _ => .pure ()
  | .request op next, p, f, w, σ, _, ok =>
    let rest := Free.resume (R := Heap K V) (E := Unit) next
    Sum.casesOn (motive := fun r => Heap.machine (op, p) ≡ r →
        FreeDep (outside f) (fun _ => Unit) (.request (op, w) rest)) (Heap.machine (op, p))
      (fun _ h => (Identity.inlNotInr
        ((Identity.cong (fun r => (rest r).run Heap.machine) h.symm).trans ok)).elim)
      (fun r h =>
        let succ := (Identity.cong (fun r => (rest r).run Heap.machine) h.symm).trans ok
        let ext := Identity.transport
            (fun v => LocalAt (fun _ : Unit => Unit) f v (Heap.machine (op, w))) h
            (Heap.machineLocal σ op)
        .request (freeKey σ op h) fun _ reply =>
          Identity.transport (fun d => FreeDep (outside f) (fun _ => Unit) (rest d))
            (ext.2.2.down.symm.trans reply) (avoids (next r.1) ext.2.1 succ)) .refl

/-- A protected part of the retained heap is also outside every primitive access. -/
def protects {P : PRSA.Poly (Heap K V)} {t f : Heap K V} (s : P.Issue t)
    (keep : (r : Heap K V) × PRSA.Sep r f s.frame)
    (x : Free (Heap.container K V) A)
    {out : A × Heap K V} (ok : Heap.machine.run x s.sent ≡ .inr out) :
    FreeDep (outside f) (fun _ => Unit) (x.thread t) :=
  let restrict : (outside s.frame).Map (outside f) := fun q h =>
    let i := key q.1
    let j := Identity.transport (PRSA.Join (keep.1 i) (f i)) h (keep.2 i)
    ⟨(PRSA.Join.empty j).2, fun _ same => same⟩
  FreeDep.mapSpec restrict _ (avoids x s.split ok)

/-- The sent heap owns only false. The retained heap owns only true. -/
def sent (a : Nat) : Heap Bool Nat := PMap.single false a
def kept (b : Nat) : Heap Bool Nat := PMap.single true b
def whole (a b : Nat) : Heap Bool Nat := (kept b).set false a

def split (a b : Nat) : PRSA.Sep (sent a) (kept b) (whole a b) :=
  PMap.singleSep (A := fun _ : Bool => Nat) false a (kept b) .refl

private def readDiscard (key : Bool) : Free (Heap.container Bool Nat) Unit :=
  .request (.load key) fun _ => .pure ()

def indistinguishable (a b : Nat) :
    Heap.machine.run (readDiscard false) (whole a b) ≡
    Heap.machine.run (readDiscard true) (whole a b) := .refl

def allowed (a : Nat) :
    Heap.machine.run (readDiscard false) (sent a) ≡ .inr ((), sent a) := .refl

def denied (a : Nat) : Heap.machine.run (readDiscard true) (sent a) ≡ .inl () := .refl

/-- Locality holds even for the call that fails on the sent heap. -/
def stillLocal (a b : Nat) :
    LocalAt (fun _ : Unit => Unit) (kept b)
      (Heap.machine.run (readDiscard true) (sent a))
      (Heap.machine.run (readDiscard true) (whole a b)) :=
  Heap.machineLocal.run (readDiscard true) (split a b)

def onlyOwn (a b : Nat) :
    FreeDep (outside (kept b)) (fun _ => Unit) ((readDiscard false).thread (whole a b)) :=
  avoids (readDiscard false) (split a b) (allowed a)

def cannotPeek (a b : Nat)
    (h : FreeDep (outside (kept b)) (fun _ => Unit) ((readDiscard true).thread (whole a b))) :
    Empty :=
  Identity.someNotNone h.parts.1

end HiddenRead

end Sonatina.Checks.StateSeparation
