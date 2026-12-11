import Sonatina.Core.HeapMachine
import Sonatina.Core.IteratedSeparation

/-!
# Checks of partial-state, heap, and iterated separation

Symbolic `.refl` checks, concrete partial-state / `OpSem` / `Stars` checks, negative refutations,
and `#print axioms` guards exercising `Signature`, `Semantics`, `OperationMachine`,
`StateSeparation`, `HeapMachine`, and `IteratedSeparation`. Zero `smartUnfolding false`, zero
`kernel_rfl`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.StateSeparation

open Prelude Prelude.Container
open scoped Prelude

/-! ### Partial-map separation -/

def checkReadLocal {ι : Type} [DecidableEq ι] {A : ι → Type} (i : ι) (v : A i) (fr : PMap A)
    (free : fr i ≡ none) :
    PMap.ReadLocal ((PMap.single i v).readList [i]) ((fr.set i v).readList [i]) :=
  PMap.readLocal (PMap.singleSep i v fr free) [i]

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

/-! ### High-universe `noFault` and concrete local `OpSem` framing -/

section OpSemChecks

def checkNoFaultHigh {C : Container.{0, 0}} (m : Machine C (ULift.{1} Nat) Halt)
    (a : (C.runtime (ULift.{1} Nat) Halt).Shape) (pre : (noFault m).Pre a) (stopped : Halt)
    (post : (noFault m).Post a pre (.inl stopped)) (bad : stopped.IsFault) : Empty :=
  noFault.safe m a pre stopped post bad

abbrev TokSig : Signature Unit Bool where
  Op := Bool
  inVals _ := []
  outVals _ := [()]
  effects b := [b]

def tokEval : Bool → Footprint (fun _ : Bool => Nat) →
    Option (List (Tagged (fun _ : Unit => Nat)) × Footprint (fun _ : Bool => Nat))
  | _, [] => none
  | o, ⟨b, v⟩ :: [] =>
      match o, b with
      | true, true => some ([⟨(), v + 1⟩], [⟨true, v + 1⟩])
      | false, false => some ([⟨(), v + 1⟩], [⟨false, v + 1⟩])
      | true, false => none
      | false, true => none
  | _, _ :: _ :: _ => none

def tokSem : OpSem TokSig (fun _ => Nat) (fun _ => Nat) where
  eval o _ fp := tokEval o fp
  stopsOn _ _ _ := false

theorem tokSem_writesWithin : tokSem.WritesWithin := by
  intro o _ fp outs fp' heval x hx
  cases fp with
  | nil => cases heval
  | cons p rest =>
    cases rest with
    | nil =>
      cases p with
      | mk b v =>
        cases o <;> cases b <;> cases heval
        · cases hx with
          | head => exact List.mem_cons_self
          | tail _ h => cases h
        · cases hx with
          | head => exact List.mem_cons_self
          | tail _ h => cases h
    | cons _ _ => cases heval

def checkPartialOk (v w : Nat) :
    (match tokSem.partialMachine ((true, []), (PMap.single (A := fun _ : Bool => Nat) false w).set true v) with
     | .inr (outs, st) => (outs, st true, st false)
     | .inl _ => ([], none, none)) ≡
      ([⟨(), v + 1⟩], some (v + 1), some w) :=
  .refl

def checkPartialPreservesFrame (v w : Nat) :
    let part := PMap.single (A := fun _ : Bool => Nat) true v
    let frame := PMap.single (A := fun _ : Bool => Nat) false w
    let whole := frame.set true v
    LocalAt Halt.IsFault frame (tokSem.partialMachine ((true, []), part))
      (tokSem.partialMachine ((true, []), whole)) :=
  tokSem.partialLocal tokSem_writesWithin (PMap.singleSep true v _ .refl) (true, [])

def checkPartialFramedOk (v w : Nat) :
    Framed ((noFault tokSem.partialMachine).Post ((true, []), PMap.single (A := fun _ : Bool => Nat) true v)
        (fun e => by cases e))
      (PMap.single (A := fun _ : Bool => Nat) false w)
      (tokSem.partialMachine ((true, []), (PMap.single (A := fun _ : Bool => Nat) false w).set true v)) :=
  let part := PMap.single (A := fun _ : Bool => Nat) true v
  let frame := PMap.single (A := fun _ : Bool => Nat) false w
  let whole := frame.set true v
  let F : PState (fun _ : Bool => Nat) → Type := fun q => q false ≡ some w
  tokSem.partialFramed tokSem_writesWithin F ((true, []), whole)
    { left := part, right := frame, px := fun e => by cases e
      sep := PMap.singleSep true v frame .refl, qx := .refl }

def checkPartialFramedPreserves (v w : Nat) :
    ((checkPartialFramedOk v w).1 true, (checkPartialFramedOk v w).1 false) ≡
      (some (v + 1), none) :=
  .refl

def checkPartialFramedSepFalse (v w : Nat) :
    (checkPartialFramedOk v w).2.1 false ≡ .refl :=
  .refl

def checkPartialMissingFault (w : Nat) :
    tokSem.partialMachine ((true, []), PMap.single (A := fun _ : Bool => Nat) false w) ≡
      .inl .fault :=
  .refl

def checkPartialMissingSafeRefutes (w : Nat) :
    (noFault tokSem.partialMachine).Pre ((true, []), PMap.single (A := fun _ : Bool => Nat) false w) →
      Empty :=
  fun pre => pre .refl

def tokStep2Cont : List (Tagged (fun _ : Unit => Nat)) → Free (TokSig.container (fun _ => Nat)) Nat
  | [] => .pure 0
  | x :: _ => .pure x.2

def tokStep2 : Free (TokSig.container (fun _ => Nat)) Nat :=
  .request (true, []) tokStep2Cont

def tokTwoStep : Free (TokSig.container (fun _ => Nat)) Nat :=
  .request (true, []) fun _ => tokStep2

def tokTwoStepOk (v : Nat) : Halt ⊕ (Nat × PState (fun _ : Bool => Nat)) → Type
  | .inl _ => Empty
  | .inr y => (y.1 ≡ v + 2) × (y.2 true ≡ some (v + 2)) × (y.2 false ≡ none)

def tokStep2Dep (v : Nat) :
    FreeDep (noFault tokSem.partialMachine) (tokTwoStepOk v)
      (tokStep2.thread ((PMap.single (A := fun _ : Bool => Nat) true v).set true (v + 1))) :=
  let s1 := (PMap.single (A := fun _ : Bool => Nat) true v).set true (v + 1)
  FreeDep.request (r := noFault tokSem.partialMachine)
    (shape := ((true, []), s1))
    (fun bad => (Identity.inlNotInr bad.symm).elim)
    (fun b' =>
      Sum.casesOn
        (motive := fun b' =>
          (noFault tokSem.partialMachine).Post ((true, []), s1)
            (fun bad => (Identity.inlNotInr bad.symm).elim) b' →
          FreeDep (noFault tokSem.partialMachine) (tokTwoStepOk v)
            (Free.resume tokStep2Cont b'))
        b'
        (fun _ post' => (Identity.inlNotInr post'.symm).elim)
        (fun _ post' =>
          Identity.transport
            (fun y : List (Tagged (fun _ : Unit => Nat)) × PState (fun _ : Bool => Nat) =>
              FreeDep (noFault tokSem.partialMachine) (tokTwoStepOk v)
                (Free.resume tokStep2Cont (.inr y)))
            (Identity.inrInject post')
            (FreeDep.pure (r := noFault tokSem.partialMachine) (Q := tokTwoStepOk v)
              (.refl, .refl, .refl))))

def tokTwoStepDep (v : Nat) :
    FreeDep (noFault tokSem.partialMachine) (tokTwoStepOk v)
      (tokTwoStep.thread (PMap.single (A := fun _ : Bool => Nat) true v)) :=
  let s0 := PMap.single (A := fun _ : Bool => Nat) true v
  FreeDep.request (r := noFault tokSem.partialMachine)
    (shape := ((true, []), s0))
    (fun bad => (Identity.inlNotInr bad.symm).elim)
    (fun b =>
      Sum.casesOn
        (motive := fun b =>
          (noFault tokSem.partialMachine).Post ((true, []), s0)
            (fun bad => (Identity.inlNotInr bad.symm).elim) b →
          FreeDep (noFault tokSem.partialMachine) (tokTwoStepOk v)
            (Free.resume (fun _ => tokStep2) b))
        b
        (fun _ post => (Identity.inlNotInr post.symm).elim)
        (fun _ post =>
          Identity.transport
            (fun y : List (Tagged (fun _ : Unit => Nat)) × PState (fun _ : Bool => Nat) =>
              FreeDep (noFault tokSem.partialMachine) (tokTwoStepOk v)
                (Free.resume (fun _ => tokStep2) (.inr y)))
            (Identity.inrInject post)
            (tokStep2Dep v)))

def checkPartialMultiStepRefl (v w : Nat) :
    let frame := PMap.single (A := fun _ : Bool => Nat) false w
    let F : PState (fun _ : Bool => Nat) → Type := fun q => q false ≡ some w
    let res :=
      (FreeDep.frame tokTwoStep (PMap.singleSep true v frame .refl) (.refl : F frame)
        (tokTwoStepDep v)).run (tokSem.partialFramed tokSem_writesWithin F)
    (res.1 true, res.1 false, res.2.1 false, res.2.2) ≡ (some (v + 2), none, .refl, (.refl, .refl, .refl)) :=
  .refl

abbrev PureHighSig : Signature.{0, 0, 1} Unit Unit where
  Op := ULift.{1} Unit
  inVals _ := []
  outVals _ := [()]
  effects _ := []

def pureHighSem : OpSem PureHighSig (fun _ => ULift.{1} Nat) (fun _ => ULift.{1} Nat) where
  eval _ _ _ := some ([⟨(), .up 1⟩], [])
  stopsOn _ _ _ := false

theorem pureHighSem_progress : pureHighSem.Progress := by
  intro o args fp _ _ h
  cases h

def checkHighNoFaultTotal (n : Nat) :
    (noFault pureHighSem.partialMachine).Pre
      ((.up (), []), PMap.total (fun _ : Unit => ULift.up.{1} n)) :=
  OpSem.Progress.noFaultPre_total pureHighSem pureHighSem_progress (o := .up ()) (args := [])
    trivial (fun _ => ULift.up.{1} n)

def checkHighHeapSingle (k : ULift.{1} Nat) (v : ULift.{1} Nat) :
    Heap.PointsTo k v (PMap.single k v) :=
  Heap.PointsTo.single k v

def checkHighTotalStep (n : Nat) :
    pureHighSem.partialMachine ((.up (), []), PMap.total (fun _ : Unit => ULift.up.{1} n)) ≡
      .inr ([⟨(), .up 1⟩], PMap.total (fun _ : Unit => ULift.up.{1} n)) :=
  .refl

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

theorem checkReadListEqTotal {p : PState (fun _ : Bool => Nat)} {s : State (fun _ : Bool => Nat)}
    (h : ∀ e, p e = some (s e)) (es : List Bool) :
    p.readList es = some (readFootprint s es) :=
  PMap.readList_eq_total h es

theorem checkReadListEqSomeOfOwn {p : PState (fun _ : Bool => Nat)} (es : List Bool)
    (hown : ∀ e ∈ es, p e ≠ none) :
    ∃ fp, p.readList es = some fp ∧ fp.map Sigma.fst = es :=
  PMap.readList_eq_some_of_own es hown

def checkTokTwoStepTotal (v w : Nat) :
    (match tokSem.partialMachine.run tokTwoStep (PMap.total (fun b => if b then v else w)) with
     | .inr (res, st) => (res, st true, st false)
     | .inl _ => (0, none, none)) ≡
      (v + 2, some (v + 2), some w) :=
  .refl

theorem checkTokTwoStepRunEqTotal (p : PState (fun _ : Bool => Nat)) (v w : Nat)
    (hp : ∀ e, p e = some (if e then v else w)) :
    OpSem.RunEqTotal (tokSem.partialMachine.run tokTwoStep p)
      (tokSem.machine.run tokTwoStep (fun b => if b then v else w)) :=
  OpSem.partialMachine_run_eq_total tokSem tokTwoStep hp

theorem pureHighSem_lawful : pureHighSem.Lawful where
  out_typed o _ _ _ _ _ he := by cases he; exact ⟨rfl, trivial⟩
  footprint_sub o _ _ _ fp' he p hp := by cases he; cases hp
  footprint_nodup o _ _ _ fp' he := by cases he; exact List.nodup_nil
  footprint_complete o _ _ _ _ he e hem := by cases hem

theorem checkLawfulWritesWithin : pureHighSem.WritesWithin :=
  OpSem.Lawful.writesWithin pureHighSem_lawful

theorem checkHighStepPartialEqTotal (n : Nat) {p : PState (fun _ : Unit => ULift.{1} Nat)}
    (h : ∀ e, p e = some (ULift.up.{1} n)) :
    OutcomeEqTotal (pureHighSem.stepPartial (.up ()) [] p)
      (pureHighSem.stepOutcome (.up ()) [] (fun _ => ULift.up.{1} n)) :=
  pureHighSem.stepPartial_eq_total (.up ()) [] h

def checkNoFaultPreOpen (p : PState (fun _ : Unit => ULift.{1} Nat)) :
    (noFault pureHighSem.partialMachine).Pre ((.up (), []), p) :=
  OpSem.Progress.noFaultPre pureHighSem pureHighSem_progress (o := .up ()) (args := []) trivial
    (fun _ hm => nomatch hm)

theorem checkStepPartialNeFault (o : ULift.{1} Unit) (p : PState (fun _ : Unit => ULift.{1} Nat)) :
    pureHighSem.stepPartial o [] p ≠ .fault :=
  OpSem.Progress.stepPartial_ne_fault pureHighSem_progress (o := o) (args := []) trivial
    (fun _ hm => nomatch hm)

end OpSemChecks

/-! ### Framed heap load, store, separation refutation, and commutation -/

section HeapChecks

def checkLoadUnder {F : Heap Nat Nat → Type} (k w : Nat) {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.LoadOk w (PRSA.Star (Heap.PointsTo k w) F) (Heap.machine (.load k, p)) :=
  Heap.loadUnder h id

example (w : Nat) :
    (Heap.loadUnder (k := 5) (w := w) (F := PRSA.Emp)
      { px := fun _ => .refl
        sep := PRSA.idRight (PMap.single (A := fun _ : Nat => Nat) 5 w)
        qx := fun _ => .refl } id).1.down ≡ .refl :=
  .refl

def checkStoreUnder {F : Heap Nat Nat → Type} (k w v : Nat) {p : Heap Nat Nat}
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

def checkCommute {α : Type} {i j v₁ v₂ : Nat} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo i v₁) (Heap.PointsTo j v₂) p) (v : Nat) :
    (Heap.machine (K := Nat) (V := Nat)).congruence (α := α) |>.Commute (.store i v) (.load j) :=
  Heap.commuteOfStar h v

example : Heap.machine (.load 7, PMap.single (A := fun _ : Nat => Nat) 5 42) ≡ Sum.inl () :=
  .refl

def checkPointsToResp {k v : Nat} {a b : Heap Nat Nat}
    (e : PRSA.Eqv a b) (h : Heap.PointsTo k v a) : Heap.PointsTo k v b :=
  Heap.PointsTo.resp e h

def checkLoadOkElim {k w : Nat} {F : Heap Nat Nat → Type} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    (res : Nat × Heap Nat Nat) × (Heap.machine (.load k, p) ≡ .inr res) ×
      ULift.{0} (res.1 ≡ w) × ULift.{0} (PRSA.Star (Heap.PointsTo k w) F res.2) :=
  Heap.LoadOk.elim (Heap.loadUnder h id)

def checkStoreOkElim {k w v : Nat} {F : Heap Nat Nat → Type} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    (res : PUnit × Heap Nat Nat) × (Heap.machine (.store k v, p) ≡ .inr res) ×
      PRSA.Star (Heap.PointsTo k v) F res.2 :=
  Heap.StoreOk.elim (Heap.storeUnder v h id)

def checkMachineLoadStar {k w : Nat} {F : Heap Nat Nat → Type} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.machine (.load k, p) ≡ .inr (w, p) :=
  Heap.machine_load_of_star h

def checkMachineStoreStar {k w : Nat} (v : Nat) {F : Heap Nat Nat → Type} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    Heap.machine (.store k v, p) ≡ .inr (⟨⟩, PMap.set p k v) :=
  Heap.machine_store_of_star v h

def checkLoadUnderEq {k w : Nat} {F : Heap Nat Nat → Type} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    PRSA.Star (Heap.PointsTo k w) F p :=
  Heap.loadUnder_eq h id

def checkStoreUnderEq {k w : Nat} (v : Nat) {F : Heap Nat Nat → Type} {p : Heap Nat Nat}
    (h : PRSA.Star (Heap.PointsTo k w) F p) :
    PRSA.Star (Heap.PointsTo k v) F (PMap.set p k v) :=
  Heap.storeUnder_eq v h id

end HeapChecks

/-! ### Iterated separating conjunction (`Stars`) -/

section IteratedChecks

variable {R : Type} [PRSA R] {X : Type}

def checkFocusUnfocusHere (P : X → R → Type) (x : X) (xs : List X) {r : R}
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

/-! ### Zero-axiom guards across all six `Sonatina.Core` modules -/

/-- info: 'Sonatina.nth?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.nth?

/-- info: 'Sonatina.PMap.set' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.set

/-- info: 'Sonatina.Outcome.sumIso' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Outcome.sumIso

/-- info: 'Sonatina.OpSem.partialMachine' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.partialMachine

/-- info: 'Sonatina.PMap.readLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.readLocal

/-- info: 'Sonatina.OpSem.partialLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.partialLocal

/-- info: 'Sonatina.OpSem.partialFramed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.partialFramed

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

/-- info: 'Sonatina.noFault' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.noFault

/-- info: 'Sonatina.Others.mapWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Others.mapWith

/-- info: 'Sonatina.Checks.StateSeparation.checkPartialFramedPreserves' does not depend on any axioms -/
#guard_msgs in
#print axioms checkPartialFramedPreserves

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

/-- info: 'Sonatina.Checks.StateSeparation.checkPartialMultiStepRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms checkPartialMultiStepRefl

/-- info: 'Sonatina.Checks.StateSeparation.checkHighNoFaultTotal' does not depend on any axioms -/
#guard_msgs in
#print axioms checkHighNoFaultTotal

/-- info: 'Sonatina.Checks.StateSeparation.checkHighHeapSingle' does not depend on any axioms -/
#guard_msgs in
#print axioms checkHighHeapSingle

/-- info: 'Sonatina.PMap.readList_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.readList_total

/-- info: 'Sonatina.PMap.writeList_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.writeList_total

/-- info: 'Sonatina.OpSem.stepPartial_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepPartial_total

/-- info: 'Sonatina.OpSem.Progress.noFaultPre_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.Progress.noFaultPre_total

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

/-- info: 'Sonatina.PMap.readList_eq_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.readList_eq_total

/-- info: 'Sonatina.PMap.readList_eq_some_of_own' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.PMap.readList_eq_some_of_own

/-- info: 'Sonatina.OpSem.stepPartial_eq_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.stepPartial_eq_total

/-- info: 'Sonatina.OpSem.Progress.stepPartial_eq_total_ne_fault' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.Progress.stepPartial_eq_total_ne_fault

/-- info: 'Sonatina.OpSem.Progress.stepPartial_ne_fault' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.Progress.stepPartial_ne_fault

/-- info: 'Sonatina.OpSem.partialMachine_run_eq_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.partialMachine_run_eq_total

/-- info: 'Sonatina.OpSem.Lawful.writesWithin' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.Lawful.writesWithin

/-- info: 'Sonatina.OpSem.Progress.noFaultPre_eq_total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.Progress.noFaultPre_eq_total

/-- info: 'Sonatina.OpSem.Progress.noFaultPre' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.OpSem.Progress.noFaultPre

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

end Sonatina.Checks.StateSeparation
