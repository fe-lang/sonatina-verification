import Sonatina.Core.Hole
import Sonatina.Core.Choice
import Sonatina.Checks.Contextual
import Sonatina.Checks.Sharing

/-!
# Refilling a hole and changing an internal interface

The branch and transfer examples use the unit resource algebra. The heap
example assembles a context owning one cell with a plan supplying a frame.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Hole

open Prelude Prelude.Container Sonatina.Contextual Sonatina.Hole
open scoped Prelude

/-! ### Computation laws at arbitrary boundaries -/

section Laws

universe p q o x r

variable {P : Type p} {Q : Type q} {O : Type o}

def pullId (Γ : Tests P O) : Γ.pull id ≡ Γ := .refl

def pullComp {X : Type x} (Δ : Tests Q O) (B : P → Q) (K : X → P) :
    Δ.pull (B ∘ K) ≡ (Δ.pull B).pull K := .refl

def pullEquivalent (Δ : Tests Q O) (K : P → Q) (x y : P) :
    Equivalent (Δ.pull K) x y ≡ Equivalent Δ (K x) (K y) := .refl

variable {R : Type r} [PRSA R] (A : Assembly R) {i j t : R}

/-- Extraction at the join recovers the supplied filler and its admission. -/
def focusInsert (k : A.Context i) (w : PRSA.Sep i j t) (x : A.Choices k w) :
    (A.focus (A.insert k w x)).original ≡ x := .refl

end Laws

namespace Write

open Sonatina.Checks.Store Sonatina.Checks.Contextual

abbrev State := Nat × Bool
abbrev Program := State → Exit State

inductive Report where
  | joined
  | publicTags

def report : Report → Exit State → Exit State
  | .joined => join
  | .publicTags => finish false

def plans : Assembly Unit where
  Context _ := Report
  Filler _ _ := Plan Bool
  Fits _ _ := Unit

def run (d : plans.Term ()) (v : State) : Exit State :=
  report d.parts.px (route (enter d.parts.qx v))

def observations : Tests Program (Exit State) :=
  ⟨State, fun v f => f v⟩

def outer := observations.pull run

def fill (k : Report) := plans.insert (r := ()) k (PRSA.idLeft ())

def filledPlan (k : Report) (p : Plan Bool) : (fill k ⟨p, ()⟩).parts.qx ≡ p := .refl

def evaluate (k : Report) (f : State → State) (v : State) := report k (route (f v))

def interpret (k : Report) (x : plans.Choices (r := ()) k (PRSA.idLeft ())) : State → State :=
  enter x.1

def square (k : Report) (x : plans.Choices (r := ()) k (PRSA.idLeft ())) :
    run (fill k x) ≡ evaluate k (interpret k x) := .refl

def liftTests (k : Report) :
    Admissible ((observations.pull (evaluate k)).pull (interpret k)) outer (fill k) :=
  observations.pullSquare (fill k) (interpret k) run (evaluate k) (square k)

def written (k : Report) := fill k ⟨.write true, ()⟩

def preserves (k : Report) {u : Unit} (d : plans.Term u) :=
  Equivalent outer (written k) d

def rest (p : Plan Bool) (v : State) : v.1 ≡ (enter p v).1 :=
  match p with
  | .skip | .write _ => .refl

/-- The joined continuation discards every difference between the available plans. -/
def planAgreement (p : Plan Bool) :
    Equivalent ((observations.pull (evaluate .joined)).pull (interpret .joined))
      ⟨.write true, ()⟩ ⟨p, ()⟩ :=
  fun v =>
    (routeJoin (enter (.write true) v)).trans
      ((Identity.cong (fun r => Sum.inl (r, false)) (rest p v)).trans (routeJoin (enter p v)).symm)

def anyPlan : plans.Certifies (r := ()) Report.joined (preserves .joined) :=
  fun _ p _ => (planAgreement p).plug (liftTests .joined)

def omitWrite : Exact (fill .joined) outer (written .joined) ⟨.skip, ()⟩ :=
  plans.certify anyPlan (PRSA.idLeft ()) ⟨.skip, ()⟩

def localProof :
    Equivalent (outer.pull (fill .joined)) (plans.focus (written .joined)).original ⟨.skip, ()⟩ :=
  (plans.focus (written .joined)).necessary omitWrite

def refilled : Exact (fill .joined) outer (written .joined) ⟨.skip, ()⟩ :=
  (plans.focus (written .joined)).refill localProof

def skipped : Candidate outer (written .joined) :=
  Candidate.refill (plans.focus (written .joined)) ⟨.skip, ()⟩ localProof

def keepOnTie :
    (Candidate.choose (fun _ => 0) [skipped]).winner.term ≡ written .joined := .refl

def emptyPool :
    (Candidate.choose (Δ := outer) (source := written .joined) (fun _ => 0) []).winner.term ≡
      written .joined := .refl

/-- The same syntactic replacement fails when the context exposes the exit tag. -/
def exposed : Refute (Exact (fill .publicTags) outer (written .publicTags) ⟨.skip, ()⟩) :=
  fun h => tagDistinguishes (fun t => h t.1)

def noUniformProof :
    Refute (plans.Certifies (r := ()) Report.publicTags (preserves .publicTags)) :=
  fun h => exposed (plans.certify h (PRSA.idLeft ()) ⟨.skip, ()⟩)

end Write

namespace Framed

open Sonatina.Checks.Store Sonatina.Checks.Contextual

abbrev Memory := Heap Bool Nat

/-- The context updates its cell. The private value is separate from the heap.
The filler supplies the plan and must preserve the cell at false. -/
def plans : Assembly Memory where
  Context := Heap.PointsTo true 3
  Filler _ _ := Plan Nat
  Fits _ z := Heap.PointsTo false 7 z.right

def run (t : Memory) (p : Plan Nat) (x : Nat) :=
  update true 9 (enter p (t, x))

def keepsFrame {t : Memory} (d : plans.Term t) :=
  (x : Nat) → FramedResult d.parts.right 1 (enter d.parts.qx (t, x)).2
    (run t (.write 1) x, run t d.parts.qx x)

/-- The split recovered from the term determines the frame in the conclusion. -/
def uniform {r : Memory} (k : plans.Context r) : plans.Certifies k keepsFrame :=
  fun {_ t} w p frame x =>
    let h : ownsTwo t := ⟨k, w, frame⟩
    match p with
    | .skip => updateEvidence 9 ((t, 1), (t, x)) ⟨.refl, h⟩
    | .write v => updateEvidence 9 ((t, 1), (t, v)) ⟨.refl, h⟩

def outer (t : Memory) : Tests (plans.Term t) (Exit (Memory × Nat)) :=
  ⟨Nat, fun x d => finish 2 (run t d.parts.qx x)⟩

def fill := plans.insert split.px split.sep

def source := fill ⟨.write 1, split.qx⟩

def skipped : Candidate (outer heap) source :=
  Candidate.refill (plans.focus source) ⟨.skip, split.qx⟩ fun x =>
    let post := plans.certify (uniform split.px) split.sep ⟨.skip, split.qx⟩ x
    (Identity.cong (finish 2) post.left).trans (Identity.cong (finish 2) post.right).symm

example : skipped.term.parts.right ≡ split.right := .refl
example : skipped.term.fits ≡ split.qx := .refl
example : (outer heap).observe (5 : Nat) skipped.term ≡ .inl (heap.set true 9, 2) := .refl

/-- The unit split is a valid separation, but it cannot supply the required cell. -/
def missingFrame : Refute (plans.Choices split.px (PRSA.idRight split.left)) :=
  fun x => Identity.noneNotSome (Heap.PointsTo.cell (k := false) (v := 7)
    (r := PRSA.unit (A := Memory)) x.2)

end Framed

namespace Transfer

open Sonatina.Checks.Sharing

abbrev Program := Tag → Section call

def sites : Tests Program Bool :=
  Sonatina.Sharing.tests (C := call) (fun _ _ => Unit) (observer id)

inductive Boundary where
  | separate
  | unitInput
  | bitInput

/-- A family of bodies, one common body, or one body taking an explicit bit. -/
def Body : Boundary → Type
  | .separate => Program
  | .unitInput => Section call
  | .bitInput => Bool → Tag

def connect : (k : Boundary) → Body k → Program
  | .separate => fun f => f
  | .unitInput => fun h _ => h
  | .bitInput => fun h i => emit (h (group i))

def transfer : Assembly Unit where
  Context _ := Boundary
  Filler k _ := Body k
  Fits _ _ := Unit

def run (d : transfer.Term ()) := connect d.parts.px d.parts.qx

def outer := sites.pull run

def fill (k : Boundary) := transfer.insert (r := ()) k (PRSA.idLeft ())

def distinct := fill .separate ⟨source.run, ()⟩

/-- No value in the entire unit-input filler type suffices. -/
def noUnit (x : transfer.Choices (r := ()) Boundary.unitInput (PRSA.idLeft ())) :
    Refute (Exact (fill .unitInput) outer distinct x) :=
  fun h => impossible x.1 (Sonatina.Sharing.complete (C := call)
    (fun _ _ => Unit) (observer id) source.run x.1 h)

/-- Give A and B the false bit, and C the true bit. -/
def withBit (b : Bool) : Tag := bodies b ()

def oneBit : Exact (fill .bitInput) outer distinct ⟨withBit, ()⟩ :=
  (transfer.focus distinct).refactor firstStep.correct

def changedResult : run (fill .bitInput ⟨withBit, ()⟩) .a () ≡ Tag.c := .refl

def originalResult : run distinct .a () ≡ Tag.b := .refl

end Transfer

end Sonatina.Checks.Hole
