import Sonatina.Core.Route
import Sonatina.Resources.HeapMachine

/-!
# Lifting a comparison of runs to their verification evidence

A postcondition sees the actual run and the precondition witness. Run
agreement alone cannot transport an arbitrary dependent specification.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s d x y f g p q p' q' r a b c u v

namespace Sonatina.Checks.Verification

open Prelude
open scoped Prelude

variable {X : Type x} {Y : Type y} {F : Rel.{x, y, f} X Y} {G : Rel.{x, y, g} X Y}

structure Spec (F : Rel.{x, y, f} X Y) where
  Pre : X → Type p
  Post : (x : X) → Pre x → (y : Y) → F x y → Type q

/-- Partial correctness. Existence of a run is a separate obligation. -/
def Valid (P : Spec.{x, y, f, p, q} F) :=
  (x : X) → (a : P.Pre x) → (y : Y) → (u : F x y) → P.Post x a y u

/-- An old admission is needed for each new one. An old postcondition
then gives the new one on the particular corresponding execution. -/
structure Lift (e : Rel.Agreement F G)
    (P : Spec.{x, y, f, p, q} F) (Q : Spec.{x, y, g, p', q'} G) where
  pre : (x : X) → Q.Pre x → P.Pre x
  post : (x : X) → (a : Q.Pre x) → (y : Y) → (u : F x y) →
    P.Post x (pre x a) y u → Q.Post x a y ((e x y).to u)

def Lift.verify {e : Rel.Agreement F G}
    {P : Spec.{x, y, f, p, q} F} {Q : Spec.{x, y, g, p', q'} G}
    (l : Lift e P Q) (v : Valid P) : Valid Q :=
  fun x a y w =>
    let u := (e x y).inv w
    Identity.transport (Q.Post x a y) ((e x y).toInv w)
      (l.post x a y u (v x (l.pre x a) y u))

section Separation

variable {R : Type r} [PRSA R]
    (A : R → Type a) (B : {i : R} → A i → R → Type b)
    (C : {i j : R} → (a : A i) → B a j → R → Type c)

/-- The third fragment may depend on both preceding fragments. -/
abbrev Left := PRSA.Conj (PRSA.Conj A B) (fun ab => C ab.px ab.qx)
abbrev Right := PRSA.Conj A (fun a => PRSA.Conj (B a) (C a))

def assoc {t : R} (z : Left A B C t) : Right A B C t :=
  let s := PRSA.assoc z.px.sep z.sep
  ⟨z.px.px, s.2.1, ⟨z.px.qx, s.2.2, z.qx⟩⟩

/-- Given the first two pieces, accept any compatible third piece and
transport its verification to the actual reassociated decomposition. -/
def Rule (before : {t : R} → Left A B C t → Type u)
    (after : {t : R} → Right A B C t → Type v) {r : R} (ab : PRSA.Conj A B r) :=
  PRSA.DWand (Q := fun z => C z.px z.qx)
    (fun _ z => before z → after (assoc A B C z)) ab

end Separation

end Sonatina.Checks.Verification

namespace Sonatina.Checks.Reassociation

open Prelude
open scoped Prelude

/-! ### Two callers A and B, each carrying a word to entry C -/

abbrev Caller := Nat ⊕ Nat
abbrev Entry := Bool × Nat

def toC (x : Nat) : Entry := (false, x)

/-- Both imports reach the shared requirement of AB, then C. -/
def contracted : Route Entry Caller :=
  .via (Sum.elim id id) (.enter toC)

/-- A reaches the re-export of C through BC. B reaches C within BC. -/
def exposed : Route Entry Caller :=
  .casesOf (.via id (.enter toC)) (.enter toC)

def sameEntry : (s : Caller) → contracted.resolve s ≡ exposed.resolve s
  | .inl _ | .inr _ => .refl

def reassociate {Y : Type u} (body : Rel Entry Y) :
    Rel.Agreement (contracted.run body) (exposed.run body) :=
  Route.lift body sameEntry

/-- These runs can have distinct evidence even at the same output. -/
def report : Rel Entry Bool := fun entry y => (entry.1 ≡ y) × Nat

def sample (tag : Nat) : contracted.run report (.inr 7) false :=
  ⟨7, ⟨.refl⟩, toC 7, ⟨.refl⟩, .refl, tag⟩

example (tag : Nat) : (reassociate report (.inr 7) false).to (sample tag) ≡
    ⟨toC 7, ⟨.refl⟩, .refl, tag⟩ := .refl

/-- Changing the route twice recovers the entire run, including its tag. -/
def roundTrip (x : Caller) (y : Bool) (w : contracted.run report x y) :
    (Route.lift report (p := exposed) (q := contracted) (fun i => (sameEntry i).symm) x y).to
      ((reassociate report x y).to w) ≡ w := by
  cases x <;> exact
    (Route.compose report (p := contracted) (q := exposed) (r := contracted) sameEntry
      (fun i => (sameEntry i).symm) _ y w).symm.trans (Route.self report contracted _ y w)

/-- First visit re-enters through the other caller. The second exits with the payload. -/
def visit : Rel Entry (Nat ⊕ Caller) := fun d out =>
  match out with
  | .inl n => d.2 ≡ n
  | .inr next => next ≡ .inl d.2

def twice (p : Route Entry Caller) (n : Nat) (h : (x : Caller) → p.resolve x ≡ contracted.resolve x) :
    Loop (p.run visit) (.inr n) n :=
  .next (a' := .inl n)
    ((p.normal visit (.inr n) (.inr (.inl n))).inv
      (Identity.cong (fun d : Entry => (Sum.inl d.2 : Caller)) (h (.inr n))).symm)
    (.exit ((p.normal visit (.inl n) (.inl n)).inv (Identity.cong Prod.snd (h (.inl n)))))

def twoVisits (n : Nat) :
    (Loop.agreement (reassociate visit) (.inr n) n).to (twice contracted n (fun _ => .refl)) ≡
      twice exposed n (fun x => (sameEntry x).symm) := .refl

/-- Number of transfers followed before reaching the implementation. -/
def hops {D : Type d} : {X : Type s} → Route D X → X → Nat
  | _, .enter _ => fun _ => 1
  | _, .via step rest => fun x => (hops rest (step x)) + 1
  | _, .casesOf l r => Sum.elim (hops l) (hops r)

def countDistinguishes : Refute (hops contracted (.inr 7) ≡ hops exposed (.inr 7)) :=
  fun e => Nat.noConfusion (Nat.succ.inj e.toEq)

/-- Even an isomorphism of body runs does not imply a lift for a
specification that counts administrative transfers. -/
def twoSteps (p : Route Entry Caller) : Verification.Spec (p.run report) where
  Pre _ := Unit
  Post x _ _ _ := hops p x ≡ 2

def noLift : Refute (Verification.Lift (reassociate report) (twoSteps contracted) (twoSteps exposed)) :=
  fun l => countDistinguishes (l.post (.inr 7) () false (sample 0) .refl).symm

/-- A redirect of B to a different entry has the same type. -/
def wrong : Route Entry Caller :=
  .casesOf (.via id (.enter toC)) (.enter fun x => (true, x))

def redirectFails : Refute (Rel.Agreement (contracted.run report) (wrong.run report)) :=
  fun h =>
    let run := (h (.inr 7) false).to (sample 0)
    let bad := (Route.normal report wrong (.inr 7) false).to run
    Bool.noConfusion bad.1.toEq

/-- Reporting only the entry tag masks a change to the payload. -/
def zeroed : Route Entry Caller := .enter fun _ => toC 0

def sameReport : Rel.Agreement (contracted.run report) (zeroed.run report) :=
  fun x y => (Route.normal report contracted x y).trans (Route.normal report zeroed x y).symm

def payloadMatters : Refute (Rel.Agreement (contracted.run Rel.id) (zeroed.run Rel.id)) :=
  fun h => Nat.noConfusion (Identity.cong Prod.snd
    (Route.recover (p := contracted) (q := zeroed) h (.inr 7))).toEq

namespace Frame

open Verification

abbrev Mem := Heap Nat Nat

def First (p : Mem) := (n : Nat) × Heap.PointsTo 0 n p
def Second {p : Mem} (_ : First p) (q : Mem) := (n : Nat) × Heap.PointsTo 1 n q
def Third {p q : Mem} (a : First p) (b : Second a q) (r : Mem) :=
  Heap.PointsTo 2 (a.1 + b.1) r

abbrev L := Left First Second Third
abbrev R := Right First Second Third

/-- The evidence names the original third resource as well as its value. -/
def leftPost (frame : Mem) {t : Mem} (z : L t) :=
  (frame ≡ z.right) × (frame 2 ≡ some (z.px.px.1 + z.px.qx.1))

def rightPost (frame : Mem) {t : Mem} (z : R t) :=
  (frame ≡ z.qx.right) × (frame 2 ≡ some (z.px.1 + z.qx.px.1))

def preserve (frame : Mem) {t : Mem} (ab : PRSA.Conj First Second t) :
    Rule First Second Third (leftPost frame) (rightPost frame) ab :=
  fun _ _ evidence => evidence

def pair : Mem := (PMap.single 1 42).set 0 7

def parts : PRSA.Conj First Second pair :=
  ⟨⟨7, Heap.PointsTo.single 0 7⟩, PMap.singleSep 0 7 (PMap.single 1 42) .refl,
    ⟨42, Heap.PointsTo.single 1 42⟩⟩

def joined : L (pair.set 2 49) :=
  ⟨parts, PRSA.comm (PMap.singleSep 2 49 pair .refl), Heap.PointsTo.single 2 49⟩

def checked : rightPost (PMap.single 2 49) (assoc First Second Third joined) :=
  preserve (PMap.single 2 49) parts joined.sep joined.qx ⟨.refl, .refl⟩

end Frame

end Sonatina.Checks.Reassociation
