import Sonatina.Resources.HeapMachine

/-!
# Lifting a comparison of runs to their verification evidence

A postcondition sees the actual run and the precondition witness. Run
agreement alone cannot transport an arbitrary dependent specification.
-/

set_option autoImplicit false
set_option genInjectivity false

universe x y f g p q p' q' r a b c u v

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
