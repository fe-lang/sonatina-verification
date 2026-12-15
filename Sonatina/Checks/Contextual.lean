import Sonatina.Checks.Store

/-!
# Closing experiments for the two-exit model

The same rewrite succeeds with two different internal continuations and fails
when their exit tags are public. The heap example exercises a nonempty frame.
-/

set_option autoImplicit false

namespace Sonatina.Checks.Contextual

open Prelude Prelude.Container Sonatina.Contextual Sonatina.Checks.Store
open scoped Prelude

def allStates (_ : Nat) := Unit

/-- Halting before the second write exposes the first write without reading it. -/
def haltDistinguishes :
    Refute (Equivalent (tests allStates Sum.inr (finish false)) (.write true) .skip) :=
  fun h => Bool.noConfusion (Identity.cong Prod.snd
    (Identity.inrInject (h ⟨(0, false), ()⟩))).toEq

/-- A true cell routes to an overwrite. A false cell goes straight to the other exit. -/
def route : Box Nat Bool
  | (r, true) => .inl (r, true)
  | (r, false) => .inr (r, false)

def publicExits := tests allStates route (finish false)

/-- At this input, the final states agree but the exit tags differ. -/
def tagDistinguishes : Refute (Equivalent publicExits (.write true) .skip) :=
  fun h => Identity.inlNotInr (h ⟨(0, false), ()⟩)

/-- The same public interface, with both internal exits routed to a normal return. -/
def join (out : Exit (Nat × Bool)) : Exit (Nat × Bool) :=
  .inl ((finish false out).elim id id)

def routeJoin : (s : Nat × Bool) → join (route s) ≡ .inl (s.1, false)
  | (_, false) => .refl
  | (_, true) => .refl

def joinEvidence : Evidence (contract allStates join) (pair route route) :=
  fun xy pre =>
    (routeJoin xy.1).trans
      ((Identity.cong (fun r => Sum.inl (r, false)) pre.1).trans (routeJoin xy.2).symm)

def internalExits := tests allStates route join

def eraseAcrossExits : Equivalent internalExits (.write true) .skip :=
  erase true (makeLift joinEvidence).evidence

example : (eraseAcrossExits ⟨(0, false), ()⟩) ≡ .refl := .refl

/-- A proof in the joined context cannot license the same replacement with public tags. -/
def cannotExpose : Refute (Admissible internalExits publicExits id) :=
  fun w => tagDistinguishes (eraseAcrossExits.restrictTests w)

def recoverContract : Evidence (contract allStates join) (pair route route) :=
  necessary eraseAcrossExits

/-- Use the same proof inside a larger program that supplies a specific input. -/
def atZero : Tests (Nat → Exit (Nat × Bool)) (Exit (Nat × Bool)) where
  Test := Unit
  observe _ f := f 0

def enclose (p : Plan Bool) (r : Nat) := join (route (enter p (r, false)))

def underContext : Equivalent atZero (enclose (.write true)) (enclose .skip) :=
  eraseAcrossExits.plug { inside := fun _ => ⟨(0, false), ()⟩, agrees := fun _ _ => .refl }

def evenInputs := tests (fun r : Nat => r ≡ 2 * (r / 2)) route join

def restrictToEven : Equivalent evenInputs (.write true) .skip :=
  eraseAcrossExits.restrictTests
    { inside := fun i => ⟨i.1, ()⟩, agrees := fun _ _ => .refl }

example : restrictToEven ⟨(2, false), .refl⟩ ≡ .refl := .refl

inductive Change : Plan Bool → Plan Bool → Type where
  | omitWrite : Change (.write true) .skip
  | insertWrite : Change .skip (.write true)

def soundChange : {p q : Plan Bool} → Change p q → Equivalent internalExits p q
  | _, _, .omitWrite => eraseAcrossExits
  | _, _, .insertWrite => eraseAcrossExits.symm

def roundTrip : Equivalent internalExits .skip .skip :=
  soundPath soundChange (.cons .insertWrite (.cons .omitWrite .refl))

section Heap

def ownsTwo := Own true (3 : Nat) (Heap.PointsTo false 7)

def heap : Heap Bool Nat := (PMap.single false 7).set true 3

def split : ownsTwo heap :=
  { px := Heap.PointsTo.single true 3
    sep := PMap.singleSep true 3 (PMap.single false 7) .refl
    qx := Heap.PointsTo.single false 7 }

def heapTests := tests ownsTwo (update true 9) (finish (2 : Nat))

def eraseWithFrame : Equivalent heapTests (.write 1) .skip :=
  erase 1 (framedContract 2 (updateEvidence 9))

example : eraseWithFrame ⟨(heap, 5), split⟩ ≡ .refl := .refl

example : heapTests.observe ⟨(heap, 5), split⟩ .skip ≡ .inl (heap.set true 9, 2) := .refl

example : (heap.set true 9) false ≡ some 7 := .refl

/-- Without ownership of the updated key the box can exit before the overwrite. -/
def missingKeyDistinguishes :
    Refute (Equivalent
      (tests (fun _ : Heap Bool Nat => Unit) (update true 9) (finish 2))
      (.write 1) .skip) :=
  fun h => Nat.noConfusion (Identity.cong Prod.snd
    (Identity.inrInject (h ⟨(PMap.single false 7, 0), ()⟩))).toEq

end Heap

end Sonatina.Checks.Contextual
