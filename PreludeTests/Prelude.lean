import Prelude

set_option autoImplicit false
set_option genInjectivity false

open Prelude

namespace PreludeTests

universe u v

-- Dependent transport along Lean's native `Eq` changes the index of ordinary Lean datatypes.
def resize {n m : Nat} (p : n = m) (i : Fin n) : Fin m :=
  p ▸ i

#guard (resize rfl (⟨2, by decide⟩ : Fin 3)).val == 2

/-- error: Unknown identifier `Prelude.Axiom.funext` -/
#guard_msgs in
#check Prelude.Axiom.funext

-- Standard Lean equality, identity monad, and decision instances remain available.
theorem arithmeticReduction : 2 + 3 = 5 := rfl
def identityMonad : Id Nat := do pure 7
def listFiniteDecision : DecidableEq (List (Fin 4)) := inferInstance

#guard (Dec.ofDecidable (3 = 3)).isYes
#guard !(Dec.ofDecidable (3 = 4)).isYes
#guard (Dec.ofDecidable ([some true, none] = [some true, none])).isYes
#guard !(Dec.ofDecidable ([some true, none] = [none, some true])).isYes
#guard (Dec.ofDecidable (2 < 3)).isYes
#guard !(Dec.ofDecidable (3 < 2)).isYes
#guard (Dec.product (Dec.ofDecidable (true = true)) (Dec.ofDecidable (false = false))).isYes
#guard !(Dec.product (Dec.ofDecidable (true = false)) (Dec.ofDecidable (false = false))).isYes

-- Equality decisions reduce in the kernel.
theorem decideNat : (Dec.ofDecidable (3 = 3)).isYes = true := rfl
theorem refuteNat : (Dec.ofDecidable (3 = 4)).isYes = false := rfl
theorem decideList :
    (Dec.ofDecidable ([some (1 : Nat), none] = [some 1, none])).isYes = true := rfl
theorem decideFin :
    (Dec.ofDecidable ((⟨2, by decide⟩ : Fin 5) = ⟨2, by decide⟩)).isYes = true := rfl
theorem decideSum :
    (Dec.ofDecidable ((Sum.inl 1 : Sum Nat Bool) = .inr true)).isYes = false := rfl

-- Repeated types in a context retain distinct positions and values.
inductive Ty where | nat | bool

abbrev Ty.denote : Ty → Type
  | .nat => Nat
  | .bool => Bool

def env : All Ty.denote [.nat, .bool, .nat] :=
  .cons 7 (.cons true (.cons 11 .nil))

def first : Elem Ty.nat [.nat, .bool, .nat] := .here
def third : Elem Ty.nat [.nat, .bool, .nat] := .there (.there .here)

#guard env.lookup first == 7
#guard env.lookup third == 11

theorem distinctPositions : first ≠ third := fun p => by
  have h := congrArg (fun i => match i.uncons with | .inl _ => true | .inr _ => false) p
  cases h

def arbitrary (n m : Nat) (b : Bool) : All Ty.denote [Ty.nat, Ty.bool, Ty.nat] :=
  .cons n (.cons b (.cons m .nil))

theorem headValue (n m : Nat) (b : Bool) : (arbitrary n m b).head = n := rfl

theorem tailValue (n m : Nat) (b : Bool) :
    (arbitrary n m b).tail = (.cons b (.cons m .nil) : All Ty.denote [Ty.bool, Ty.nat]) := rfl

theorem mappedLookup (n m : Nat) (b : Bool) :
    ((arbitrary n m b).map (Q := fun _ => Nat) (fun _ _ => n + m)).lookup third = n + m := rfl

/-- info: 'PreludeTests.resize' does not depend on any axioms -/
#guard_msgs in
#print axioms resize

/-- info: 'PreludeTests.distinctPositions' does not depend on any axioms -/
#guard_msgs in
#print axioms distinctPositions

end PreludeTests

namespace PreludeTests.IsoChecks

inductive Stamp : Nat → Type where
  | mark (n : Nat) (payload : Nat) : Stamp n

def read {n : Nat} : Stamp n → Nat
  | .mark _ payload => payload

/-- The payload is recovered after eliminating both a transport and its inverse. -/
theorem roundTrip (n payload : Nat) :
    read (Eq.rec (motive := fun k _ => Stamp k)
      (Eq.rec (motive := fun k _ => Stamp k) (.mark n payload) (rfl : n = n))
      (Eq.symm (rfl : n = n))) = payload := rfl

theorem consumeRoundTrip {n m : Nat} (h : n = m) (payload : Nat) :
    read (Eq.rec (motive := fun k _ => Stamp k)
      (Eq.rec (motive := fun k _ => Stamp k) (.mark n payload) h) h.symm) = payload := by
  cases h
  rfl

theorem branch (b : Bool) (n : Nat) : n = n :=
  match b with
  | false => rfl
  | true => Eq.trans rfl rfl

theorem consumeFalse (n payload : Nat) :
    read (Eq.rec (motive := fun k _ => Stamp k) (.mark n payload) (branch false n)) = payload := rfl

theorem consumeTrue (n payload : Nat) :
    read (Eq.rec (motive := fun k _ => Stamp k) (.mark n payload) (branch true n)) = payload := rfl

/-- A homotopy between two functions that are not syntactically equal. -/
theorem addZero (f : Nat → Nat) : Homotopy f (fun n => f n + 0) := fun _ => rfl

-- A composed homotopy and its inverse are consumed at an arbitrary point.
theorem consumeHomotopy (f : Nat → Nat) (n payload : Nat) :
    read (Eq.rec (motive := fun k _ => Stamp k) (.mark (f n) payload)
      (((addZero f).trans (addZero _)).trans ((addZero f).trans (addZero _)).symm n)) =
      payload := rfl

/-- The exchange of the two parts of a pair. Its round trips hold by computation at an
arbitrary pair. -/
def exchange : Iso (Nat × Bool) (Bool × Nat) :=
  ⟨fun x => (x.2, x.1), fun y => (y.2, y.1), fun _ => rfl, fun _ => rfl⟩

theorem exchangeRound (x : Nat × Bool) : (exchange.trans exchange.symm).to x = x := rfl

def unitContr : IsContr Unit := ⟨(), fun () => rfl⟩
theorem unitIsProp : IsProp Unit := fun () () => rfl

/-- info: 'PreludeTests.IsoChecks.consumeHomotopy' does not depend on any axioms -/
#guard_msgs in
#print axioms consumeHomotopy

/-- info: 'PreludeTests.IsoChecks.unitContr' does not depend on any axioms -/
#guard_msgs in
#print axioms unitContr

end PreludeTests.IsoChecks
