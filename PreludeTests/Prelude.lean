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
#guard (Dec.sum (Dec.ofDecidable (true = false)) (Dec.ofDecidable (false = false))).isYes
#guard !(Dec.sum (Dec.ofDecidable (true = false)) (Dec.ofDecidable (false = true))).isYes
#guard (Dec.negate (Dec.ofDecidable (true = false))).isYes

-- Equality decisions reduce in the kernel, and their witnesses are consumed.
theorem decideNat : (Dec.ofDecidable (3 = 3)).isYes = true := rfl
theorem refuteNat : (Dec.ofDecidable (3 = 4)).isYes = false := rfl
theorem decideList :
    (Dec.ofDecidable ([some (1 : Nat), none] = [some 1, none])).isYes = true := rfl
theorem decideFin :
    (Dec.ofDecidable ((⟨2, by decide⟩ : Fin 5) = ⟨2, by decide⟩)).isYes = true := rfl
theorem decideSum :
    (Dec.ofDecidable ((Sum.inl 1 : Sum Nat Bool) = .inr true)).isYes = false := rfl

def decidedIndex (n m : Nat) (i : Fin (n + 1)) : Option (Fin (m + 1)) :=
  Dec.transport? (fun k => Fin (k + 1)) i (inferInstance : Decidable (n = m))

theorem consumeDecision :
    ((decidedIndex 4 4 ⟨3, by decide⟩).map Fin.val) = some 3 := rfl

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
#guard first.toFin.val == 0
#guard third.toFin.val == 2

theorem distinctPositions : first ≠ third := fun p => by
  have h := congrArg (fun i => i.toFin.val) p
  cases h

theorem tabulatedLookup : (All.tabulate _ (fun _ i => env.lookup i)).lookup third = 11 :=
  All.lookupTabulate (fun _ i => env.lookup i) third

/-- The positions of the two parts of a concatenation, with an arbitrary second part. -/
theorem leftLookup (extra : All Ty.denote [Ty.bool]) :
    (env.append extra).lookup first.left = 7 := rfl

theorem rightLookup (b : Bool) :
    (env.append (.cons b .nil : All Ty.denote [Ty.bool])).lookup
        (Elem.right [Ty.nat, Ty.bool, Ty.nat] (.here : Elem Ty.bool [Ty.bool])) = b := rfl

def arbitrary (n m : Nat) (b : Bool) : All Ty.denote [Ty.nat, Ty.bool, Ty.nat] :=
  .cons n (.cons b (.cons m .nil))

/-- A selection repeats one position and omits one. -/
theorem selected (n m : Nat) (b : Bool) :
    (arbitrary n m b).select (.cons third (.cons third (.cons first .nil))) =
      (.cons m (.cons m (.cons n .nil)) : All Ty.denote [Ty.nat, Ty.nat, Ty.nat]) := rfl

/-- The selection at a concatenation of two lists of positions. -/
theorem selectedAppend (n m : Nat) (b : Bool) :
    let p₁ : All (fun a => Elem a [Ty.nat, Ty.bool, Ty.nat]) [.nat] := .cons third .nil
    let p₂ : All (fun a => Elem a [Ty.nat, Ty.bool, Ty.nat]) [.nat, .nat] :=
      .cons first (.cons third .nil)
    (arbitrary n m b).select (p₁.append p₂) =
      ((arbitrary n m b).select p₁).append ((arbitrary n m b).select p₂) :=
  All.selectAppend (arbitrary n m b) (.cons third .nil) (.cons first (.cons third .nil))

/-- The two laws of `map`, with arbitrary values. -/
theorem mappedTwice (n m : Nat) (b : Bool) :
    ((arbitrary n m b).map (Q := fun _ => Nat) (fun _ _ => n)).map (Q := fun _ => Nat) (fun _ k => k + m) =
      (arbitrary n m b).map (Q := fun _ => Nat) (fun _ _ => n + m) :=
  All.mapMap (Q := fun _ => Nat) (R := fun _ => Nat) (fun _ _ => n) (fun _ k => k + m)
    (arbitrary n m b)

theorem mappedSame (n m : Nat) (b : Bool) :
    (arbitrary n m b).map (Q := fun _ => Nat) (fun _ _ => n + 0) =
      (arbitrary n m b).map (Q := fun _ => Nat) (fun _ _ => n) :=
  All.mapCongr (Q := fun _ => Nat) (f := fun _ _ => n + 0) (g := fun _ _ => n)
    (fun _ _ => rfl) (arbitrary n m b)

/-- A table of the positions of the second part of a concatenation selects that part. The
equality is consumed through a dependent payload. -/
theorem selectedTable (n m : Nat) (b c : Bool) :
    (Eq.rec (motive := fun k _ => Fin (k + 1))
      ⟨m, Nat.lt_succ_self _⟩
      (congrArg (fun (out : All Ty.denote [Ty.nat, Ty.bool, Ty.nat]) => out.lookup third)
        (All.selectTabulate ((.cons c .nil : All Ty.denote [Ty.bool]).append (arbitrary n m b))
          (arbitrary n m b) (fun _ i => i.right [Ty.bool])
          (fun _ i => All.lookupRight (.cons c .nil : All Ty.denote [Ty.bool])
            (arbitrary n m b) i)))).val = m := rfl

/-- The first value and the other values of an environment, with arbitrary values. -/
theorem headValue (n m : Nat) (b : Bool) : (arbitrary n m b).head = n := rfl

theorem tailValue (n m : Nat) (b : Bool) :
    (arbitrary n m b).tail = (.cons b (.cons m .nil) : All Ty.denote [Ty.bool, Ty.nat]) := rfl

/-- The value of a map at a position, and the selection at selected positions. -/
theorem mappedLookup (n m : Nat) (b : Bool) :
    ((arbitrary n m b).map (Q := fun _ => Nat) (fun _ _ => n + m)).lookup third = n + m :=
  All.lookupMap (Q := fun _ => Nat) (fun _ _ => n + m) (arbitrary n m b) third

theorem selectedTwice (n m : Nat) (b : Bool) :
    let outer : All (fun a => Elem a [Ty.nat, Ty.bool, Ty.nat]) [.nat, .nat] :=
      .cons third (.cons first .nil)
    let inner : All (fun a => Elem a [Ty.nat, Ty.nat]) [.nat, .nat] :=
      .cons (.there .here) (.cons .here .nil)
    ((arbitrary n m b).select outer).select inner =
      (arbitrary n m b).select (outer.select inner) :=
  All.selectSelect (arbitrary n m b) (.cons third (.cons first .nil))
    (.cons (.there .here) (.cons .here .nil) : All (fun a => Elem a [Ty.nat, Ty.nat]) _)

/-- The decision of the equality of two positions of one element, and of two lists of
positions. -/
theorem samePosition :
    ((Dec.ofDecidable (third = third)).isYes, (Dec.ofDecidable (first = third)).isYes) =
      (true, false) := rfl

def positions : All (fun a => Elem a [Ty.nat, Ty.bool, Ty.nat]) [.nat, .nat] :=
  .cons third (.cons first .nil)

theorem samePositions :
    let d₁ := All.decide (fun _ => Elem.decide) positions positions
    let d₂ := All.decide (fun _ => Elem.decide) positions (.cons first (.cons first .nil))
    ((@Dec.ofDecidable _ d₁).isYes, (@Dec.ofDecidable _ d₂).isYes) =
      (true, false) := rfl

/-- The equality of a decision is consumed through a dependent payload. -/
def decidedPayload : Decidable (positions = positions) → Nat
  | .isTrue p =>
      (Eq.rec
        (motive := fun (q : All (fun a => Elem a [Ty.nat, Ty.bool, Ty.nat]) [.nat, .nat]) _ =>
          Fin (q.head.toFin.val + 1))
        ⟨2, Nat.lt_succ_self _⟩ p).val
  | .isFalse _ => 0

theorem decidedSelection :
    decidedPayload (All.decide (fun _ => Elem.decide) positions positions) = 2 := rfl

/-- The part of a position of the second part of a concatenation is that position. -/
theorem splitOfRight : (third.right [Ty.bool, Ty.bool]).split [Ty.bool, Ty.bool] = .inr ⟨third, rfl⟩ :=
  Elem.splitRight [Ty.bool, Ty.bool] third

/-- The number of each pair with a true flag. -/
def flagged (x : Bool × Nat) : Option Nat :=
  match x.1 with
  | true => some x.2
  | false => none

/-- A position of the list of the values of a partial function, with arbitrary values. -/
theorem filteredPosition (n m k : Nat) :
    (Elem.ofFilterMap (f := flagged) (y := k) (xs := [(false, n), (true, m), (true, k)])
      (.there (.there .here)) rfl).toFin.val = 1 := rfl

/-- A position of the concatenation of the lists of values, with arbitrary values. -/
theorem flatPosition (n m : Nat) :
    (Elem.ofFlatMap (f := fun (x : Nat) => [x, x]) (xs := [n, m]) (.there .here)
      (.there .here)).toFin.val = 3 := rfl

/-- The first two elements in the other order, under one more element: the position of the
third element of the list is the second position, with arbitrary elements. -/
theorem swappedPosition (n m k : Nat) :
    (((Elem.Same.cons n (Elem.Same.swap m k [])) k).to (.there (.there .here))).toFin.val = 1 :=
  rfl

/-- The round trip of that correspondence holds definitionally. -/
theorem swappedRound (n m k : Nat) :
    ((Elem.Same.cons n (Elem.Same.swap m k [])) k).inv
      (((Elem.Same.cons n (Elem.Same.swap m k [])) k).to (.there (.there .here))) =
      .there (.there .here) := rfl

/-- A selection is a table of its values, with arbitrary values. -/
theorem selectionIsTable (n m : Nat) (b : Bool) :
    (arbitrary n m b).select positions =
      All.tabulate _ (fun (_ : Ty) (i : Elem _ [Ty.nat, Ty.nat]) =>
        (arbitrary n m b).lookup (positions.lookup i)) :=
  All.selectValues (arbitrary n m b) positions
    (fun (_ : Ty) (i : Elem _ [Ty.nat, Ty.nat]) => (arbitrary n m b).lookup (positions.lookup i))
    (fun _ _ => rfl)

/-- The values at the image of a list, with arbitrary values. -/
theorem imageValues (n m : Nat) (b : Bool) :
    All.image (T := fun (_ : Unit) => Nat) (fun _ => ()) (fun _ _ => n + m) (arbitrary n m b) =
      .cons (n + m) (.cons (n + m) (.cons (n + m) .nil)) := rfl

/-- A list with no element at two positions, from its tail and the evidence that its first
element has no position in the tail. -/
theorem distinctTypes : Elem.Distinct [Ty.nat, Ty.bool] :=
  Elem.Distinct.cons (Elem.Distinct.cons (fun _ i _ => i.ofNil) (fun i => i.ofNil)) fun i =>
    match Elem.uncons i with
    | .inl p => by cases p.down
    | .inr j => j.ofNil

theorem distinctHere : distinctTypes Ty.nat .here .here = rfl := rfl

theorem distinctTail : distinctTypes.tail Ty.bool .here .here = rfl := rfl

/-- Two positions with one number are one position. -/
theorem sameThird : Elem.sameNumber third third rfl = rfl := rfl

theorem mappedThird : (third.map (fun t => match t with | .nat => true | .bool => false)).toFin.val = 2 :=
  rfl

theorem mappedStep (f : Ty → Bool) (j : Elem .nat [Ty.nat, Ty.bool, Ty.nat]) :
    Elem.map f (.there (b := .bool) j) = .there (Elem.map f j) :=
  Elem.mapThere f j

theorem distinctEmpty : Elem.Distinct ([] : List Ty) := Elem.Distinct.nil

theorem splitEnv (n m : Nat) (b : Bool) :
    ((arbitrary n m b).append (.cons true .nil : All Ty.denote [Ty.bool])).split
      [Ty.nat, Ty.bool, Ty.nat] = (arbitrary n m b, .cons true .nil) :=
  All.splitAppend (arbitrary n m b) (.cons true .nil : All Ty.denote [Ty.bool])

theorem appendSplitEnv (z : All Ty.denote ([Ty.nat, Ty.bool] ++ [Ty.nat])) :
    (z.split [Ty.nat, Ty.bool]).1.append (z.split [Ty.nat, Ty.bool]).2 = z :=
  All.appendSplit z

theorem updatedThird (n m k : Nat) (b : Bool) :
    ((arbitrary n m b).set third k).lookup third = k :=
  rfl

theorem updatedSame {a : Ty} {xs : List Ty} (x : All Ty.denote xs) (i : Elem a xs) (v : Ty.denote a) :
    (x.set i v).lookup i = v :=
  All.lookupSetSame x i v

theorem updatedFirstKept (n m k : Nat) (b : Bool) :
    ((arbitrary n m b).set third k).lookup first = n :=
  rfl

/-- info: 'PreludeTests.splitOfRight' does not depend on any axioms -/
#guard_msgs in
#print axioms splitOfRight

/-- info: 'PreludeTests.filteredPosition' does not depend on any axioms -/
#guard_msgs in
#print axioms filteredPosition

/-- info: 'PreludeTests.flatPosition' does not depend on any axioms -/
#guard_msgs in
#print axioms flatPosition

/-- info: 'PreludeTests.swappedPosition' does not depend on any axioms -/
#guard_msgs in
#print axioms swappedPosition

/-- info: 'PreludeTests.swappedRound' does not depend on any axioms -/
#guard_msgs in
#print axioms swappedRound

/-- info: 'PreludeTests.sameThird' does not depend on any axioms -/
#guard_msgs in
#print axioms sameThird

/-- info: 'PreludeTests.distinctTail' does not depend on any axioms -/
#guard_msgs in
#print axioms distinctTail

/-- info: 'PreludeTests.decidedSelection' does not depend on any axioms -/
#guard_msgs in
#print axioms decidedSelection

/-- info: 'PreludeTests.imageValues' does not depend on any axioms -/
#guard_msgs in
#print axioms imageValues

/-- info: 'PreludeTests.resize' does not depend on any axioms -/
#guard_msgs in
#print axioms resize

/-- info: 'Prelude.All.lookupTabulate' does not depend on any axioms -/
#guard_msgs in
#print axioms All.lookupTabulate

/-- info: 'PreludeTests.mappedStep' does not depend on any axioms -/
#guard_msgs in
#print axioms mappedStep

/-- info: 'PreludeTests.splitEnv' does not depend on any axioms -/
#guard_msgs in
#print axioms splitEnv

/-- info: 'PreludeTests.appendSplitEnv' does not depend on any axioms -/
#guard_msgs in
#print axioms appendSplitEnv

/-- info: 'PreludeTests.updatedSame' does not depend on any axioms -/
#guard_msgs in
#print axioms updatedSame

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

/-- The stamps at the number of a pair, as a family on the second base. -/
abbrev Marked (y : Bool × Nat) : Type := Stamp y.2

/-- The sum of the stamps over the pairs in the two orders. -/
def stamps : Iso ((x : Nat × Bool) × Stamp x.1) ((y : Bool × Nat) × Stamp y.2) :=
  Iso.sigmaBase exchange Marked

-- The inverse map moves the stamp along the round trip of the bases, and the payload stays.
theorem stampsBack (n payload : Nat) (b : Bool) :
    read (stamps.inv ⟨(b, n), .mark n payload⟩).2 = payload := rfl

-- The two round trips of the sum hold definitionally at an arbitrary pair and payload.
theorem stampsRound (n payload : Nat) (b : Bool) :
    stamps.inv (stamps.to ⟨(n, b), .mark n payload⟩) = ⟨(n, b), .mark n payload⟩ := rfl
theorem stampsRoundBack (n payload : Nat) (b : Bool) :
    stamps.to (stamps.inv ⟨(b, n), .mark n payload⟩) = ⟨(b, n), .mark n payload⟩ := rfl

/-- The same sum with an isomorphism of the fibres over the exchange. -/
def stampsFiber : Iso ((x : Nat × Bool) × Stamp x.1) ((y : Bool × Nat) × Stamp y.2) :=
  Iso.sigma (C := Marked) exchange fun _ => Iso.refl _

theorem stampsFiberRound (n payload : Nat) (b : Bool) :
    stampsFiber.inv (stampsFiber.to ⟨(n, b), .mark n payload⟩) = ⟨(n, b), .mark n payload⟩ := rfl

/-- info: 'Prelude.Iso.sigma' does not depend on any axioms -/
#guard_msgs in
#print axioms Iso.sigma

/-- info: 'PreludeTests.IsoChecks.stampsBack' does not depend on any axioms -/
#guard_msgs in
#print axioms stampsBack

/-- info: 'PreludeTests.IsoChecks.stampsRound' does not depend on any axioms -/
#guard_msgs in
#print axioms stampsRound

/-- info: 'PreludeTests.IsoChecks.stampsFiberRound' does not depend on any axioms -/
#guard_msgs in
#print axioms stampsFiberRound

end PreludeTests.IsoChecks
