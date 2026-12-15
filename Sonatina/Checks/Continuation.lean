import Sonatina.Checks.Substitution
import Sonatina.Core.Choice

/-!
# When may a context accept exchanged exports?

The continuation consumes the returned word plus the retained seven.
The provider reads the binder from the tree being tested. A single equation
on the continuation characterizes acceptance at the selected hole.
-/

set_option autoImplicit false
set_option genInjectivity false

universe y

namespace Sonatina.Checks.Continuation

open Prelude PRSA PRSA.Poly Sonatina.Binding Sonatina.Checks.Enclosing
open Sonatina.Checks.Substitution (selection)
open scoped Prelude

abbrev Program := Tree Body total closed

variable {Y : Type y} (k : Nat → Y)

def resume (i : Input) := src.mapStep (fun _ => k) (caller i)

def tests : Contextual.Tests Program Y where
  Test := Input
  observe i d := (run ((request.wire d.route).apply (resume k i)) (serve d)).2

/-- The sibling alone forces the condition. -/
def necessary (h : Contextual.Equivalent (tests k) whole swappedWhole) : k 8 ≡ k 9 :=
  h siblingJump

/-- All callers retain their identity and their frame. Only the value
required on return depends on what the continuation consumes. -/
abbrev required : src.Spec := fun t =>
  { Pre := fun s => Receipt s.cmd.2
    Post := fun _ h d =>
      (d.1 ≡ t) × (k (d.2.value.1 + 7) ≡ k (word (f () h.1) + 7)) × Receipt h.1 }

abbrev supplied (d : Program) : dst.Spec := fun t =>
  { Pre := fun _ => Unit
    Post := fun s _ r => (r.1 ≡ t) × (r.2.value.1 ≡ wordAt d s.cmd.2) }

def serves (d : Program) : Container.Evidence (supplied d frame) (serve d) :=
  fun _ _ => ⟨.refl, .refl⟩

def resultAt (i : Input) (u : Option Nat) (v : Y) :=
  (u ≡ frame) × (v ≡ k (word (f () i) + 7)) × Receipt i

def ready (i : Input) : Verify (required k) (resultAt k i) (resume k i) :=
  ⟨⟨i, .refl⟩, fun _ _ post => post⟩

/-- Three external calls exchange 8 and 9. Every jump in the filler
still selects the same binder, including the escaping jumps. -/
def compareCalls (e : k 8 ≡ k 9) :
    (i : Input) → k (wordAt swappedWhole (swappedRoute () i) + 7) ≡ k (word (f () i) + 7)
  | .inl (.inl .here) => e.symm
  | .inl (.inl (.there .here)) => e
  | .inl (.inl (.there (.there i))) => i.ofNil
  | .inl (.inr (.inl _)) => .refl
  | .inl (.inr (.inr .here)) => e.symm
  | .inl (.inr (.inr (.there i))) => i.ofNil
  | .inr i => i.ofNil

/-- Construct a new lift at the continuation's contract. There is no
identity-sided square comparing the two dispatches. -/
def certify (e : k 8 ≡ k 9) : (request.wire swappedRoute).Lift (required k) (supplied swappedWhole) where
  pre _ _ := ()
  post s h _ post :=
    ⟨post.1, (Identity.cong (fun n => k (n + 7)) post.2).trans
      ((compareCalls k e s.cmd.2).trans
        (Identity.cong (fun i => k (word (f () i) + 7)) h.2.symm)), h.1, .refl⟩

def verified (e : k 8 ≡ k 9) (i : Input) :
    resultAt k i frame ((tests k).observe i swappedWhole) :=
  let c := (verifyIso (required k) (resultAt k i) _).to (ready k i)
  ((certify k e).check c).run (serves swappedWhole)

def sufficient (e : k 8 ≡ k 9) :
    Contextual.Equivalent ((tests k).pull selection.focus.1.plug) localTree swappedLocal :=
  fun i => (verified k e i).2.1.symm

def alternative (e : k 8 ≡ k 9) : Candidate (tests k) whole :=
  Candidate.refill selection.focus.2 swappedLocal (sufficient k e)

/-- The continuation still distinguishes the escapes from calls to B and C. -/
def escaped (n : Nat) := Nat.beq n 10

def swap := alternative escaped .refl
def reentered : (tests escaped).observe siblingJump swap.term ≡ false := .refl
def leftFragment : (tests escaped).observe escapeA swap.term ≡ true := .refl

end Sonatina.Checks.Continuation
