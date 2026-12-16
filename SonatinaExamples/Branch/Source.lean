import Sonatina.Sequent
import Sonatina.Core.Choice

/-! # Returning one of two literals

The command branches on a flag and returns a reference. The caller
looks up the referenced source literal and observes its low byte.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Branch

open Prelude Sonatina.Sequent
open scoped Prelude

structure Source where
  onZero : Nat
  onNonzero : Nat

def Source.eval (s : Source) (nonzero : Bool) : Nat :=
  (if nonzero then s.onNonzero else s.onZero) % 256

abbrev bit : Ty := .sum .one .one

/-- Calldata supplies the sole input of a conditional. -/
def inputs (usesFlag : Bool) : Ctx := if usesFlag then [bit] else []

def bindInputs (b : Bool) : (usesFlag : Bool) → Env (inputs usesFlag)
  | true => ⟨if b then Sum.inr () else Sum.inl (), ⟨⟩⟩
  | false => ⟨⟩

/-- The source is the static table. Left and right name its two entries. -/
def lookup (s : Source) : Val bit → Nat
  | Sum.inl _ => s.onZero
  | Sum.inr _ => s.onNonzero

/-- Each arm consumes the unit payload and returns its own reference. -/
def branch (onZero onNonzero : Producer bit []) : Command bit [bit] :=
  .cut .var (.left .nil) (.caseSum
    (.dropUnit (.cut onZero .nil .covar))
    (.dropUnit (.cut onNonzero .nil .covar)))

def direct : Command .one [] := .cut .unit .nil .covar

/-- Both flag values use the same literal table. -/
structure Program (s : Source) where
  usesFlag : Bool
  output : Ty
  term : Command output (inputs usesFlag)
  caller : Val output → Nat
  verified : (b : Bool) → s.eval b ≡ caller (term.run (bindInputs b usesFlag)) % 256

def initial (s : Source) : Program s :=
  ⟨true, bit, branch (.inl .unit) (.inr .unit), lookup s,
    fun b => by cases b <;> exact .refl⟩

variable {s : Source}

def value (p : Program s) (b : Bool) : Nat :=
  p.caller (p.term.run (bindInputs b p.usesFlag))

def result (p : Program s) (b : Bool) := value p b % 256

def implements (p : Program s) (b : Bool) : s.eval b ≡ result p b :=
  p.verified b

def tests (s : Source) : Contextual.Tests (Program s) Nat := ⟨Bool, fun b p => result p b⟩

/-- A single entry needs only a unit reference. Folding requires agreement
on the observable byte for both flag values. -/
def fold (p : Program s) (same : result p false ≡ result p true) : Candidate (tests s) p :=
  let agree : (b : Bool) → result p b ≡ result p false
    | false => .refl
    | true => same.symm
  let literal := value p false
  let d : Program s :=
    ⟨false, .one, direct, fun _ => literal,
      fun b => (implements p b).trans (agree b)⟩
  ⟨d, fun b => agree b⟩

def alternatives (p : Program s) : List (Candidate (tests s) p) :=
  if h : result p false = result p true then [fold p (h ▸ .refl)] else []

def select (s : Source) (cost : Program s → Nat) :=
  Candidate.choose cost (alternatives (initial s))

end Sonatina.Examples.Branch
