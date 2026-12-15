import Sonatina.Sequent
import Sonatina.Core.Choice

/-! # Returning one of two literals

The command routes a flag and two references into a pair. The caller
selects a reference, looks up the source literal and observes its low byte.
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

/-- Calldata supplies only the optional leading bit. -/
def inputs (usesFlag : Bool) (Γ : Ctx) : Ctx :=
  if usesFlag then bit :: Γ else Γ

def bindInputs {Γ : Ctx} (ρ : Env Γ) (b : Bool) :
    (usesFlag : Bool) → Env (inputs usesFlag Γ)
  | true => ⟨if b then Sum.inr () else Sum.inl (), ρ⟩
  | false => ρ

/-- The source is the static table. Left and right name its two entries. -/
def refs : Env [bit, bit] := ⟨Sum.inl (), Sum.inr (), ⟨⟩⟩

def selectField (s : Source) (x : Val bit × Val bit × Val bit) : Nat :=
  let ref := match x.1 with
    | Sum.inl _ => x.2.1
    | Sum.inr _ => x.2.2
  match ref with
  | Sum.inl _ => s.onZero
  | Sum.inr _ => s.onNonzero

/-- Only the inner split distinguishes the two references. -/
def send (order : Binding.Split [bit] [bit] [bit, bit]) :
    Command (.tensor bit (.tensor bit bit)) [bit, bit, bit] :=
  .cut (.pair .var (.left (.right (.right .nil))) (.pair .var order .var))
    (.left (.left (.left .nil))) .covar

def direct : Command .one [.one] :=
  .cut .var (.left .nil) .covar

/-- The caller and the static inputs are fixed for both flag values. -/
structure Program (s : Source) where
  usesFlag : Bool
  staticInputs : Ctx
  output : Ty
  term : Command output (inputs usesFlag staticInputs)
  ρ : Env staticInputs
  caller : Val output → Nat
  verified : (b : Bool) → s.eval b ≡ caller (term.run (bindInputs ρ b usesFlag)) % 256

def initial (s : Source) : Program s :=
  ⟨true, [bit, bit], _, send (.left (.right .nil)), refs, selectField s,
    fun b => by cases b <;> exact .refl⟩

variable {s : Source}

def value (p : Program s) (b : Bool) : Nat :=
  p.caller (p.term.run (bindInputs p.ρ b p.usesFlag))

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
    ⟨false, [.one], .one, direct, ⟨(), ⟨⟩⟩, fun _ => literal,
      fun b => (implements p b).trans (agree b)⟩
  ⟨d, fun b => agree b⟩

def alternatives (p : Program s) : List (Candidate (tests s) p) :=
  if h : result p false = result p true then [fold p (h ▸ .refl)] else []

def select (s : Source) (cost : Program s → Nat) :=
  Candidate.choose cost (alternatives (initial s))

end Sonatina.Examples.Branch
