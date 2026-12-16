import Sonatina.Analysis.Consumer
import Sonatina.Core.Choice

/-! # Returning one of two literals

The command branches on a flag and returns a reference. The caller
looks up the referenced source literal and observes its low byte.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Branch

open Prelude Sonatina.Sequent
open Structural (valBase pureOp noEff)

structure Source where
  onZero : Nat
  onNonzero : Nat

def Source.eval (s : Source) (nonzero : Bool) : Nat :=
  (if nonzero then s.onNonzero else s.onZero) % 256

abbrev bit : Ty Structural.Base := .sum .one .one

/-- Calldata supplies the sole input of a conditional. -/
def inputs (usesFlag : Bool) : Ctx Structural.Base := if usesFlag then [bit] else []

def bindInputs (b : Bool) : (usesFlag : Bool) → Env valBase (inputs usesFlag)
  | true => ⟨if b then Sum.inr () else Sum.inl (), ⟨⟩⟩
  | false => ⟨⟩

/-- The source is the static table. Left and right name its two entries. -/
def lookup (s : Source) : Val valBase bit → Nat
  | Sum.inl _ => s.onZero
  | Sum.inr _ => s.onNonzero

/-- Each arm consumes the unit payload and returns its own reference. -/
def arms (onZero onNonzero : Producer Structural bit []) : Consumer Structural bit [bit] [] :=
  .caseSum
    (.drop (.cut onZero .nil (.covar .here)))
    .nil
    (.drop (.cut onNonzero .nil (.covar .here)))

def branch (lo hi : Producer Structural bit []) : Command Structural [bit] [bit] :=
  .cut .var (.left .nil) (arms lo hi)

def zeroRef : Producer Structural bit [] := .inl .unit
def nonzeroRef : Producer Structural bit [] := .inr .unit

def direct : Command Structural [.one] [] := .cut .unit .nil (.covar .here)

/-- An open command with its input convention and caller. -/
structure Program where
  usesFlag : Bool
  output : Ty Structural.Base
  term : Command Structural [output] (inputs usesFlag)
  caller : Val valBase output → Nat

def initial (s : Source) : Program :=
  ⟨true, bit, branch zeroRef nonzeroRef, lookup s⟩

def returnLiteral (n : Nat) : Program := ⟨false, .one, direct, fun _ => n⟩

def value (p : Program) (b : Bool) : Nat :=
  p.caller (Structural.run p.term (bindInputs b p.usesFlag))

def result (p : Program) (b : Bool) := value p b % 256

theorem initialCorrect (s : Source) (b : Bool) : s.eval b = result (initial s) b := by
  cases b <;> rfl

def tests : Contextual.Tests Program Nat := ⟨Bool, fun b p => result p b⟩

/-- A single entry needs only a unit reference. Folding requires agreement
on the observable byte for both flag values. -/
def fold (p : Program) (same : result p false = result p true) : Candidate tests p :=
  let agree : ∀ b : Bool, result p b = result p false
    | false => rfl
    | true => same.symm
  ⟨returnLiteral (value p false), agree⟩

/-- Decide whether the zero arm can replace every arm under this observation. -/
def decideFold (lo hi : Producer Structural bit []) (obs : Val valBase bit → Nat) :
    Dec (PLift (∀ x : Val valBase bit,
      obs (lo.eval Structural.model.toModel ⟨⟩) = obs (Structural.run (branch lo hi) ⟨x, ⟨⟩⟩))) :=
  let k := arms lo hi
  let baseline := obs (lo.eval Structural.model.toModel ⟨⟩)
  let hk := k.pureOf noEff
  let Q := fun (_ : Val valBase bit) (r : ExitVal valBase [bit]) =>
    PLift (baseline = obs (ExitVal.get r))
  let check := k.decideFinite ⟨⟩ Q fun _ r => Dec.ofDecidable (baseline = obs (ExitVal.get r))
  check.map
    (fun h => ⟨fun x => (k.atInput (L := Structural) valBase pureOp hk ⟨⟩ Q h x).down⟩)
    (fun h => k.ofInputs (L := Structural) valBase pureOp hk ⟨⟩ Q fun x => ⟨h.down x⟩)

def alternatives (s : Source) : List (Candidate tests (initial s)) :=
  match decideFold zeroRef nonzeroRef (fun r => lookup s r % 256) with
  | .yes agree => [fold (initial s) (agree.down (.inr ()))]
  | .no _ => []

def select (s : Source) (cost : Program → Nat) :=
  Candidate.choose cost (alternatives s)

end Sonatina.Examples.Branch
