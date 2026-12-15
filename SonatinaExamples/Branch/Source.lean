import Sonatina.Sequent
import Sonatina.Core.Choice

/-! # Returning one of two literals

The open command passes a flag and two ordered words to a continuation.
The environment supplies the literals and interprets that continuation as
selection. The caller observes only the low byte of the returned word.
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

inductive SortCode where
  | flag
  | word

abbrev Value : SortCode → Type
  | .flag => Bool
  | .word => Nat

abbrev flag : Ty SortCode := .atom .flag
abbrev word : Ty SortCode := .atom .word

abbrev inputs : Ctx SortCode :=
  [.prd flag, .prd word, .prd word, .cns (.tensor flag (.tensor word word))]

/-- A leading flag comes from calldata. The remaining inputs are static. -/
def staticInputs : Ctx SortCode → Ctx SortCode
  | [] => []
  | .prd (.atom .flag) :: Γ => Γ
  | .prd (.atom .word) :: Γ => .prd word :: Γ
  | .prd (.tensor a b) :: Γ => .prd (.tensor a b) :: Γ
  | .cns a :: Γ => .cns a :: Γ

def bindInputs : (Γ : Ctx SortCode) → Env Value Nat (staticInputs Γ) → Bool → Env Value Nat Γ
  | .prd (.atom .flag) :: _, ρ, b => ⟨⟨b⟩, ρ⟩
  | [], ρ, _ => ρ
  | .cns _ :: _, ρ, _ => ρ
  | .prd (.atom .word) :: _, ρ, _ => ρ
  | .prd (.tensor _ _) :: _, ρ, _ => ρ

/-- The caller supplies the literals and selects a field of the ordered pair. -/
def bindings (s : Source) : Env Value Nat (staticInputs inputs) :=
  ⟨⟨s.onZero⟩, ⟨s.onNonzero⟩, (fun x => if (show Bool from x.1) then x.2.2 else x.2.1), ⟨⟩⟩

/-- Only the inner split distinguishes the two occurrences of word. -/
def send (order : Binding.Split [Port.prd word] [.prd word] [.prd word, .prd word]) :
    Command inputs :=
  .cut (.pair .var (.left (.right (.right .nil))) (.pair .var order .var))
    (.left (.left (.left (.right .nil)))) .covar

def direct : Command [.prd word, .cns word] :=
  .cut .var (.left (.right .nil)) .covar

/-- One open command with evidence for the two possible closing environments. -/
structure Program (s : Source) where
  ctx : Ctx SortCode
  term : Command ctx
  ρ : Env Value Nat (staticInputs ctx)
  verified : (b : Bool) → s.eval b ≡ (term.run Value Nat (bindInputs ctx ρ b)) % 256

def initial (s : Source) : Program s :=
  ⟨inputs, send (.left (.right .nil)), bindings s, fun _ => .refl⟩

variable {s : Source}

def value (p : Program s) (b : Bool) : Nat :=
  p.term.run Value Nat (bindInputs p.ctx p.ρ b)

def result (p : Program s) (b : Bool) := value p b % 256

def implements (p : Program s) (b : Bool) : s.eval b ≡ result p b :=
  p.verified b

def tests (s : Source) : Contextual.Tests (Program s) Nat := ⟨Bool, fun b p => result p b⟩

/-- Replacing the whole command by a direct cut removes the flag and the
second word from its context. Agreement is required on the observable byte. -/
def fold (p : Program s) (same : result p false ≡ result p true) : Candidate (tests s) p :=
  let agree : (b : Bool) → result p b ≡ result p false
    | false => .refl
    | true => same.symm
  let d : Program s :=
    ⟨[.prd word, .cns word], direct, ⟨⟨value p false⟩, id, ⟨⟩⟩,
      fun b => (implements p b).trans (agree b)⟩
  ⟨d, fun b => agree b⟩

def alternatives (p : Program s) : List (Candidate (tests s) p) :=
  if h : result p false = result p true then [fold p (h ▸ .refl)] else []

def select (s : Source) (cost : Program s → Nat) :=
  Candidate.choose cost (alternatives (initial s))

end Sonatina.Examples.Branch
