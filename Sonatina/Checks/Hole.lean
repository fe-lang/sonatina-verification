import Sonatina.Core.Choice
import Sonatina.Checks.Sequent

/-!
# When may a tensor consumer exchange the two bound fields?

The hole is the body of split. The continuation is fixed by the observer.
Every pair of field values is admissible.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v o a b

namespace Sonatina.Checks.Hole

open Prelude Sonatina.Contextual Sonatina.Hole Sonatina.Sequent Exchange
open scoped Prelude

variable {Atom : Type u} {A : Ty Atom} (V : Atom → Type v) {O : Type o}

/-- Fill the body of a tensor elimination at the existing cut. -/
def plug (body : Command (Inputs A)) : Command (Inputs A) :=
  .cut (.pair .var (first A) .var) (connect A) (.split body)

def factor (A : Ty Atom) : Factor plug (program (first A) (first A)) :=
  ⟨send (first A), .refl⟩

variable (k : Val V A × Val V A → O)

def tests : Tests (Command (Inputs A)) O where
  Test := Val V A × Val V A
  observe xy c := c.run V O ⟨⟨xy.1⟩, ⟨xy.2⟩, k, ⟨⟩⟩

def exchange (h : (x y : Val V A) → k (x, y) ≡ k (y, x)) :
    Candidate (tests V k) (program (first A) (first A)) :=
  .refill (factor A) (send (second A)) (fun xy => h xy.1 xy.2)

def necessary (h : Equivalent (tests V k)
    (program (first A) (first A)) (plug (send (second A)))) (x y : Val V A) :
    k (x, y) ≡ k (y, x) :=
  (factor A).necessary (Δ := tests V k) (x := send (second A)) h (x, y)

def firstDistinguishes (h : Equivalent (tests (A := word) values Prod.fst)
    (program (first word) (first word)) (plug (send (second word)))) : Empty :=
  Nat.noConfusion (necessary (A := word) values Prod.fst h (0 : Nat) (7 : Nat)).toEq

def sum (xy : Nat × Nat) := xy.1 + xy.2

def swapped := exchange (A := word) values sum fun (x y : Nat) =>
  show x + y ≡ y + x from Nat.add_comm x y ▸ .refl

def tie : (Candidate.choose (fun _ => 0) [swapped]).winner.term ≡
    program (first word) (first word) := .refl

def empty : (Candidate.choose (Δ := tests (A := word) values sum)
    (source := program (first word) (first word)) (fun _ => 0) []).winner.term ≡
    program (first word) (first word) := .refl

private def swapEqual {X : Type v} {x y : X} (e : x ≡ y) : (x, y) ≡ (y, x) := by
  cases e
  exact .refl

/-- Even a continuation that projects the first field permits the swap
if the admission guarantees that both fields agree. -/
def equalInputs (S : Container.DepPoly.{max v o, o, a, b} (interaction V O (Inputs A)))
    (equal : (ρ : Env V O (Inputs A)) → S.Pre ρ → ρ.1.down ≡ ρ.2.1.down)
    (good : Container.Evidence S ((program (first A) (first A)).run V O)) :
    Container.Evidence S ((plug (send (second A))).run V O) :=
  Command.refill V O S (factor A) (send (second A))
    (fun ρ h => Identity.cong ρ.2.2.1 (swapEqual (equal ρ h))) good

end Sonatina.Checks.Hole
