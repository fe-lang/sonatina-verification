import Sonatina.Core.Choice
import Sonatina.Checks.Sequent

/-!
# When may a tensor consumer exchange the two bound fields?

The hole is the body of split. A caller observes the resulting pair.
-/

set_option autoImplicit false
set_option genInjectivity false

universe o a b

namespace Sonatina.Checks.Hole

open Prelude Sonatina.Contextual Sonatina.Hole Sonatina.Sequent Exchange
open scoped Prelude

variable {A : Ty} {O : Type o}

/-- Fill the body of a tensor elimination at the existing cut. -/
def plug (body : Command (.tensor A A) [A, A]) : Command (.tensor A A) [A, A] :=
  .cut (.pair .var (first A) .var) (connect A) (.split body)

def factor (A : Ty) : Factor plug (program (first A) (first A)) :=
  ⟨send (first A), .refl⟩

variable (k : Val A × Val A → O)

def tests : Tests (Command (.tensor A A) [A, A]) O where
  Test := Env [A, A]
  observe ρ c := k (c.run ρ)

def exchange (h : (x y : Val A) → k (x, y) ≡ k (y, x)) :
    Candidate (tests k) (program (first A) (first A)) :=
  .refill (factor A) (send (second A)) (fun ρ => h ρ.1 ρ.2.1)

def necessary (h : Equivalent (tests k)
    (program (first A) (first A)) (plug (send (second A)))) (x y : Val A) :
    k (x, y) ≡ k (y, x) :=
  (factor A).necessary (Δ := tests k) (x := send (second A)) h ⟨x, y, ⟨⟩⟩

def firstDistinguishes (h : Equivalent (tests (A := Tag) Prod.fst)
    (program (first Tag) (first Tag)) (plug (send (second Tag)))) : Empty :=
  nomatch (necessary (A := Tag) Prod.fst h (Sum.inl ()) (Sum.inr ())).toEq

-- The observer assigns a number to each tag before adding.
private def label : Val Tag → Nat
  | .inl () => 0
  | .inr () => 7

def sum (xy : Val Tag × Val Tag) := label xy.1 + label xy.2

def swapped := exchange (A := Tag) sum fun x y =>
  show label x + label y ≡ label y + label x from Nat.add_comm (label x) (label y) ▸ .refl

def tie : (Candidate.choose (fun _ => 0) [swapped]).winner.term ≡
    program (first Tag) (first Tag) := .refl

def empty : (Candidate.choose (Δ := tests (A := Tag) sum)
    (source := program (first Tag) (first Tag)) (fun _ => 0) []).winner.term ≡
    program (first Tag) (first Tag) := .refl

/-- If the admission guarantees that the two fields agree, the entire
result pair is preserved, so every observer accepts the exchange. -/
def equalInputs (S : Container.DepPoly.{_, _, a, b} (interaction (.tensor A A) [A, A]))
    (equal : (ρ : Env [A, A]) → S.Pre ρ → ρ.1 ≡ ρ.2.1)
    (good : Container.Evidence S (program (first A) (first A)).run) :
    Container.Evidence S (plug (send (second A))).run :=
  Command.refill S (factor A) (send (second A))
    (fun ρ h => let e := equal ρ h; Identity.pair e e.symm) good

end Sonatina.Checks.Hole
