import Sonatina.Core.Choice
import Sonatina.Checks.Sequent

/-!
# When may a command exchange two fields?

A caller observes the pair returned by a tensor elimination or a case.
-/

set_option autoImplicit false
set_option genInjectivity false

universe o a b i j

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

def tests {Γ : Ctx} : Tests (Command (.tensor A A) Γ) O where
  Test := Env Γ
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

/-- Both arms receive the same two inputs. Filling the right arm with
`first A` makes the arms identical while still consuming the tag. -/
private def selectOrder (right : Order A) : Consumer Tag (.tensor A A) [A, A] :=
  .caseSum (.dropUnit (send (first A))) (.dropUnit (send right))

def branch (right : Order A) : Command (.tensor A A) [Tag, A, A] :=
  .cut .var (.left (.right (.right .nil))) (selectOrder right)

def bothArms (x y : Val A) :
    let c := branch (second A)
    (c.run ⟨Sum.inl (), x, y, ⟨⟩⟩ ≡ (x, y)) × (c.run ⟨Sum.inr (), x, y, ⟨⟩⟩ ≡ (y, x)) :=
  ⟨.refl, .refl⟩

def sameSum : Candidate (tests (A := Tag) sum) (branch (second Tag)) :=
  .refill (K := branch) ⟨second Tag, .refl⟩ (first Tag) fun ⟨flag, ρ⟩ =>
    match flag with
    | .inl _ => .refl
    | .inr _ => (swapped.correct ρ).symm

def differentFirst (h : Equivalent (tests (A := Tag) Prod.fst)
    (branch (second Tag)) (branch (first Tag))) : Empty :=
  firstDistinguishes fun ρ => (h ⟨Sum.inr (), ρ⟩).symm

private def keepFirst (A : Ty) (admit : Env [Tag, A, A] → Type a) :
    Container.DepPoly (interaction (.tensor A A) [Tag, A, A]) where
  Pre := admit
  Post ρ _ out := out.1 ≡ ρ.2.1

section
variable (P : Container.DepPoly.{_, _, i, j} (interaction Tag [Tag]))
    (admit : Env [Tag, A, A] → Type a)

/-- Pick one admission for the tag. Only the right arm imposes a condition
on the retained fields, and only if that admission permits the right tag. -/
def requirement (ρ : Env [Tag, A, A]) :=
  let u : Env [Tag] := ⟨ρ.1, ⟨⟩⟩
  (a : P.Pre u) × (P.Post u a (Sum.inr ()) → ρ.2.1 ≡ ρ.2.2.1)

def sufficient (derive : (ρ : Env [Tag, A, A]) → admit ρ → requirement P ρ) :
    (selectOrder (second A)).Accepts (.left (.right (.right .nil))) P (keepFirst A admit) :=
  fun ρ h =>
    let req := derive ρ h
    ⟨req.1, fun
      | .inl _, _ => .refl
      | .inr (), e => (req.2 e).symm⟩

def required (accept :
    (selectOrder (second A)).Accepts (.left (.right (.right .nil))) P (keepFirst A admit))
    (ρ : Env [Tag, A, A]) (h : admit ρ) : requirement P ρ :=
  let step := accept ρ h
  ⟨step.1, fun e => (step.2 (Sum.inr ()) e).symm⟩

end

/-- With the actual input tag, equal fields are required only on the right. -/
private def inputTag : Container.DepPoly (interaction Tag [Tag]) where
  Pre _ := Unit
  Post ρ _ tag := ρ.1 ≡ tag

def sameFirst (flag : Val Tag) (x y : Val A) (right : flag ≡ Sum.inr () → x ≡ y) :
    let ρ : Env [Tag, A, A] := ⟨flag, x, y, ⟨⟩⟩
    ((branch (second A)).run ρ).1 ≡ ((branch (first A)).run ρ).1 :=
  let admit := fun ρ : Env [Tag, A, A] => ρ.1 ≡ Sum.inr () → ρ.2.1 ≡ ρ.2.2.1
  let ok := (Producer.var (A := Tag)).verifyCut (.left (.right (.right .nil))) (selectOrder (second A))
    (P := inputTag) (S := keepFirst A admit) (fun _ _ => .refl)
    (sufficient inputTag admit (fun _ h => ⟨(), h⟩))
  let fixed : ((branch (first A)).run ⟨flag, x, y, ⟨⟩⟩).1 ≡ x := by cases flag <;> exact .refl
  (ok ⟨flag, x, y, ⟨⟩⟩ right).trans fixed.symm

def equalFields (flag : Val Tag) (x y : Val A) (e : x ≡ y) :
    let ρ : Env [Tag, A, A] := ⟨flag, x, y, ⟨⟩⟩
    ((branch (second A)).run ρ).1 ≡ ((branch (first A)).run ρ).1 :=
  sameFirst flag x y (fun _ => e)

end Sonatina.Checks.Hole
