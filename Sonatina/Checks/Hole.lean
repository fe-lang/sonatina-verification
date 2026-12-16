import Sonatina.Analysis.Consumer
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

variable {A : Ty Structural.Base} {O : Type o}

/-- Fill the body of a tensor elimination at the existing cut. -/
def plug (body : Command Structural .pure [.tensor A A] [A, A]) : Command Structural .pure [.tensor A A] [A, A] :=
  .cut (.pair .var (first A) .var) (connect A) (.split body)

def factor (A : Ty Structural.Base) : Factor plug (program (first A) (first A)) :=
  ⟨send (first A), rfl⟩

variable (k : Val Structural A × Val Structural A → O)

def tests {Γ : Ctx Structural.Base} : Tests (Command Structural .pure [.tensor A A] Γ) O where
  Test := Env Structural Γ
  observe ρ c := k (c.run ρ)

/-- Compare a replacement body with the incoming pair under the caller's observer. -/
private def preserves (xy out : Val Structural A × Val Structural A) : Type := PLift (k xy = k out)

def exchange (h : ∀ x y : Val Structural A, k (x, y) = k (y, x)) :
    Candidate (tests k) (program (first A) (first A)) :=
  let c := Consumer.split (send (second A))
  let proof : c.Obligation ⟨⟩ (preserves k) := fun x y => ⟨h x y⟩
  Candidate.refill (factor A) (send (second A)) fun ρ =>
    (c.atInput ⟨⟩ (preserves k) proof (ρ.1, ρ.2.1)).down

theorem necessary (h : Equivalent (tests k)
    (program (first A) (first A)) (plug (send (second A)))) (x y : Val Structural A) :
    k (x, y) = k (y, x) :=
  let c := Consumer.split (send (second A))
  let proof := c.ofInputs ⟨⟩ (preserves k) fun xy =>
    ⟨(factor A).necessary (Δ := tests k) (x := send (second A)) h ⟨xy.1, xy.2, ⟨⟩⟩⟩
  (proof x y).down

theorem firstDistinguishes (h : Equivalent (tests (A := Tag) Prod.fst)
    (program (first Tag) (first Tag)) (plug (send (second Tag)))) : False :=
  nomatch necessary (A := Tag) Prod.fst h (Sum.inl ()) (Sum.inr ())

-- The observer assigns a number to each tag before adding.
private def label : Val Structural Tag → Nat
  | .inl () => 0
  | .inr () => 7

def sum (xy : Val Structural Tag × Val Structural Tag) := label xy.1 + label xy.2

def swapped := exchange (A := Tag) sum fun x y =>
  Nat.add_comm (label x) (label y)

theorem tie : (Candidate.choose (fun _ => 0) [swapped]).winner.term =
    program (first Tag) (first Tag) := rfl

theorem empty : (Candidate.choose (Δ := tests (A := Tag) sum)
    (source := program (first Tag) (first Tag)) (fun _ => 0) []).winner.term =
    program (first Tag) (first Tag) := rfl

/-- If the admission guarantees that the two fields agree, the entire
result pair is preserved, so every observer accepts the exchange. -/
def equalInputs (S : Container.DepPoly.{_, _, a, b} (interaction Structural (.tensor A A) [A, A]))
    (equal : ∀ ρ : Env Structural [A, A], S.Pre ρ → ρ.1 = ρ.2.1)
    (good : Container.Evidence S (program (first A) (first A)).run) :
    Container.Evidence S (plug (send (second A))).run :=
  Command.refill S (factor A) (send (second A))
    (fun ρ h => let e := equal ρ h; Prod.ext e e.symm) good

/-- Both arms receive the same two inputs. Filling the right arm with
`first A` makes the arms identical while still consuming the tag. -/
private def selectOrder (right : Order A) : Consumer Structural .pure Tag [.tensor A A] [A, A] :=
  .caseSum (.drop (send (first A))) (.drop (send right))

private def flagSplit (A : Ty Structural.Base) : Binding.Split [Tag] [A, A] [Tag, A, A] :=
  .left (.right (.right .nil))

def branch (right : Order A) : Command Structural .pure [.tensor A A] [Tag, A, A] :=
  .cut .var (flagSplit A) (selectOrder right)

theorem bothArms (x y : Val Structural A) :
    let c := branch (second A)
    (c.run ⟨Sum.inl (), x, y, ⟨⟩⟩ = (x, y)) ∧ (c.run ⟨Sum.inr (), x, y, ⟨⟩⟩ = (y, x)) :=
  ⟨rfl, rfl⟩

def sameSum : Candidate (tests (A := Tag) sum) (branch (second Tag)) :=
  .refill (K := branch) ⟨second Tag, rfl⟩ (first Tag) fun ⟨flag, ρ⟩ =>
    match flag with
    | .inl _ => rfl
    | .inr _ => (swapped.correct ρ).symm

theorem differentFirst (h : Equivalent (tests (A := Tag) Prod.fst)
    (branch (second Tag)) (branch (first Tag))) : False :=
  firstDistinguishes fun ρ => (h ⟨Sum.inr (), ρ⟩).symm

private def keepFirst (A : Ty Structural.Base) (admit : Env Structural [Tag, A, A] → Type a) :
    Container.DepPoly (interaction Structural (.tensor A A) [Tag, A, A]) where
  Pre := admit
  Post ρ _ out := PLift (out.1 = ρ.2.1)

section
variable (P : Container.DepPoly.{_, _, i, j} (interaction Structural Tag [Tag]))
    (admit : Env Structural [Tag, A, A] → Type a)

/-- Pick one admission for the tag. Only the right arm imposes a condition
on the retained fields, and only if that admission permits the right tag. -/
structure requirement (ρ : Env Structural [Tag, A, A]) where
  admit : P.Pre ⟨ρ.1, ⟨⟩⟩
  onRight : P.Post ⟨ρ.1, ⟨⟩⟩ admit (Sum.inr ()) → ρ.2.1 = ρ.2.2.1

def sufficient (derive : (ρ : Env Structural [Tag, A, A]) → admit ρ → requirement P ρ) :
    (selectOrder (second A)).Accepts (flagSplit A) P (keepFirst A admit) :=
  (selectOrder (second A)).toAccepts (flagSplit A) P (keepFirst A admit)
    fun ρ h =>
      let req := derive ρ h
      ⟨req.admit, (fun _ _ => ⟨rfl⟩), (fun _ e => ⟨(req.onRight e).symm⟩)⟩

def required (accept :
    (selectOrder (second A)).Accepts (flagSplit A) P (keepFirst A admit))
    (ρ : Env Structural [Tag, A, A]) (h : admit ρ) : requirement P ρ :=
  let arms := (selectOrder (second A)).ofAccepts (flagSplit A) P
    (keepFirst A admit) accept ρ h
  ⟨arms.1, fun e => (arms.2.2 () e).down.symm⟩

end

private def flagLens (A : Ty Structural.Base) :=
  (selectOrder (second A)).lens (flagSplit A)

section
variable (p : Producer Structural Tag [Tag]) (admit : Env Structural [Tag, A, A] → Type a)

/-- The producer sees only the flag. Every admitted caller for which it
returns the right tag must supply equal fields. -/
def flagCondition : Prop :=
  ∀ (ρ : Env Structural [Tag, A, A]), admit ρ → p.run ⟨ρ.1, ⟨⟩⟩ = Sum.inr () → ρ.2.1 = ρ.2.2.1

def demandSufficient (right : flagCondition p admit) :
    Container.Evidence ((flagLens A).demand (keepFirst A admit)) p.run :=
  let provider : Container.Section (interaction Structural Tag [Tag]) := p.run
  let accept := sufficient provider.graph admit (fun ρ h => ⟨⟨⟩, fun e => right ρ h e.down⟩)
  Container.Evidence.map ((flagLens A).demandMap accept) provider.graphEvidence

theorem demandNecessary (ok : Container.Evidence ((flagLens A).demand (keepFirst A admit)) p.run) :
    flagCondition p admit :=
  fun ρ h e =>
    let result := ((flagLens A).ofDemand ok ρ h).down
    result.symm.trans (congrArg (fun t => ((selectOrder (second A)).run ρ.2 t).1) e)

end

theorem sameFirst (flag : Val Structural Tag) (x y : Val Structural A) (right : flag = Sum.inr () → x = y) :
    let ρ : Env Structural [Tag, A, A] := ⟨flag, x, y, ⟨⟩⟩
    ((branch (second A)).run ρ).1 = ((branch (first A)).run ρ).1 :=
  let admit := fun ρ : Env Structural [Tag, A, A] => PLift (ρ.1 = Sum.inr () → ρ.2.1 = ρ.2.2.1)
  let ok := (flagLens A).ofDemand (demandSufficient .var admit (fun _ h => h.down))
  let fixed : ((branch (first A)).run ⟨flag, x, y, ⟨⟩⟩).1 = x := by cases flag <;> rfl
  (ok ⟨flag, x, y, ⟨⟩⟩ ⟨right⟩).down.trans fixed.symm

theorem equalFields (flag : Val Structural Tag) (x y : Val Structural A) (e : x = y) :
    let ρ : Env Structural [Tag, A, A] := ⟨flag, x, y, ⟨⟩⟩
    ((branch (second A)).run ρ).1 = ((branch (first A)).run ρ).1 :=
  sameFirst flag x y (fun _ => e)

/-- A producer can meet the unrestricted demand while consuming its flag. -/
def alwaysLeft : Producer Structural Tag [Tag] :=
  let left : Consumer Structural .pure .one [Tag] [] := .drop (.cut (.inl .unit) .nil (.covar .here))
  .mu (.cut .var (.left .nil) (.caseSum left left))

def alwaysLeftMeets (A : Ty Structural.Base) :
    Container.Evidence ((flagLens A).demand (keepFirst A (fun _ => Unit))) alwaysLeft.run :=
  demandSufficient alwaysLeft _ fun ⟨t, _⟩ _ e => by cases t <;> exact nomatch e

/-- With unrestricted callers, the same flag can arrive alongside distinct
fields. The producer cannot safely select the right arm on any input. -/
theorem onlyLeft (p : Producer Structural Tag [Tag])
    (ok : Container.Evidence ((flagLens Tag).demand (keepFirst Tag (fun _ => Unit))) p.run)
    (t : Val Structural Tag) : p.run ⟨t, ⟨⟩⟩ = Sum.inl () := by
  cases e : p.run ⟨t, ⟨⟩⟩ with
  | inl _ => rfl
  | inr _ =>
    nomatch demandNecessary p (fun _ => Unit) ok
      ⟨t, Sum.inl (), Sum.inr (), ⟨⟩⟩ () e

/-! Both direct sends remove the tensor elimination and preserve the sum. -/

private def straight : Candidate (tests (A := Tag) sum) (program (first Tag) (first Tag)) :=
  ⟨send (first Tag), fun _ => rfl⟩

private def reversed : Candidate (tests (A := Tag) sum) (program (first Tag) (first Tag)) :=
  ⟨send (second Tag), swapped.correct⟩

private def consumerCost {T : Ty Structural.Base} {Δ Γ : Ctx Structural.Base} : Consumer Structural .pure T Δ Γ → Nat
  | .covar _ => 0
  | .muTilde _ | .dup _ | .drop _ | .caseSum _ _ | .split _ => 1

private def cost {Δ Γ : Ctx Structural.Base} : Command Structural .pure Δ Γ → Nat
  | .cut _ _ c => consumerCost c
  | .join _ _ _ => 1

theorem cheaperTie :
    let m := Candidate.choose cost [reversed, straight]
    (m.winner.term = send (second Tag)) ∧ (m.position = .there .here) :=
  ⟨rfl, rfl⟩

theorem uniqueLast :
    let m := Candidate.choose cost [swapped, straight]
    (m.winner.term = send (first Tag)) ∧ (m.position = .there (.there .here)) ∧
      (cost m.winner.term ≤ cost swapped.term) :=
  ⟨rfl, rfl, (Candidate.choose cost [swapped, straight]).least swapped (.there .here)⟩

end Sonatina.Checks.Hole
