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
open scoped Prelude

variable {A : Ty} {O : Type o}

/-- Fill the body of a tensor elimination at the existing cut. -/
def plug (body : Command [.tensor A A, A, A]) : Command [.tensor A A, A, A] :=
  .cut (.pair .var (first A) .var) (connect A) (.split body)

def factor (A : Ty) : Factor plug (program (first A) (first A)) :=
  ⟨send (first A), .refl⟩

variable (k : Val A × Val A → O)

def tests {Γ : Ctx} : Tests (Command (.tensor A A :: Γ)) O where
  Test := Env Γ
  observe ρ c := k (c.run ρ)

/-- Compare a replacement body with the incoming pair under the caller's observer. -/
private def preserves (xy out : Val A × Val A) := k xy ≡ k out

def exchange (h : (x y : Val A) → k (x, y) ≡ k (y, x)) :
    Candidate (tests k) (program (first A) (first A)) :=
  let c := Consumer.split (send (second A))
  let proof : c.Obligation ⟨⟩ (preserves k) := h
  Candidate.refill (factor A) (send (second A)) fun ρ =>
    c.atInput ⟨⟩ (preserves k) proof (ρ.1, ρ.2.1)

def necessary (h : Equivalent (tests k)
    (program (first A) (first A)) (plug (send (second A)))) (x y : Val A) :
    k (x, y) ≡ k (y, x) :=
  let c := Consumer.split (send (second A))
  let proof := c.ofInputs ⟨⟩ (preserves k) fun xy =>
    (factor A).necessary (Δ := tests k) (x := send (second A)) h ⟨xy.1, xy.2, ⟨⟩⟩
  proof x y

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
private def selectOrder (right : Order A) : Consumer Tag [.tensor A A, A, A] :=
  .caseSum (.dropUnit (send (first A))) (.dropUnit (send right))

private def flagSplit (A : Ty) : Binding.Split [Tag] [A, A] [Tag, A, A] :=
  .left (.right (.right .nil))

def branch (right : Order A) : Command [.tensor A A, Tag, A, A] :=
  .cut .var (flagSplit A) (selectOrder right)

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
    (selectOrder (second A)).Accepts (flagSplit A) P (keepFirst A admit) :=
  (selectOrder (second A)).toAccepts (flagSplit A) P (keepFirst A admit)
    fun ρ h =>
      let req := derive ρ h
      ⟨req.1, (fun _ => .refl), (fun e => (req.2 e).symm)⟩

def required (accept :
    (selectOrder (second A)).Accepts (flagSplit A) P (keepFirst A admit))
    (ρ : Env [Tag, A, A]) (h : admit ρ) : requirement P ρ :=
  let arms := (selectOrder (second A)).ofAccepts (flagSplit A) P
    (keepFirst A admit) accept ρ h
  ⟨arms.1, fun e => (arms.2.2 e).symm⟩

end

private def flagLens (A : Ty) :=
  (selectOrder (second A)).lens (flagSplit A)

section
variable (p : Producer Tag [Tag]) (admit : Env [Tag, A, A] → Type a)

/-- The producer sees only the flag. Every admitted caller for which it
returns the right tag must supply equal fields. -/
def flagCondition :=
  (ρ : Env [Tag, A, A]) → admit ρ → p.run ⟨ρ.1, ⟨⟩⟩ ≡ Sum.inr () → ρ.2.1 ≡ ρ.2.2.1

def demandSufficient (right : flagCondition p admit) :
    Container.Evidence ((flagLens A).demand (keepFirst A admit)) p.run :=
  let provider : Container.Section (interaction Tag [Tag]) := p.run
  let accept := sufficient provider.graph admit (fun ρ h => ⟨⟨⟩, right ρ h⟩)
  Container.Evidence.map ((flagLens A).demandMap accept) provider.graphEvidence

def demandNecessary (ok : Container.Evidence ((flagLens A).demand (keepFirst A admit)) p.run) :
    flagCondition p admit :=
  fun ρ h e =>
    let result := (flagLens A).ofDemand ok ρ h
    result.symm.trans (Identity.cong (fun t => ((selectOrder (second A)).run ρ.2 t).1) e)

end

def sameFirst (flag : Val Tag) (x y : Val A) (right : flag ≡ Sum.inr () → x ≡ y) :
    let ρ : Env [Tag, A, A] := ⟨flag, x, y, ⟨⟩⟩
    ((branch (second A)).run ρ).1 ≡ ((branch (first A)).run ρ).1 :=
  let admit := fun ρ : Env [Tag, A, A] => ρ.1 ≡ Sum.inr () → ρ.2.1 ≡ ρ.2.2.1
  let ok := (flagLens A).ofDemand (demandSufficient .var admit (fun _ h => h))
  let fixed : ((branch (first A)).run ⟨flag, x, y, ⟨⟩⟩).1 ≡ x := by cases flag <;> exact .refl
  (ok ⟨flag, x, y, ⟨⟩⟩ right).trans fixed.symm

def equalFields (flag : Val Tag) (x y : Val A) (e : x ≡ y) :
    let ρ : Env [Tag, A, A] := ⟨flag, x, y, ⟨⟩⟩
    ((branch (second A)).run ρ).1 ≡ ((branch (first A)).run ρ).1 :=
  sameFirst flag x y (fun _ => e)

/-- A producer can meet the unrestricted demand while consuming its flag. -/
def alwaysLeft : Producer Tag [Tag] :=
  let left : Consumer .one [Tag] := .dropUnit (.cut (.inl .unit) .nil .covar)
  .mu (.cut .var (.left .nil) (.caseSum left left))

def alwaysLeftMeets (A : Ty) :
    Container.Evidence ((flagLens A).demand (keepFirst A (fun _ => Unit))) alwaysLeft.run :=
  demandSufficient alwaysLeft _ fun ⟨t, _⟩ _ e => by cases t <;> exact nomatch e.toEq

/-- With unrestricted callers, the same flag can arrive alongside distinct
fields. The producer cannot safely select the right arm on any input. -/
def onlyLeft (p : Producer Tag [Tag])
    (ok : Container.Evidence ((flagLens Tag).demand (keepFirst Tag (fun _ => Unit))) p.run)
    (t : Val Tag) : p.run ⟨t, ⟨⟩⟩ ≡ Sum.inl () := by
  cases e : p.run ⟨t, ⟨⟩⟩ with
  | inl _ => exact .refl
  | inr _ =>
    nomatch (demandNecessary p (fun _ => Unit) ok
      ⟨t, Sum.inl (), Sum.inr (), ⟨⟩⟩ () (e ▸ .refl)).toEq

/-! Both direct sends remove the tensor elimination and preserve the sum. -/

private def straight : Candidate (tests (A := Tag) sum) (program (first Tag) (first Tag)) :=
  ⟨send (first Tag), fun _ => .refl⟩

private def reversed : Candidate (tests (A := Tag) sum) (program (first Tag) (first Tag)) :=
  ⟨send (second Tag), swapped.correct⟩

private def consumerCost {T : Ty} {Γ : Ctx} : Consumer T Γ → Nat
  | .covar => 0
  | .muTilde _ | .dropUnit _ | .caseSum _ _ | .split _ => 1

private def cost {Γ : Ctx} : Command Γ → Nat
  | .cut _ _ c => consumerCost c

def cheaperTie :
    let m := Candidate.choose cost [reversed, straight]
    (m.winner.term ≡ send (second Tag)) × (m.position ≡ .there .here) :=
  ⟨.refl, .refl⟩

def uniqueLast :
    let m := Candidate.choose cost [swapped, straight]
    (m.winner.term ≡ send (first Tag)) × (m.position ≡ .there (.there .here)) ×
      PLift (cost m.winner.term ≤ cost swapped.term) :=
  ⟨.refl, .refl, (Candidate.choose cost [swapped, straight]).least swapped (.there .here)⟩

end Sonatina.Checks.Hole
