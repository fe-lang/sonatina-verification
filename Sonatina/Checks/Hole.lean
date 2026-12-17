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
open Structural

variable {A : Ty Structural.Base} {O : Type o}

/-- Fill the body of a tensor elimination at the existing cut. -/
def plug (body : Acyclic Structural [.tensor A A] [A, A]) :
    Acyclic Structural [.tensor A A] [A, A] :=
  ⟨.cut (.pair .var (first A) .var) (connect A) (.splitBoth body.val), body.property⟩

def factor (A : Ty Structural.Base) :
    Factor plug ⟨program (first A) (first A), trivial⟩ :=
  ⟨⟨send (first A), trivial⟩, rfl⟩

variable (k : Val valBase A × Val valBase A → O)

def tests {Γ : Ctx Structural.Base} : Tests (Acyclic Structural [.tensor A A] Γ) O where
  Test := Env valBase Γ
  observe ρ c := k (Structural.run c.val c.property ρ)

/-- Compare a replacement body with the incoming pair under the caller's observer. -/
private def preserves (xy : Val valBase (.tensor A A))
    (out : ExitVal valBase [.tensor A A]) : Type := PLift (k xy = k (ExitVal.get out))

def exchange (h : ∀ x y : Val valBase A, k (x, y) = k (y, x)) :
    Candidate (tests k) ⟨program (first A) (first A), trivial⟩ :=
  let c := Consumer.splitBoth (send (second A))
  let proof : c.Obligation (L := Structural) valBase pureOp trivial ⟨⟩ (preserves k) := fun x y => ⟨h x y⟩
  Candidate.refill (factor A) ⟨send (second A), trivial⟩ fun ρ =>
    (c.atInput (L := Structural) valBase pureOp trivial ⟨⟩ (preserves k) proof (ρ.1, ρ.2.1)).down

theorem necessary (h : Equivalent (tests k)
    ⟨program (first A) (first A), trivial⟩ (plug ⟨send (second A), trivial⟩)) (x y : Val valBase A) :
    k (x, y) = k (y, x) :=
  let c := Consumer.splitBoth (send (second A))
  let proof := c.ofInputs (L := Structural) valBase pureOp trivial ⟨⟩ (preserves k) fun xy =>
    ⟨(factor A).necessary (Δ := tests k) (x := ⟨send (second A), trivial⟩) h ⟨xy.1, xy.2, ⟨⟩⟩⟩
  (proof x y).down

theorem firstDistinguishes (h : Equivalent (tests (A := Tag) Prod.fst)
    ⟨program (first Tag) (first Tag), trivial⟩ (plug ⟨send (second Tag), trivial⟩)) : False :=
  nomatch necessary (A := Tag) Prod.fst h (Sum.inl ()) (Sum.inr ())

-- The observer assigns a number to each tag before adding.
private def label : Val valBase Tag → Nat
  | .inl () => 0
  | .inr () => 7

def sum (xy : Val valBase (.tensor Tag Tag)) := label xy.1 + label xy.2

def swapped := exchange (A := Tag) sum fun x y =>
  Nat.add_comm (label x) (label y)

theorem tie : (Candidate.choose (fun _ => 0) [swapped]).winner.term =
    ⟨program (first Tag) (first Tag), trivial⟩ := rfl

theorem empty : (Candidate.choose (Δ := tests (A := Tag) sum)
    (source := ⟨program (first Tag) (first Tag), trivial⟩) (fun _ => 0) []).winner.term =
    ⟨program (first Tag) (first Tag), trivial⟩ := rfl

/-- If the admission guarantees that the two fields agree, the entire
result pair is preserved, so every observer accepts the exchange. -/
def equalInputs (S : Container.DepPoly.{_, _, a, b} (interaction valBase [.tensor A A] [A, A]))
    (equal : ∀ ρ : Env valBase [A, A], S.Pre ρ → ρ.1 = ρ.2.1)
    (good : Container.Evidence S ((program (first A) (first A)).runPure (L := Structural) valBase pureOp
      trivial)) :
    Container.Evidence S ((plug ⟨send (second A), trivial⟩).val.runPure (L := Structural) valBase pureOp
      trivial) :=
  Command.refill (L := Structural) (d := program (first A) (first A)) valBase pureOp trivial
    S (K := fun x => (plug (A := A) x).val)
    ⟨(factor A).original, congrArg Subtype.val (factor A).rebuild⟩ ⟨send (second A), trivial⟩ trivial
    (fun ρ h => let e := equal ρ h; congrArg Sum.inl (Prod.ext e e.symm)) good

/-- Both arms receive the same two inputs. Filling the right arm with
`first A` makes the arms identical while still consuming the tag. -/
private def selectOrder (right : Order A) : Consumer Structural Tag [.tensor A A] [A, A] :=
  .caseSum (.drop (send (first A))) (.diag _) (.drop (send right))

private def flagCover (A : Ty Structural.Base) : Binding.Cover [Tag] [A, A] [Tag, A, A] :=
  .left (.right (.right .nil))

def branch (right : Order A) : Acyclic Structural [.tensor A A] [Tag, A, A] :=
  ⟨.cut .var (flagCover A) (selectOrder right), trivial, trivial⟩

private def run (d : Acyclic Structural [.tensor A A] [Tag, A, A]) :=
  Structural.run d.val d.property

theorem bothArms (x y : Val valBase A) :
    let c := branch (second A)
    (run c ⟨Sum.inl (), x, y, ⟨⟩⟩ = (x, y)) ∧ (run c ⟨Sum.inr (), x, y, ⟨⟩⟩ = (y, x)) :=
  ⟨rfl, rfl⟩

def sameSum : Candidate (tests (A := Tag) sum) (branch (second Tag)) :=
  .refill (K := branch) ⟨second Tag, rfl⟩ (first Tag) fun ⟨flag, ρ⟩ =>
    match flag with
    | .inl _ => rfl
    | .inr _ => (swapped.correct ρ).symm

theorem differentFirst (h : Equivalent (tests (A := Tag) Prod.fst)
    (branch (second Tag)) (branch (first Tag))) : False :=
  firstDistinguishes fun ρ => (h ⟨Sum.inr (), ρ⟩).symm

private def keepFirst (A : Ty Structural.Base) (admit : Env valBase [Tag, A, A] → Type a) :
    Container.DepPoly (interaction valBase [.tensor A A] [Tag, A, A]) where
  Pre := admit
  Post ρ _ out := PLift ((ExitVal.get out).1 = ρ.2.1)

section
variable (P : Container.DepPoly.{_, _, i, j} (valueInteraction valBase Tag [Tag]))
    (admit : Env valBase [Tag, A, A] → Type a)

/-- Pick one admission for the tag. Only the right arm imposes a condition
on the retained fields, and only if that admission permits the right tag. -/
structure requirement (ρ : Env valBase [Tag, A, A]) where
  admit : P.Pre ⟨ρ.1, ⟨⟩⟩
  onRight : P.Post ⟨ρ.1, ⟨⟩⟩ admit (Sum.inr ()) → ρ.2.1 = ρ.2.2.1

def sufficient (derive : (ρ : Env valBase [Tag, A, A]) → admit ρ → requirement P ρ) :
    (selectOrder (second A)).Accepts (L := Structural) valBase pureOp
      ⟨trivial, trivial⟩ (flagCover A) P (keepFirst A admit) :=
  (selectOrder (second A)).toAccepts (L := Structural) valBase pureOp
      ⟨trivial, trivial⟩ (flagCover A) P (keepFirst A admit)
    fun ρ h =>
      let req := derive ρ h
      ⟨req.admit, (fun _ _ => ⟨rfl⟩), (fun _ e => ⟨(req.onRight e).symm⟩)⟩

def required (accept :
    (selectOrder (second A)).Accepts (L := Structural) valBase pureOp
      ⟨trivial, trivial⟩ (flagCover A) P (keepFirst A admit))
    (ρ : Env valBase [Tag, A, A]) (h : admit ρ) : requirement P ρ :=
  let arms := (selectOrder (second A)).ofAccepts (L := Structural) valBase pureOp
      ⟨trivial, trivial⟩ (flagCover A) P
    (keepFirst A admit) accept ρ h
  ⟨arms.1, fun e => (arms.2.2 () e).down.symm⟩

end

private def flagLens (A : Ty Structural.Base) :=
  (selectOrder (second A)).lens (L := Structural) valBase pureOp
      ⟨trivial, trivial⟩ (flagCover A)

section
variable (p : Container.Section (valueInteraction valBase Tag [Tag])) (admit : Env valBase [Tag, A, A] → Type a)

/-- The producer sees only the flag. Every admitted caller for which it
returns the right tag must supply equal fields. -/
def flagCondition : Prop :=
  ∀ (ρ : Env valBase [Tag, A, A]), admit ρ → p ⟨ρ.1, ⟨⟩⟩ = Sum.inr () → ρ.2.1 = ρ.2.2.1

def demandSufficient (right : flagCondition p admit) :
    Container.Evidence ((flagLens A).demand (keepFirst A admit)) p :=
  let accept := sufficient p.graph admit (fun ρ h => ⟨⟨⟩, fun e => right ρ h e.down⟩)
  Container.Evidence.map ((flagLens A).demandMap accept) p.graphEvidence

theorem demandNecessary (ok : Container.Evidence ((flagLens A).demand (keepFirst A admit)) p) :
    flagCondition p admit :=
  fun ρ h e =>
    let result := ((flagLens A).ofDemand ok ρ h).down
    result.symm.trans (congrArg (fun t => (ExitVal.get ((selectOrder (second A)).runPure (L := Structural) valBase pureOp
      ⟨trivial, trivial⟩ ρ.2 t)).1) e)

end

theorem sameFirst (flag : Val valBase Tag) (x y : Val valBase A) (right : flag = Sum.inr () → x = y) :
    let ρ : Env valBase [Tag, A, A] := ⟨flag, x, y, ⟨⟩⟩
    (run (branch (second A)) ρ).1 = (run (branch (first A)) ρ).1 :=
  let admit := fun ρ : Env valBase [Tag, A, A] => PLift (ρ.1 = Sum.inr () → ρ.2.1 = ρ.2.2.1)
  let ok := (flagLens A).ofDemand (demandSufficient (fun ρ => ρ.1) admit (fun _ h => h.down))
  let fixed : (run (branch (first A)) ⟨flag, x, y, ⟨⟩⟩).1 = x := by cases flag <;> rfl
  (ok ⟨flag, x, y, ⟨⟩⟩ ⟨right⟩).down.trans fixed.symm

theorem equalFields (flag : Val valBase Tag) (x y : Val valBase A) (e : x = y) :
    let ρ : Env valBase [Tag, A, A] := ⟨flag, x, y, ⟨⟩⟩
    (run (branch (second A)) ρ).1 = (run (branch (first A)) ρ).1 :=
  sameFirst flag x y (fun _ => e)

/-- The tag command can run under any additional return interface. -/
def alwaysLeft {D : Ctx Structural.Base} : Command Structural (Tag :: D) [Tag] :=
  let left : Consumer Structural .one (Tag :: D) [] := .drop (.cut (.inl .unit) .nil (.covar .here))
  .cut .var (.left .nil) (.caseSum left .nil left)

def alwaysLeftMeets (A : Ty Structural.Base) :
    Container.Evidence ((flagLens A).demand (keepFirst A (fun _ => Unit))) (Structural.run alwaysLeft ⟨trivial, trivial⟩) :=
  demandSufficient (Structural.run alwaysLeft ⟨trivial, trivial⟩) _ fun ⟨t, _⟩ _ e => by cases t <;> exact nomatch e

/-- With unrestricted callers, the same flag can arrive alongside distinct
fields. The producer cannot safely select the right arm on any input. -/
theorem onlyLeft (p : Container.Section (valueInteraction valBase Tag [Tag]))
    (ok : Container.Evidence ((flagLens Tag).demand (keepFirst Tag (fun _ => Unit))) p)
    (t : Val valBase Tag) : p ⟨t, ⟨⟩⟩ = Sum.inl () := by
  cases e : p ⟨t, ⟨⟩⟩ with
  | inl _ => rfl
  | inr _ =>
    nomatch demandNecessary p (fun _ => Unit) ok
      ⟨t, Sum.inl (), Sum.inr (), ⟨⟩⟩ () e

/-! Both direct sends remove the tensor elimination and preserve the sum. -/

private def straight : Candidate (tests (A := Tag) sum) ⟨program (first Tag) (first Tag), trivial⟩ :=
  ⟨⟨send (first Tag), trivial⟩, fun _ => rfl⟩

private def reversed : Candidate (tests (A := Tag) sum) ⟨program (first Tag) (first Tag), trivial⟩ :=
  ⟨⟨send (second Tag), trivial⟩, swapped.correct⟩

private def consumerCost {T : Ty Structural.Base} {Δ Γ : Ctx Structural.Base} : Consumer Structural T Δ Γ → Nat
  | .absurd | .covar _ => 0
  | .muTilde _ | .drop _ | .caseSum _ _ _ | .split _ _ => 1

private def cost {Δ Γ : Ctx Structural.Base} (d : Acyclic Structural Δ Γ) : Nat :=
  match d.val with
  | .cut _ _ c => consumerCost c
  | .join _ _ _ | .loop _ _ _ => 1
  | .perform op _ _ _ => nomatch op

theorem cheaperTie :
    let m := Candidate.choose cost [reversed, straight]
    (m.winner.term.val = send (second Tag)) ∧ (m.position = .there .here) :=
  ⟨rfl, rfl⟩

theorem uniqueLast :
    let m := Candidate.choose cost [swapped, straight]
    (m.winner.term.val = send (first Tag)) ∧ (m.position = .there (.there .here)) ∧
      (cost m.winner.term ≤ cost swapped.term) :=
  ⟨rfl, rfl, (Candidate.choose cost [swapped, straight]).least swapped (.there .here)⟩

end Sonatina.Checks.Hole
