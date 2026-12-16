import Sonatina.Analysis.Exchange
import Sonatina.Checks.Hole

/-! Exercise the pass on IR built independently of its matcher. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Rewrite

open Prelude Sonatina.Sequent Sonatina.Sequent.Exchange
open Sonatina.Checks.Exchange

variable {A : Ty Structural.Base}

/-- Place the tag between the two fields. The result can have the same
type in all three positions, so only the cut witness identifies the tag. -/
private def branch (p : Producer Structural Tag [Tag]) (right : Command Structural .pure [Pair A] [A, A]) :
    Command Structural .pure [Pair A] [A, Tag, A] :=
  .cut p (.right (.left (.right .nil)))
    (.caseSum (.drop (send (first A))) (.drop right))

def source (A : Ty Structural.Base) (p : Producer Structural Tag [Tag]) :=
  branch p (program (first A) (second A))

private def direct (A : Ty Structural.Base) (p : Producer Structural Tag [Tag]) :=
  branch p (send (first A))

private def allInputs (_ : Env Structural [A, Tag, A]) := True

-- Price the remaining tensor elimination in the right arm.
set_option backward.match.sparseCases false in
private def cost : Command Structural .pure [Pair A] [A, Tag, A] → Nat
  | .cut _ _ (.caseSum _ (.drop (.cut _ _ (.split _)))) => 1
  | _ => 0

theorem found (p : Producer Structural Tag [Tag]) : (find (source A p)).isSome = true := rfl

/-- Reduction of the generated condition for an arbitrary producer and
field type. The input tag matters only through the producer's result. -/
theorem firstCondition (p : Producer Structural Tag [Tag]) (admit : Env Structural [A, Tag, A] → Prop) :
    obligation admit Prod.fst (find (source A p)) ↔
      ∀ ρ, admit ρ → p.run ⟨ρ.2.1, ⟨⟩⟩ = Sum.inr () → ρ.1 = ρ.2.2.1 := by
  change (∀ ρ, admit ρ → ∀ xy : Val Structural (Pair A),
    p.run ⟨ρ.2.1, ⟨⟩⟩ = Sum.inr () ∧ (ρ.1, ρ.2.2.1) = xy → xy.2 = xy.1) ↔ _
  constructor
  · exact fun h ρ a tag => (h ρ a _ ⟨tag, rfl⟩).symm
  · intro h ρ a xy hit
    obtain ⟨tag, rfl⟩ := hit
    exact (h ρ a tag).symm

private theorem sumOK : obligation allInputs Hole.sum (find (source Tag .var)) :=
  bySymmetry allInputs Hole.sum (fun _ => Nat.add_comm _ _) (find (source Tag .var))

private def sumChoice :=
  select allInputs Hole.sum (find (source Tag .var)) (some (.isTrue sumOK)) cost

theorem sumWins :
    sumChoice.winner.term = direct Tag .var ∧ sumChoice.position = .there .here := ⟨rfl, rfl⟩

/-- The selected term preserves the sum even where the full answers differ. -/
theorem sumResult (ρ : Env Structural [Tag, Tag, Tag]) :
    Hole.sum ((source Tag .var).run ρ) = Hole.sum (sumChoice.winner.term.run ρ) :=
  sumChoice.winner.correct ⟨ρ, True.intro⟩

private def distinct : Env Structural [Tag, Tag, Tag] := ⟨Sum.inl (), Sum.inr (), Sum.inr (), ⟨⟩⟩

theorem differentAnswers :
    (source Tag .var).run distinct ≠ sumChoice.winner.term.run distinct :=
  fun h => nomatch congrArg Prod.fst h

private theorem forbidden : ¬ obligation allInputs Prod.fst (find (source Tag .var)) :=
  fun h => nomatch (firstCondition .var allInputs).mp h distinct True.intro rfl

theorem firstRejected :
    let choice := select allInputs Prod.fst (find (source Tag .var)) (some (.isFalse forbidden)) cost
    choice.winner.term = source Tag .var ∧ choice.position = .here :=
  ⟨rfl, rfl⟩

private def onRight (ρ : Env Structural [A, Tag, A]) := ρ.2.1 = Sum.inr () → ρ.1 = ρ.2.2.1

private def guarded (A : Ty Structural.Base) :=
  select onRight Prod.fst (find (source A .var))
    (some (.isTrue ((firstCondition .var onRight).mpr fun _ h => h))) cost

theorem guardedWins : (guarded A).winner.term = direct A .var := rfl

theorem leftUnrestricted (x y : Val Structural A) :
    (guarded A).winner.term.run ⟨x, Sum.inl (), y, ⟨⟩⟩ = (x, y) := rfl

theorem guardedResult (ρ : Env Structural [A, Tag, A]) (h : onRight ρ) :
    ((source A .var).run ρ).1 = ((guarded A).winner.term.run ρ).1 :=
  (guarded A).winner.correct ⟨ρ, h⟩

private theorem unreachable :
    obligation allInputs Prod.fst (find (source A Hole.alwaysLeft)) := by
  apply (firstCondition Hole.alwaysLeft allInputs).mpr
  intro ρ _ h
  cases ρ with
  | mk x rest =>
    cases rest with
    | mk tag tail => cases tag <;> exact nomatch h

theorem unreachableWins :
    let choice := select allInputs Prod.fst (find (source A Hole.alwaysLeft))
      (some (.isTrue unreachable)) cost
    choice.winner.term = direct A Hole.alwaysLeft := rfl

theorem tieKeepsSource :
    (select allInputs Hole.sum (find (source Tag .var))
      (some (.isTrue sumOK)) (fun _ => 0)).winner.term = source Tag .var := rfl

theorem unknownKeepsSource :
    (select allInputs Prod.fst (find (source A .var)) none cost).winner.term = source A .var := rfl

/-- The terminal consumer exchanges its bound fields. The producer already
exchanges the two free inputs, and that independent choice must survive. -/
theorem keepProducerOrder :
    let d := branch .var (program (second Tag) (second Tag))
    let s := find d
    let ok := bySymmetry allInputs Hole.sum (fun _ => Nat.add_comm _ _) s
    (select allInputs Hole.sum s (some (.isTrue ok)) cost).winner.term =
      branch .var (send (second Tag)) := rfl

theorem straightMiss :
    find (branch .var (program (first A) (first A))) = none := rfl

/-- A right input with unequal fields distinguishes the unguarded replacement. -/
theorem firstDifferent :
    ¬ Contextual.Equivalent (tests allInputs Prod.fst) (source Tag .var) (direct Tag .var) :=
  fun h => forbidden (((find (source Tag .var)).get (found .var)).necessary allInputs Prod.fst h)

/-- The admission carries a numeric receipt. The result must retain that
receipt as well as the entire input pair in its original order. -/
private def contract (A : Ty Structural.Base) : Container.DepPoly (interaction Structural (Pair A) [A, Tag, A]) where
  Pre ρ := Nat × PLift (onRight ρ)
  Post ρ h out := (n : Nat) × PLift (n = h.1 ∧ out = (ρ.1, ρ.2.2.1))

private def initial (A : Ty Structural.Base) : Container.Evidence (contract A) (source A .var).run := by
  intro ρ h
  refine ⟨h.1, ⟨rfl, ?_⟩⟩
  obtain ⟨x, tag, y, _⟩ := ρ
  cases tag with
  | inl => rfl
  | inr =>
    have eq : x = y := h.2.down rfl
    exact Prod.ext eq.symm eq

/-- The computed winner has the refilled proof. The sum certificate
alone cannot support this transfer. -/
def selectedEvidence (A : Ty Structural.Base) :
    Container.Evidence (contract A) (guarded A).winner.term.run :=
  let s := (find (source A .var)).get (found .var)
  let firstOK := s.necessary onRight Prod.fst (guarded A).winner.correct
  s.refill (contract A)
    (fun ρ ⟨pre⟩ => s.samePair onRight firstOK ρ pre.2.down) (initial A)

theorem receipt (ρ : Env Structural [A, Tag, A]) (h : onRight ρ) (n : Nat) :
    (selectedEvidence A ρ ⟨n, ⟨h⟩⟩).1 = n :=
  (selectedEvidence A ρ ⟨n, ⟨h⟩⟩).2.down.1

/-- Exchange in the inner right arm is reached only on two delivered right tags. -/
private def nested (A : Ty Structural.Base) : Command Structural .pure [Pair A] [Tag, A, Tag, A] :=
  .cut .var (.left (.right (.right (.right .nil))))
    (.caseSum (.drop (direct A .var)) (.drop (source A .var)))

theorem nestedCondition (admit : Env Structural [Tag, A, Tag, A] → Prop) :
    obligation admit Prod.fst (find (nested A)) ↔
      ∀ ρ, admit ρ → ρ.1 = Sum.inr () → ρ.2.2.1 = Sum.inr () → ρ.2.1 = ρ.2.2.2.1 := by
  change (∀ ρ, admit ρ → ∀ xy : Val Structural (Pair A),
    ρ.1 = Sum.inr () ∧ ρ.2.2.1 = Sum.inr () ∧ (ρ.2.1, ρ.2.2.2.1) = xy → xy.2 = xy.1) ↔ _
  constructor
  · exact fun h ρ ok x y => (h ρ ok _ ⟨x, y, rfl⟩).symm
  · rintro h ρ ok xy ⟨x, y, rfl⟩
    exact (h ρ ok x y).symm

end Sonatina.Checks.Rewrite
