import Sonatina.Analysis.Exchange
import Sonatina.Checks.Hole

/-! Exercise the pass on IR built independently of its matcher. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Rewrite

open Prelude Sonatina.Sequent Sonatina.Sequent.Exchange
open Sonatina.Checks.Exchange
open Structural

variable {A : Ty Structural.Base}

/-- Place the tag between the two fields. The result can have the same
type in all three positions, so only the cut witness identifies the tag. -/
private def branch (p : Producer Structural Tag [Tag]) (right : Command Structural [Pair A] [A, A]) :
    Command Structural [Pair A] [A, Tag, A] :=
  .cut p (.right (.left (.right .nil)))
    (.caseSum (.drop (send (first A))) (.diag _) (.drop right))

def source (A : Ty Structural.Base) (p : Producer Structural Tag [Tag]) :=
  branch p (program (first A) (second A))

private def direct (A : Ty Structural.Base) (p : Producer Structural Tag [Tag]) :=
  branch p (send (first A))

private def allInputs (_ : Env valBase [A, Tag, A]) := True

-- Price the remaining tensor elimination in the right arm.
set_option backward.match.sparseCases false in
private def cost : Command Structural [Pair A] [A, Tag, A] → Nat
  | .cut _ _ (.caseSum _ _ (.drop (.cut _ _ (.split _))))
  | .join _ _ (.caseSum _ _ (.drop (.cut _ _ (.split _)))) => 1
  | _ => 0

theorem found (p : Producer Structural Tag [Tag]) : (find (V := valBase) (source A p)).isSome = true := rfl

/-- Reduction of the generated condition for an arbitrary producer and
field type. The input tag matters only through the producer's result. -/
theorem firstCondition (p : Producer Structural Tag [Tag]) (admit : Env valBase [A, Tag, A] → Prop) :
    obligation valBase pureOp noEff admit Prod.fst (find (source A p)) ↔
      ∀ ρ, admit ρ → p.evalVal valBase pureOp ⟨ρ.2.1, ⟨⟩⟩ = Sum.inr () → ρ.1 = ρ.2.2.1 := by
  change (∀ ρ, admit ρ → ∀ xy : Val valBase (Pair A),
    p.evalVal valBase pureOp ⟨ρ.2.1, ⟨⟩⟩ = Sum.inr () ∧ (ρ.1, ρ.2.2.1) = xy → xy.2 = xy.1) ↔ _
  constructor
  · exact fun h ρ a tag => (h ρ a _ ⟨tag, rfl⟩).symm
  · intro h ρ a xy hit
    obtain ⟨tag, rfl⟩ := hit
    exact (h ρ a tag).symm

private theorem sumOK : obligation valBase pureOp noEff allInputs Hole.sum (find (source Tag .var)) :=
  bySymmetry valBase pureOp noEff allInputs Hole.sum (fun _ => Nat.add_comm _ _) (find (source Tag .var))

private def sumChoice :=
  select valBase pureOp noEff allInputs Hole.sum (find (source Tag .var)) (some (.isTrue sumOK)) cost

theorem sumWins :
    sumChoice.winner.term = direct Tag .var ∧ sumChoice.position = .there .here := ⟨rfl, rfl⟩

/-- The selected term preserves the sum even where the full answers differ. -/
theorem sumResult (ρ : Env valBase [Tag, Tag, Tag]) :
    Hole.sum (Structural.run (source Tag .var) ρ) = Hole.sum (Structural.run sumChoice.winner.term ρ) :=
  sumChoice.winner.correct ⟨ρ, True.intro⟩

private def distinct : Env valBase [Tag, Tag, Tag] := ⟨Sum.inl (), Sum.inr (), Sum.inr (), ⟨⟩⟩

theorem differentAnswers :
    Structural.run (source Tag .var) distinct ≠ Structural.run sumChoice.winner.term distinct :=
  fun h => nomatch congrArg Prod.fst h

private theorem forbidden : ¬ obligation valBase pureOp noEff allInputs Prod.fst (find (source Tag .var)) :=
  fun h => nomatch (firstCondition .var allInputs).mp h distinct True.intro rfl

theorem firstRejected :
    let choice := select valBase pureOp noEff allInputs Prod.fst (find (source Tag .var))
      (some (.isFalse forbidden)) cost
    choice.winner.term = source Tag .var ∧ choice.position = .here :=
  ⟨rfl, rfl⟩

private def onRight (ρ : Env valBase [A, Tag, A]) := ρ.2.1 = Sum.inr () → ρ.1 = ρ.2.2.1

private def guarded (A : Ty Structural.Base) :=
  select valBase pureOp noEff onRight Prod.fst (find (source A .var))
    (some (.isTrue ((firstCondition .var onRight).mpr fun _ h => h))) cost

theorem guardedWins : (guarded A).winner.term = direct A .var := rfl

theorem leftUnrestricted (x y : Val valBase A) :
    Structural.run (guarded A).winner.term ⟨x, Sum.inl (), y, ⟨⟩⟩ = (x, y) := rfl

theorem guardedResult (ρ : Env valBase [A, Tag, A]) (h : onRight ρ) :
    (Structural.run (source A .var) ρ).1 = (Structural.run (guarded A).winner.term ρ).1 :=
  (guarded A).winner.correct ⟨ρ, h⟩

/-- The tag command can jump to the case or bypass the case entirely.
Only a jump to the handler carrying a right tag reaches the exchange. -/
private def joined (p : Command Structural [Tag, Pair A] [Tag]) (right : Command Structural [Pair A] [A, A]) :
    Command Structural [Pair A] [A, Tag, A] :=
  .join p (.right (.left (.right .nil)))
    (.caseSum (.drop (send (first A))) (.diag _) (.drop right))

theorem joinedCondition (p : Command Structural [Tag, Pair A] [Tag]) (admit : Env valBase [A, Tag, A] → Prop) :
    obligation valBase pureOp noEff admit Prod.fst (find (joined p (program (first A) (second A)))) ↔
      ∀ ρ, admit ρ → p.runPure valBase pureOp (p.pureOf noEff) ⟨ρ.2.1, ⟨⟩⟩ = Sum.inl (.inr ()) →
        ρ.1 = ρ.2.2.1 := by
  change (∀ ρ, admit ρ → ∀ xy : Val valBase (Pair A),
    p.runPure valBase pureOp (p.pureOf noEff) ⟨ρ.2.1, ⟨⟩⟩ = Sum.inl (.inr ()) ∧
      (ρ.1, ρ.2.2.1) = xy → xy.2 = xy.1) ↔ _
  constructor
  · exact fun h ρ a tag => (h ρ a _ ⟨tag, rfl⟩).symm
  · rintro h ρ a xy ⟨tag, rfl⟩
    exact (h ρ a tag).symm

private def unreachableSource (A : Ty Structural.Base) :=
  joined Hole.alwaysLeft (program (first A) (second A))

private theorem unreachable :
    obligation valBase pureOp noEff allInputs Prod.fst (find (unreachableSource A)) := by
  apply (joinedCondition Hole.alwaysLeft allInputs).mpr
  intro ρ _ h
  cases tag : ρ.2.1 <;> rw [tag] at h <;> exact nomatch h

theorem unreachableWins :
    let choice := select valBase pureOp noEff allInputs Prod.fst (find (unreachableSource A))
      (some (.isTrue unreachable)) cost
    choice.winner.term = joined Hole.alwaysLeft (send (first A)) := rfl

theorem tieKeepsSource :
    (select valBase pureOp noEff allInputs Hole.sum (find (source Tag .var))
      (some (.isTrue sumOK)) (fun _ => 0)).winner.term = source Tag .var := rfl

theorem unknownKeepsSource :
    (select valBase pureOp noEff allInputs Prod.fst (find (source A .var)) none cost).winner.term = source A .var := rfl

/-- The terminal consumer exchanges its bound fields. The producer already
exchanges the two free inputs, and that independent choice must survive. -/
theorem keepProducerOrder :
    let d := branch .var (program (second Tag) (second Tag))
    let s := find d
    let ok := bySymmetry valBase pureOp noEff allInputs Hole.sum (fun _ => Nat.add_comm _ _) s
    (select valBase pureOp noEff allInputs Hole.sum s (some (.isTrue ok)) cost).winner.term =
      branch .var (send (second Tag)) := rfl

theorem straightMiss :
    find (V := valBase) (branch .var (program (first A) (first A))) = none := rfl

/-- A right input with unequal fields distinguishes the unguarded replacement. -/
theorem firstDifferent :
    ¬ Contextual.Equivalent (tests valBase pureOp noEff allInputs Prod.fst) (source Tag .var) (direct Tag .var) := by
  intro h
  let s := (find (V := valBase) (source Tag .var)).get (found .var)
  have ok := s.necessary valBase pureOp noEff allInputs Prod.fst h
  exact forbidden ok

/-- The admission carries a numeric receipt. The result must retain that
receipt as well as the entire input pair in its original order. -/
private def contract (A : Ty Structural.Base) : Container.DepPoly (interaction valBase [Pair A] [A, Tag, A]) where
  Pre ρ := Nat × PLift (onRight ρ)
  Post ρ h out := (n : Nat) × PLift (n = h.1 ∧ out = Sum.inl (ρ.1, ρ.2.2.1))

private def initial (A : Ty Structural.Base) : Container.Evidence (contract A)
    ((source A .var).runPure (L := Structural) valBase pureOp ((source A .var).pureOf noEff)) := by
  intro ρ h
  refine ⟨h.1, ⟨rfl, ?_⟩⟩
  obtain ⟨x, tag, y, _⟩ := ρ
  cases tag with
  | inl => rfl
  | inr =>
    have eq : x = y := h.2.down rfl
    exact congrArg Sum.inl (Prod.ext eq.symm eq)

/-- The computed winner has the refilled proof. The sum certificate
alone cannot support this transfer. -/
def selectedEvidence (A : Ty Structural.Base) :
    Container.Evidence (contract A) ((guarded A).winner.term.runPure (L := Structural) valBase pureOp
      ((guarded A).winner.term.pureOf noEff)) :=
  let s := (find (source A .var)).get (found .var)
  let firstOK := s.necessary valBase pureOp noEff onRight Prod.fst (guarded A).winner.correct
  s.refill (L := Structural) valBase pureOp noEff (contract A)
    (fun ρ ⟨pre⟩ => s.samePair valBase pureOp noEff onRight firstOK ρ pre.2.down) (initial A)

theorem receipt (ρ : Env valBase [A, Tag, A]) (h : onRight ρ) (n : Nat) :
    (selectedEvidence A ρ ⟨n, ⟨h⟩⟩).1 = n :=
  (selectedEvidence A ρ ⟨n, ⟨h⟩⟩).2.down.1

/-- Exchange in the inner right arm is reached only on two delivered right tags. -/
private def nested (A : Ty Structural.Base) : Command Structural [Pair A] [Tag, A, Tag, A] :=
  .cut .var (.left (.right (.right (.right .nil))))
    (.caseSum (.drop (direct A .var)) (.diag _) (.drop (source A .var)))

theorem nestedCondition (admit : Env valBase [Tag, A, Tag, A] → Prop) :
    obligation valBase pureOp noEff admit Prod.fst (find (nested A)) ↔
      ∀ ρ, admit ρ → ρ.1 = Sum.inr () → ρ.2.2.1 = Sum.inr () → ρ.2.1 = ρ.2.2.2.1 := by
  change (∀ ρ, admit ρ → ∀ xy : Val valBase (Pair A),
    ρ.1 = Sum.inr () ∧ ρ.2.2.1 = Sum.inr () ∧ (ρ.2.1, ρ.2.2.2.1) = xy → xy.2 = xy.1) ↔ _
  constructor
  · exact fun h ρ ok x y => (h ρ ok _ ⟨x, y, rfl⟩).symm
  · rintro h ρ ok xy ⟨x, y, rfl⟩
    exact (h ρ ok x y).symm

end Sonatina.Checks.Rewrite
