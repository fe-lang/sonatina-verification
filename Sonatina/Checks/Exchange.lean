import Sonatina.Analysis.Exchange
import Sonatina.Checks.Hole
import Sonatina.Dialects.KVStorage
import Sonatina.Dialects.Abort
import Sonatina.Dialects.Compose
import Sonatina.Sequent.Fuel

/-! Exercise the pass on IR built independently of its matcher. -/

set_option autoImplicit false
namespace Sonatina.Checks.Rewrite

open Prelude Sonatina.Sequent Sonatina.Sequent.Exchange
open Sonatina.Checks.Exchange
open Structural

variable {A : Ty Structural.Base}

private def answer (d : Acyclic Structural [A, Tag, A] [Pair A]) :=
  Structural.run d.val d.property

/-- Place the tag between the two fields. The result can have the same
type in all three positions, so only the cut witness identifies the tag. -/
private def branch (p : Producer Structural Tag [Tag]) (right : Command Structural [A, A] [Pair A])
    (ha : right.isAcyclic) : Acyclic Structural [A, Tag, A] [Pair A] :=
  ⟨.cut p (.right (.left (.right .nil)))
    (.caseSum (.drop (send (first A))) (.diag _) (.both .nil) (.drop right)), trivial, ha⟩

def source (A : Ty Structural.Base) (p : Producer Structural Tag [Tag]) :=
  branch p (program (first A) (second A)) trivial

private def direct (A : Ty Structural.Base) (p : Producer Structural Tag [Tag]) :=
  branch p (send (first A)) trivial

private def allInputs (_ : Env valBase [A, Tag, A]) := True

-- Price the remaining tensor elimination in the right arm.
set_option backward.match.sparseCases false in
private def cost (d : Acyclic Structural [A, Tag, A] [Pair A]) : Nat :=
  match d.val with
  | .cut _ _ (.caseSum _ _ _ (.drop (.cut _ _ (.splitBoth _))))
  | .join _ _ _ (.caseSum _ _ _ (.drop (.cut _ _ (.splitBoth _)))) => 1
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
    Hole.sum (answer (source Tag .var) ρ) = Hole.sum (answer sumChoice.winner.term ρ) :=
  sumChoice.winner.correct ⟨ρ, True.intro⟩

private def distinct : Env valBase [Tag, Tag, Tag] := ⟨Sum.inl (), Sum.inr (), Sum.inr (), ⟨⟩⟩

theorem differentAnswers :
    answer (source Tag .var) distinct ≠ answer sumChoice.winner.term distinct :=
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
    answer (guarded A).winner.term ⟨x, Sum.inl (), y, ⟨⟩⟩ = (x, y) := rfl

theorem guardedResult (ρ : Env valBase [A, Tag, A]) (h : onRight ρ) :
    (answer (source A .var) ρ).1 = (answer (guarded A).winner.term ρ).1 :=
  (guarded A).winner.correct ⟨ρ, h⟩

/-- The tag command can jump to the case or bypass the case entirely.
Only a jump to the handler carrying a right tag reaches the exchange. -/
private def joined {Δ} (v : Binding.Cover Δ [Pair A] [Pair A])
    (p : Command Structural [Tag] (Tag :: Δ)) (hp : p.isAcyclic)
    (right : Command Structural [A, A] [Pair A]) (hr : right.isAcyclic) :
    Acyclic Structural [A, Tag, A] [Pair A] :=
  ⟨.join p (.right (.left (.right .nil))) v
    (.caseSum (.drop (send (first A))) (.diag _) (.both .nil) (.drop right)), hp, trivial, hr⟩

theorem joinedCondition {Δ} (v : Binding.Cover Δ [Pair A] [Pair A])
    (p : Command Structural [Tag] (Tag :: Δ)) (hp : p.isAcyclic)
    (admit : Env valBase [A, Tag, A] → Prop) :
    obligation valBase pureOp noEff admit Prod.fst (find (joined v p hp (program (first A) (second A)) trivial)) ↔
      ∀ ρ, admit ρ → p.runPureIn valBase pureOp (.keep (v.thinLeft.comp (.id _))) (p.straightOf noEff hp) ⟨ρ.2.1, ⟨⟩⟩ = Sum.inl (.inr ()) →
        ρ.1 = ρ.2.2.1 := by
  suffices aux : (∀ ρ, admit ρ → ∀ xy : Val valBase (Pair A),
    p.runPureIn valBase pureOp (.keep (v.thinLeft.comp (.id _))) (p.straightOf noEff hp) ⟨ρ.2.1, ⟨⟩⟩ = Sum.inl (.inr ()) ∧
      (ρ.1, ρ.2.2.1) = xy → xy.2 = xy.1) ↔
      ∀ ρ, admit ρ → p.runPureIn valBase pureOp (.keep (v.thinLeft.comp (.id _)))
        (p.straightOf noEff hp) ⟨ρ.2.1, ⟨⟩⟩ = Sum.inl (.inr ()) → ρ.1 = ρ.2.2.1 by
    cases v <;> rename_i w <;> cases w <;> exact aux
  constructor
  · exact fun h ρ a tag => (h ρ a _ ⟨tag, rfl⟩).symm
  · rintro h ρ a xy ⟨tag, rfl⟩
    exact (h ρ a tag).symm

private def unreachableSource (A : Ty Structural.Base) :=
  joined (.right .nil) Hole.alwaysLeft ⟨trivial, trivial⟩ (program (first A) (second A)) trivial

private theorem unreachable :
    obligation valBase pureOp noEff allInputs Prod.fst (find (unreachableSource A)) := by
  apply (joinedCondition (A := A) (.right .nil) Hole.alwaysLeft ⟨trivial, trivial⟩ allInputs).mpr
  intro ρ _ h
  cases tag : ρ.2.1 <;> rw [tag] at h <;> exact nomatch h

theorem unreachableWins :
    let choice := select valBase pureOp noEff allInputs Prod.fst (find (unreachableSource A))
      (some (.isTrue unreachable)) cost
    choice.winner.term = joined (.right .nil) Hole.alwaysLeft ⟨trivial, trivial⟩ (send (first A)) trivial := rfl

theorem tieKeepsSource :
    (select valBase pureOp noEff allInputs Hole.sum (find (source Tag .var))
      (some (.isTrue sumOK)) (fun _ => 0)).winner.term = source Tag .var := rfl

theorem unknownKeepsSource :
    (select valBase pureOp noEff allInputs Prod.fst (find (source A .var)) none cost).winner.term = source A .var := rfl

/-- The terminal consumer exchanges its bound fields. The producer already
exchanges the two free inputs, and that independent choice must survive. -/
theorem keepProducerOrder :
    let d := branch .var (program (second Tag) (second Tag)) trivial
    let s := find d
    let ok := bySymmetry valBase pureOp noEff allInputs Hole.sum (fun _ => Nat.add_comm _ _) s
    (select valBase pureOp noEff allInputs Hole.sum s (some (.isTrue ok)) cost).winner.term =
      branch .var (send (second Tag)) trivial := rfl

theorem straightMiss :
    find (V := valBase) (branch .var (program (first A) (first A)) trivial) = none := rfl

/-- A right input with unequal fields distinguishes the unguarded replacement. -/
theorem firstDifferent :
    ¬ Contextual.Equivalent (tests valBase pureOp noEff allInputs Prod.fst) (source Tag .var) (direct Tag .var) := by
  intro h
  let s := (find (V := valBase) (source Tag .var)).get (found .var)
  have ok := s.necessary valBase pureOp noEff allInputs Prod.fst h
  exact forbidden ok

/-- The admission carries a numeric receipt. The result must retain that
receipt as well as the entire input pair in its original order. -/
private def contract (A : Ty Structural.Base) : Container.DepPoly (interaction valBase [A, Tag, A] [Pair A]) where
  Pre ρ := Nat × PLift (onRight ρ)
  Post ρ h out := (n : Nat) × PLift (n = h.1 ∧ out = Sum.inl (ρ.1, ρ.2.2.1))

private def initial (A : Ty Structural.Base) : Container.Evidence (contract A)
    ((source A .var).val.runPure (L := Structural) valBase pureOp ⟨trivial, trivial⟩) := by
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
    Container.Evidence (contract A) ((guarded A).winner.term.val.runPure (L := Structural) valBase pureOp
      ⟨trivial, trivial⟩) :=
  let s := (find (source A .var)).get (found .var)
  let firstOK := s.necessary valBase pureOp noEff onRight Prod.fst (guarded A).winner.correct
  s.refill (L := Structural) valBase pureOp noEff (contract A)
    (fun ρ ⟨pre⟩ => s.samePair valBase pureOp noEff onRight firstOK ρ pre.2.down) (initial A)

theorem receipt (ρ : Env valBase [A, Tag, A]) (h : onRight ρ) (n : Nat) :
    (selectedEvidence A ρ ⟨n, ⟨h⟩⟩).1 = n :=
  (selectedEvidence A ρ ⟨n, ⟨h⟩⟩).2.down.1

/-- Exchange in the inner right arm is reached only on two delivered right tags. -/
private def nested (A : Ty Structural.Base) : Acyclic Structural [Tag, A, Tag, A] [Pair A] :=
  ⟨.cut .var (.left (.right (.right (.right .nil))))
    (.caseSum (.drop (direct A .var).val) (.diag _) (.both .nil) (.drop (source A .var).val)),
    (direct A .var).property, (source A .var).property⟩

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

namespace Sonatina.Checks.Exchange.Effect

open Prelude Prelude.Container Sonatina.Sequent Sonatina.Sequent.Exchange Sonatina.Contextual

private abbrev L := Sig.sum (fun _ _ => Empty) (KVStorage false true) (fun _ _ => Empty) Abort
private abbrev V : Bool → Type := fun _ => Bool
private abbrev W : Ty L.Base := .base true
private abbrev T := Command L [.base false, W] [Pair W]
private abbrev Stop := Unit ⊕ Unit

private def ops : PureOp L V :=
  PureOp.sum (P₁ := (Abort.sig Bool).Pure) (P₂ := (Abort.sig Bool).Pure) (fun op => nomatch op) (fun op => nomatch op)

private def machine : Machine (Eff L.Base L.Eff V) (Heap Bool Bool) Stop :=
  Sig.sumMachine ((KVStorage.machine id id).mapStop Sum.inl) (Abort.machine (.inr ()))

private def afterLoad (k : Consumer L (Pair W) [] [Pair W]) : T :=
  .perform (.inl .load) .var (.left (.right .nil))
    (.muTilde (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) k))

/-- The first key returns (false,true) before the exchange. The other key
faults before entering the hole. Observe both paths, including the stop. -/
private def observe (f : Bool × Bool → Bool) (key : Bool) (d : T) : Option (Stop ⊕ Bool) :=
  match d.eval (ElgotModel.fuel machine ops) (key, true, ⟨⟩) (PMap.single false false) 0 with
  | none => none
  | some (.inl stop) => some (.inl stop)
  | some (.inr (y, _)) => some (.inr (f (ExitVal.get y)))

private def check (f : Bool × Bool → Bool) (x y : T) :
    Option (Decidable (Equivalent (Tests.ofEq Bool (observe f)) x y)) :=
  some (show Decidable (∀ b : Bool, observe f b x = observe f b y) from inferInstance)

private def edits (f : Bool × Bool → Bool) :=
  discover (.ofEq Bool (observe f)) (check f) (afterLoad (swap W))

/-- Forwarding preserves disjunction and the enclosing load. -/
theorem symmetric :
    (edits (fun p => p.1 || p.2)).map Candidate.term = [afterLoad .covar] := (rfl)

theorem asymmetric : (edits Prod.fst).length = 0 := by decide +kernel

theorem unknown :
    (discover (.ofEq Bool (observe (fun p => p.1 || p.2))) (fun _ _ => none)
      (afterLoad (swap W))).length = 0 := by decide +kernel

end Sonatina.Checks.Exchange.Effect
