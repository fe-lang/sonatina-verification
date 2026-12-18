import Sonatina.Sequent
import Sonatina.Sequent.Fuel

/-!
# Finite, aborting and divergent executions of loops with and without captures
-/

set_option autoImplicit false
namespace Sonatina.Checks.Iteration
open Prelude Sonatina.Sequent Sonatina.Binding

abbrev Word : Ty Unit := .base ()
abbrev State : Ty Unit := .tensor Word Word

inductive Arithmetic : Ty Unit → Ty Unit → Type where
  | zero : Arithmetic .one Word
  | test : Arithmetic Word (.sum .one .one)
  | dec : Arithmetic Word Word
  | add : Arithmetic State Word
  | checkedAdd : Arithmetic State (.sum Word .one)

inductive Abort : Ty Unit → Ty Unit → Type where
  | revert : Abort .one .zero

abbrev L : Sig := ⟨Unit, Arithmetic, Abort⟩
abbrev V (_ : Unit) := Nat

def ops : PureOp L V
  | _, _, .zero, _ => (0 : Nat)
  | _, _, .test, n => if Nat.beq n 0 then .inl () else .inr ()
  | _, _, .dec, n => Nat.pred n
  | _, _, .add, p => Nat.mod (Nat.add p.1 p.2) (2 ^ 256)
  | _, _, .checkedAdd, p =>
    let t := Nat.add p.1 p.2
    if t < 2 ^ 256 then .inl t else .inr ()

def machine : Container.Machine (Eff L.Base L.Eff V) Unit Unit := fun _ => .inl ()

private def start : Producer L State [Word] :=
  .pair .var (.left .nil) (.prim .zero .unit)

private def operands : Producer L State [Word, Word] :=
  .pair .var (.left (.right .nil)) .var

/-- The zero branch returns the accumulated sum. The other arm receives
both state fields, including the counter used by the test. -/
private def step (more : Command L [Word, Word] [State]) :
    Consumer L State [] [State, Word] :=
  .splitBoth (.cut (.prim .test .var) (.both (.right .nil))
    (.caseSum (.drop (.cut .var (.left .nil) .covar)) (.right (.both .nil))
      (.right (.left .nil)) (.drop more)))

private def addStep := step
  (.cut (.pair (.prim .dec .var) (.both (.right .nil)) (.prim .add operands))
    (.left (.left .nil)) .covar)

/-- Checked addition returns a sum. Its overflow arm aborts before
producing a successor state. -/
private def guardedStep := step
  (.cut (.prim .checkedAdd operands) (.both (.left .nil))
    (.caseSum
      (.muTilde (.cut (.pair (.prim .dec .var) (.right (.left .nil)) .var)
        (.left (.left .nil)) .covar))
      (.left .nil) (.left .nil)
      (.drop (.perform .revert .unit .nil .absurd))))

def triangle : Command L [Word] [Word] := .cut start (.left .nil) addStep.loop
def guarded : Command L [Word] [Word] := .cut start (.left .nil) guardedStep.loop

private def classify (d : Command L [Word] [Word]) :=
  (@decide _ d.decidePure, @decide _ d.decideAcyclic)

theorem pureLoop : classify triangle = (true, false) := rfl
theorem guardedLoop : classify guarded = (false, false) := rfl

private def run (d : Command L [Word] [Word]) (n fuel : Nat) :
    Option (Unit ⊕ ((Nat ⊕ PEmpty) × Unit)) :=
  d.eval (ElgotModel.fuel machine ops) ⟨n, ⟨⟩⟩ () fuel

theorem zero : run guarded 0 1 = some (.inr (.inl 0, ())) := rfl
theorem three : run guarded 3 4 = some (.inr (.inl 6, ())) := rfl
theorem five : run guarded 5 6 = some (.inr (.inl 15, ())) := rfl
theorem pureFive : run triangle 5 6 = some (.inr (.inl 15, ())) := rfl

/-- The first addition succeeds, then the second overflows. -/
theorem overflow : run guarded (2 ^ 255 + 1) 2 = some (.inl ()) := rfl
theorem beforeOverflow : run guarded (2 ^ 255 + 1) 1 = none := rfl

def peeled : Command L [Word] [Word] :=
  .join (.cut start (.left .nil) guardedStep) (.left .nil) (.both .nil)
    guardedStep.loop

def unrolled : Command L [Word] [Word] := .cut start (.left .nil) guardedStep.twice.loop

theorem unfolding (n : Nat) :
    Fuel.Agree (guarded.eval (ElgotModel.fuel machine ops) ⟨n, ⟨⟩⟩)
      (peeled.eval (ElgotModel.fuel machine ops) ⟨n, ⟨⟩⟩) :=
  Consumer.loopUnfold (LawfulElgotModel.fuel machine ops) guardedStep ⟨⟩ (n,(0 : Nat))

theorem unrolling (n : Nat) :
    Relational.Agree (guarded.eval (ElgotModel.rel machine ops) ⟨n, ⟨⟩⟩)
      (unrolled.eval (ElgotModel.rel machine ops) ⟨n, ⟨⟩⟩) :=
  Command.loopUnroll2 (LawfulElgotModel.rel machine ops) start (.left .nil) guardedStep ⟨n, ⟨⟩⟩

/-- Unrolling preserves outcomes while changing the sufficient budget. -/
theorem fewerSteps :
    run guarded 5 3 = none ∧ run unrolled 5 3 = some (.inr (.inl 15, ())) :=
  ⟨rfl, rfl⟩

def forever : Command L [Word] [] := .cut .var (.left .nil) (.loop .covar)

theorem diverges {Δ : Ctx L.Base} (j : Thin [] Δ) (input fuel : Nat) :
    forever.evalIn (ElgotModel.fuel machine ops) j ⟨input, ⟨⟩⟩ () fuel = none := by
  induction fuel with
  | zero => rfl
  | succ _ ih => exact ih

theorem noOutcome {Δ : Ctx L.Base} (j : Thin [] Δ) (input : Nat)
    (out : Relational.Out Unit Unit (ExitVal V Δ)) :
    ¬ Nonempty (forever.evalIn (ElgotModel.rel machine ops) j ⟨input, ⟨⟩⟩ () out) := by
  intro done
  obtain ⟨n, h⟩ := (forever.relIffFuelIn machine ops j _ _ _).mp done
  cases (diverges j input n).symm.trans h

theorem distinct :
    ¬ Relational.Agree (guarded.eval (ElgotModel.rel machine ops) ⟨(5 : Nat), ⟨⟩⟩)
      (forever.evalIn (ElgotModel.rel machine ops) (.skip .nil) ⟨(5 : Nat), ⟨⟩⟩) := by
  intro eqv
  have h := (guarded.relIffFuel machine ops ⟨(5 : Nat), ⟨⟩⟩ () (.inr (.inl (15 : Nat), ()))).mpr
    ⟨6, five⟩
  exact noOutcome (.skip .nil) 5 _ ((eqv () _).mp h)

/-! ## Substitution, routing and the two equal-typed break exits -/

private def prepare : HSub L [Word] [Word] :=
  .ofCut (.prim .dec .var) (.left .nil)

/-- Decrement only the starting count. The body sees 4, 3, 2, 1 and 0. -/
theorem initializedOnce : run (hsubC triangle prepare).term 5 5 = some (.inr (.inl 10, ())) := rfl

private def redirect : Route L [Word] [Word] := .cons (.prim .dec .var) (.left .nil) .nil

/-- Adapt the sum once on the way out, leaving the back edge alone. -/
theorem routed :
    (triangle.route redirect).evalIn (ElgotModel.fuel machine ops) (.skip (x := Word) (.keep .nil)) ⟨(5 : Nat), ⟨⟩⟩ () 6 =
      some (.inr (.inr (.inl (14 : Nat)), ())) := rfl

private def finish : Consumer L Word [] [Word] :=
  .muTilde (.cut (.prim .dec .var) (.left .nil) .covar)

private def chooseBreak (flag : Bool) : Consumer L Word [] [Word,Word] :=
  let arm : Consumer L .one [Word] [Word] := .drop (.cut .var (.left .nil) .covar)
  .muTilde (.cut (if flag then .inl .unit else .inr .unit) (.right .nil)
    (.caseSum arm (.both .nil) (.left (.right .nil)) arm))

-- Re-enter the loop on a new state or dispatch the completed sum to one of
-- two equal-typed break exits. The loop itself does not choose that exit.
private def twoExits {Γ} (k : Consumer L State Γ [State,Word]) (flag : Bool) :
    Consumer L State Γ [State,Word,Word] :=
  .muTilde (.join (.cut .var (.left (.allRight Γ)) (k.route (.swapHead _ _ [])))
    (Cover.allRight _).flip (.left (.right (.right .nil))) (chooseBreak flag))

private def breaks := twoExits addStep

theorem pushHandler (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word])
    (r : Bool) :
    M.Rel ((Command.join (.cut start (.left .nil) (breaks r).loop) (.left .nil) (.both .nil) finish).eval M.toElgotModel ρ)
      ((Command.cut start (.left .nil) ((breaks r).onBreak .nil finish).loop).eval M.toElgotModel ρ) :=
  Consumer.loopJoin M (breaks r) .nil finish ⟨⟩ (start.eval M.toModel ρ)

/-- Only the first of two word exits invokes the decrement handler. -/
theorem handled :
    run (.cut start (.left .nil) ((breaks true).onBreak .nil finish).loop) 5 6 =
      some (.inr (.inl 14, ())) := rfl

theorem bypassed :
    run (.cut start (.left .nil) ((breaks false).onBreak .nil finish).loop) 5 6 =
      some (.inr (.inl 15, ())) := rfl

/-! ## Open loops and captured handlers -/

/-- Add the captured word at every step. Only the counter and accumulator
travel around the back edge. -/
private def accumulate : Consumer L State [Word] [State, Word] :=
  .splitBoth (.cut (.prim .test .var) (.both (.right (.right .nil)))
    (.caseSum (.drop (.cut .var (.left .nil) .covar)) (.right (.both (.right .nil)))
      (.right (.left .nil))
      (.drop (.cut (.pair (.prim .dec .var) (.left (.right (.right .nil))) (.prim .add operands))
        (.left (.left (.left .nil))) .covar))))

private def scale : Command L [Word, Word] [Word] :=
  .cut start (.right (.left .nil)) accumulate.loop

/-- The first input is invariant. Swapping the two equal-typed occurrences
would leave the result unchanged, but would exceed this step budget. -/
theorem captured :
    scale.eval (ElgotModel.fuel machine ops) ⟨(5 : Nat), (3 : Nat), ⟨⟩⟩ () 4 =
      some (.inr (.inl (15 : Nat), ())) := rfl

theorem sharedInput :
    run (.cut start (.both .nil) accumulate.loop) 5 6 = some (.inr (.inl 25, ())) ∧
    run (.cut start (.both .nil) accumulate.twice.loop) 5 3 = some (.inr (.inl 25, ())) :=
  ⟨rfl, rfl⟩

/-- The peeled step and residual loop share the original input. -/
theorem peelOpen (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel ((Command.cut start (.both .nil) accumulate.loop).eval M.toElgotModel ρ)
      ((Command.join (.cut start (.both .nil) accumulate) (.both .nil) (.both .nil)
        accumulate.loop).eval M.toElgotModel ρ) :=
  Consumer.loopUnfold M accumulate ρ (start.eval M.toModel ρ)

private def dec : Producer L Word [Word] := .prim .dec .var
private def recompute := (hsubC scale (.ofCut dec (.both .nil))).term
private def hoisted := Command.cut dec (.both .nil) (.muTilde scale)

/-- Compute `n-1` once, before the loop, instead of at each addition. -/
theorem hoist (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel (recompute.eval M.toElgotModel ρ) (hoisted.eval M.toElgotModel ρ) :=
  Consumer.loopHoist M dec (.left .nil) accumulate ρ (start.eval M.toModel ρ)

theorem hoistResult :
    run recompute 5 6 = some (.inr (.inl 20, ())) ∧
    run hoisted 5 6 = some (.inr (.inl 20, ())) :=
  ⟨rfl, rfl⟩

private def localBreak := twoExits accumulate true
private def addInput : Consumer L Word [Word] [Word] :=
  .muTilde (.cut (.prim .add operands) (.left (.left .nil)) .covar)

/-- Initializer, back-edge body and post-loop handler all use one occurrence. -/
theorem captureHandler (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel ((Command.join (.cut start (.both .nil) localBreak.loop) (.both .nil) (.both .nil) addInput).eval
        M.toElgotModel ρ)
      ((Command.cut start (.both .nil) (localBreak.onBreak (.both .nil) addInput).loop).eval
        M.toElgotModel ρ) :=
  Consumer.loopJoin M localBreak (.both .nil) addInput ρ (start.eval M.toModel ρ)

theorem captureHandlerResult :
    run (.cut start (.both .nil) (localBreak.onBreak (.both .nil) addInput).loop) 5 6 =
      some (.inr (.inl 30, ())) := rfl

/-! ## Uniformity removes a dead loop-carried word -/

private abbrev Wide := Ty.tensor State Word

private def wideStart : Producer L Wide [Word] :=
  .pair start (.both .nil) .var

private def widen : Route L [State, Word] [Wide, Word] :=
  .cons (.pair .var (.left .nil) (.prim .zero .unit)) (.left (.right .nil)) (.identity _)

private def wideStep : Consumer L Wide [] [Wide, Word] :=
  .splitFst (.cut .var (.left .nil) (addStep.route widen))

/-- The extra field starts at the input and is zeroed on each back edge.
Projecting it away preserves both the continuation and the returned sum. -/
theorem removeScratch (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel (triangle.eval M.toElgotModel ρ)
      ((Command.cut wideStart (.left .nil) wideStep.loop).eval M.toElgotModel ρ) := by
  refine Consumer.loopUniform M addStep wideStep (fun x => x.1) ⟨⟩ (wideStart.eval M.toModel ρ) ?_
  intro x
  apply M.symm
  refine M.trans (M.bindCongr (addStep.evalRoute M widen ⟨⟩ x.1) (fun _ => M.refl _))
    (M.trans (M.bindAssoc _ _ _) (M.trans (M.bindCongr (M.refl _) ?_) (M.bindRet _)))
  intro z
  refine M.trans (M.retBind _ _) ?_
  cases z with
  | inl _ => exact M.refl _
  | inr z =>
    cases z with
    | inl _ => exact M.refl _
    | inr z => exact PEmpty.elim z

end Sonatina.Checks.Iteration
