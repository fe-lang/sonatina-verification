import Sonatina.Sequent
import Sonatina.Sequent.Fuel

/-!
# Finite, aborting and divergent executions of loops with and without captures
-/

set_option autoImplicit false
set_option genInjectivity false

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

def machine : Container.Machine (Eff L V) Unit Unit := fun _ => .inl ()

private def start : Producer L State [Word] :=
  .pair .var (.left .nil) (.prim .zero .unit)

private def operands : Producer L State [Word, Word] :=
  .pair .var (.left (.right .nil)) .var

/-- The zero branch returns the accumulated sum. The other arm receives
both state fields, including the counter used by the test. -/
private def step (more : Command L [State, Word] [Word, Word]) :
    Consumer L State [State, Word] [] :=
  .split (.cut (.prim .test .var) (.both (.right .nil))
    (.caseSum (.drop (.cut .var (.left .nil) (.covar (.there .here))))
      (.right (.both .nil)) (.drop more)))

private def addStep := step
  (.cut (.pair (.prim .dec .var) (.both (.right .nil)) (.prim .add operands))
    (.left (.left .nil)) (.covar .here))

/-- Checked addition returns a sum. Its overflow arm aborts before
producing a successor state. -/
private def guardedStep := step
  (.cut (.prim .checkedAdd operands) (.both (.left .nil))
    (.caseSum
      (.muTilde (.cut (.pair (.prim .dec .var) (.right (.left .nil)) .var)
        (.left (.left .nil)) (.covar .here)))
      (.left .nil)
      (.drop (.perform .revert .unit .nil .absurd))))

def triangle : Command L [Word] [Word] := .loop start (.left .nil) addStep
def guarded : Command L [Word] [Word] := .loop start (.left .nil) guardedStep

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
  .join (.cut start (.left .nil) guardedStep) (.left .nil)
    (.muTilde (.loop .var (.left .nil) guardedStep))

def unrolled : Command L [Word] [Word] := .loop start (.left .nil) guardedStep.twice

theorem unfolding (n : Nat) :
    Fuel.Agree (guarded.eval (ElgotModel.fuel machine ops) ⟨n, ⟨⟩⟩)
      (peeled.eval (ElgotModel.fuel machine ops) ⟨n, ⟨⟩⟩) :=
  Command.loopUnfold (LawfulElgotModel.fuel machine ops) start (.left .nil) guardedStep ⟨n, ⟨⟩⟩

theorem unrolling (n : Nat) :
    Relational.Agree (guarded.eval (ElgotModel.rel machine ops) ⟨n, ⟨⟩⟩)
      (unrolled.eval (ElgotModel.rel machine ops) ⟨n, ⟨⟩⟩) :=
  Command.loopUnroll2 (LawfulElgotModel.rel machine ops) start (.left .nil) guardedStep ⟨n, ⟨⟩⟩

/-- Unrolling preserves outcomes while changing the sufficient budget. -/
theorem fewerSteps :
    run guarded 5 3 = none ∧ run unrolled 5 3 = some (.inr (.inl 15, ())) :=
  ⟨rfl, rfl⟩

def forever : Command L [Word] [Word] := .loop .var (.left .nil) (.covar .here)

theorem diverges (input fuel : Nat) : run forever input fuel = none := by
  induction fuel with
  | zero => rfl
  | succ _ ih => exact ih

theorem noOutcome (input : Nat) (out : Relational.Out Unit Unit (ExitVal V [Word])) :
    ¬ Nonempty (forever.eval (ElgotModel.rel machine ops) ⟨input, ⟨⟩⟩ () out) := by
  intro done
  obtain ⟨n, h⟩ := (forever.relIffFuel machine ops _ _ _).mp done
  cases (diverges input n).symm.trans h

theorem distinct :
    ¬ Relational.Agree (guarded.eval (ElgotModel.rel machine ops) ⟨(5 : Nat), ⟨⟩⟩)
      (forever.eval (ElgotModel.rel machine ops) ⟨(5 : Nat), ⟨⟩⟩) := by
  intro eqv
  have h := (guarded.relIffFuel machine ops ⟨(5 : Nat), ⟨⟩⟩ () (.inr (.inl (15 : Nat), ()))).mpr
    ⟨6, five⟩
  exact noOutcome 5 _ ((eqv () _).mp h)

/-! ## Substitution, routing and the two equal-typed break exits -/

private def prepare : Sub L [Word] [Word] :=
  ⟨.prim .dec .var, .left .nil, Sub.identity []⟩

/-- Decrement only the starting count. The body sees 4, 3, 2, 1 and 0. -/
theorem initializedOnce : run (triangle.subst prepare) 5 5 = some (.inr (.inl 10, ())) := rfl

private def redirect : Route L [Word] [Word, Word]
  | _, .here => ⟨_, .prim .dec .var, .there .here⟩

/-- Adapt the sum once on the way out, leaving the back edge alone. -/
theorem routed :
    (triangle.route redirect).eval (ElgotModel.fuel machine ops) ⟨(5 : Nat), ⟨⟩⟩ () 6 =
      some (.inr (.inr (.inl (14 : Nat)), ())) := rfl

private def finish : Consumer L Word [Word] [] :=
  .muTilde (.cut (.prim .dec .var) (.left .nil) (.covar .here))

private def breaks (r : Route L [Word] [Word, Word]) := addStep.route (r.lift State)

theorem pushHandler (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word])
    (r : Route L [Word] [Word, Word]) :
    M.Rel ((Command.join (.loop start (.left .nil) (breaks r)) (.left .nil) finish).eval M.toElgotModel ρ)
      ((Command.loop start (.left .nil) ((breaks r).onBreak .nil finish)).eval M.toElgotModel ρ) :=
  Command.loopJoin M start (.left .nil) (breaks r) (.left .nil) finish ρ

/-- Only the first of two word exits invokes the decrement handler. -/
theorem handled :
    run (.loop start (.left .nil) ((breaks (Route.head (L := L) Word [Word])).onBreak .nil finish)) 5 6 =
      some (.inr (.inl 14, ())) := rfl

theorem bypassed :
    run (.loop start (.left .nil) ((breaks (Route.weaken (L := L) Word [Word])).onBreak .nil finish)) 5 6 =
      some (.inr (.inl 15, ())) := rfl

/-! ## Open loops and captured handlers -/

/-- Add the captured word at every step. Only the counter and accumulator
travel around the back edge. -/
private def accumulate : Consumer L State [State, Word] [Word] :=
  .split (.cut (.prim .test .var) (.both (.right (.right .nil)))
    (.caseSum (.drop (.cut .var (.left .nil) (.covar (.there .here))))
      (.right (.both (.right .nil)))
      (.drop (.cut (.pair (.prim .dec .var) (.left (.right (.right .nil))) (.prim .add operands))
        (.left (.left (.left .nil))) (.covar .here)))))

private def scale : Command L [Word] [Word, Word] :=
  .loop start (.right (.left .nil)) accumulate

/-- The first input is invariant. Swapping the two equal-typed occurrences
would leave the result unchanged, but would exceed this step budget. -/
theorem captured :
    scale.eval (ElgotModel.fuel machine ops) ⟨(5 : Nat), (3 : Nat), ⟨⟩⟩ () 4 =
      some (.inr (.inl (15 : Nat), ())) := rfl

theorem sharedInput :
    run (.loop start (.both .nil) accumulate) 5 6 = some (.inr (.inl 25, ())) ∧
    run (.loop start (.both .nil) accumulate.twice) 5 3 = some (.inr (.inl 25, ())) :=
  ⟨rfl, rfl⟩

/-- The peeled step and residual loop share the original input. -/
theorem peelOpen (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel ((Command.loop start (.both .nil) accumulate).eval M.toElgotModel ρ)
      ((Command.join (.cut start (.both .nil) accumulate) (.both .nil)
        (.muTilde (.loop .var (.left (.right .nil)) accumulate))).eval M.toElgotModel ρ) :=
  Command.loopUnfold M start (.both .nil) accumulate ρ

private def dec : Producer L Word [Word] := .prim .dec .var
private def recompute := scale.subst ⟨dec, .both .nil, Sub.identity (L := L) [Word]⟩
private def hoisted := Command.cut dec (.both .nil) (.muTilde scale)

/-- Compute `n-1` once, before the loop, instead of at each addition. -/
theorem hoist (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel (recompute.eval M.toElgotModel ρ) (hoisted.eval M.toElgotModel ρ) :=
  Command.loopHoist M dec (.both .nil) start (.right (.left .nil)) accumulate ρ

theorem hoistResult :
    run recompute 5 6 = some (.inr (.inl 20, ())) ∧
    run hoisted 5 6 = some (.inr (.inl 20, ())) :=
  ⟨rfl, rfl⟩

private def localBreak := accumulate.route ((Route.head (L := L) Word [Word]).lift State)
private def addInput : Consumer L Word [Word] [Word] :=
  .muTilde (.cut (.prim .add operands) (.left (.left .nil)) (.covar .here))

/-- Initializer, back-edge body and post-loop handler all use one occurrence. -/
theorem captureHandler (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel ((Command.join (.loop start (.both .nil) localBreak) (.both .nil) addInput).eval
        M.toElgotModel ρ)
      ((Command.loop start (.both .nil) (localBreak.onBreak (.both .nil) addInput)).eval
        M.toElgotModel ρ) :=
  Command.loopJoin M start (.both .nil) localBreak (.both .nil) addInput ρ

theorem captureHandlerResult :
    run (.loop start (.both .nil) (localBreak.onBreak (.both .nil) addInput)) 5 6 =
      some (.inr (.inl 30, ())) := rfl

/-! ## Uniformity removes a dead loop-carried word -/

private abbrev Wide := Ty.tensor State Word

private def wideStart : Producer L Wide [Word] :=
  .pair start (.both .nil) .var

private def widen : Route L [State, Word] [Wide, Word]
  | _, .here => ⟨_, .pair .var (.left .nil) (.prim .zero .unit), .here⟩
  | _, .there .here => ⟨_, .var, .there .here⟩

private def wideStep : Consumer L Wide [Wide, Word] [] :=
  .split (.cut .var (.right (.left .nil))
    (.drop (.cut .var (.left .nil) (addStep.route widen))))

/-- The extra field starts at the input and is zeroed on each back edge.
Projecting it away preserves both the continuation and the returned sum. -/
theorem removeScratch (M : LawfulElgotModel L) (ρ : Env M.ValBase [Word]) :
    M.Rel (triangle.eval M.toElgotModel ρ)
      ((Command.loop wideStart (.left .nil) wideStep).eval M.toElgotModel ρ) := by
  refine Command.loopUniform M wideStart start (.left .nil) addStep wideStep (fun x => x.1) ρ rfl ?_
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
