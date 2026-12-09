import Sonatina.Semantics

/-!
# Relations with exits, and their iteration

A step relation (`StepRel`) takes a list of values and a state to a result or to a stop of the
whole run. A relation with exits (`ExitRel`) gives its result at a numbered exit. Exit `0` is
the exit that a composition continues from.

- `ExitRel.seq R₁ R₂` runs `R₂` from exit `0` of `R₁`. The other exits of `R₁`, and the exits of
  `R₂`, keep their numbers.
- `ExitRel.iter R` runs `R` again from its exit `0`, and exit `c + 1` of `R` is exit `c` of the
  iteration. This is the iteration of a map `X → X + Y` (Bloom, Ésik, "Iteration Theories",
  Springer 1993; Goncharov, Milius, Rauch, "Complete Elgot Monads and Coalgebraic Resumptions",
  MFPS 2016), in the relational form with a stop.
- `ExitRel.mapExit g R` renames the exits of `R`.

The rotation of a test at the head of a loop to its tail is an implication of relations
(`guard_le_iter`).

`ThetaRun` is the loop of a body whose first result is the flag that asks for one more round.
-/

set_option autoImplicit false

namespace Sonatina

/-- A step relation on value lists and states: a result, or a stop of the run. -/
abbrev StepRel {Ty Eff : Type} (Val : Ty → Type) (Part : Eff → Type) : Type :=
  List (Tagged Val) → State Part → Outcome (List (Tagged Val) × State Part) → Prop

/-- A relation with numbered exits: a result at an exit, or a stop of the run. -/
abbrev ExitRel {Ty Eff : Type} (Val : Ty → Type) (Part : Eff → Type) : Type :=
  List (Tagged Val) → State Part → Outcome (Nat × List (Tagged Val) × State Part) → Prop

variable {Ty Eff : Type} {Val : Ty → Type} {Part : Eff → Type}

/-- The loop of a body whose first result is a flag: the loop runs the body again when the flag
is true, and it is done when the flag is false. -/
inductive ThetaRun (asBool : Tagged Val → Option Bool) (body : StepRel Val Part) :
    StepRel Val Part where
  | done {v v' : List (Tagged Val)} {s s' : State Part} {c : Tagged Val} :
      body v s (.ok (c :: v', s')) → asBool c = some false →
      ThetaRun asBool body v s (.ok (v', s'))
  | again {v v₁ : List (Tagged Val)} {s s₁ : State Part} {c : Tagged Val}
      {o : Outcome (List (Tagged Val) × State Part)} :
      body v s (.ok (c :: v₁, s₁)) → asBool c = some true → ThetaRun asBool body v₁ s₁ o →
      ThetaRun asBool body v s o
  | stop {v : List (Tagged Val)} {s : State Part} :
      body v s .stop → ThetaRun asBool body v s .stop

/-- A loop of a body is a loop of each relation that the body implies. -/
theorem ThetaRun.mono {asBool : Tagged Val → Option Bool} {body body' : StepRel Val Part}
    (h : ∀ v s o, body v s o → body' v s o) {v : List (Tagged Val)} {s : State Part}
    {o : Outcome (List (Tagged Val) × State Part)} (hrun : ThetaRun asBool body v s o) :
    ThetaRun asBool body' v s o := by
  induction hrun with
  | done hb hc => exact .done (h _ _ _ hb) hc
  | again hb hc _ ih => exact .again (h _ _ _ hb) hc ih
  | stop hb => exact .stop (h _ _ _ hb)

namespace ExitRel

/-- `R` implies `R'`. -/
def le (R R' : ExitRel Val Part) : Prop :=
  ∀ v s o, R v s o → R' v s o

instance : LE (ExitRel Val Part) := ⟨le⟩

theorem le_refl (R : ExitRel Val Part) : R ≤ R := fun _ _ _ h => h

theorem le_trans {R₁ R₂ R₃ : ExitRel Val Part} (h₁ : R₁ ≤ R₂) (h₂ : R₂ ≤ R₃) : R₁ ≤ R₃ :=
  fun v s o h => h₂ v s o (h₁ v s o h)

/-- A step relation as a relation with the one exit `0`. -/
inductive ofStep (R : StepRel Val Part) : ExitRel Val Part where
  | ok {v v' : List (Tagged Val)} {s s' : State Part} :
      R v s (.ok (v', s')) → ofStep R v s (.ok (0, v', s'))
  | stop {v : List (Tagged Val)} {s : State Part} :
      R v s .stop → ofStep R v s .stop

/-- `R₂` from exit `0` of `R₁`. The other exits of `R₁` keep their numbers. -/
inductive seq (R₁ R₂ : ExitRel Val Part) : ExitRel Val Part where
  | pass {v v₁ : List (Tagged Val)} {s s₁ : State Part}
      {o : Outcome (Nat × List (Tagged Val) × State Part)} :
      R₁ v s (.ok (0, v₁, s₁)) → R₂ v₁ s₁ o → seq R₁ R₂ v s o
  | exit {v v₁ : List (Tagged Val)} {s s₁ : State Part} {c : Nat} :
      R₁ v s (.ok (c + 1, v₁, s₁)) → seq R₁ R₂ v s (.ok (c + 1, v₁, s₁))
  | stop {v : List (Tagged Val)} {s : State Part} :
      R₁ v s .stop → seq R₁ R₂ v s .stop

/-- The iteration of `R`: `R` runs again from its exit `0`, and exit `c + 1` of `R` is exit `c`
of the iteration. -/
inductive iter (R : ExitRel Val Part) : ExitRel Val Part where
  | done {v v' : List (Tagged Val)} {s s' : State Part} {c : Nat} :
      R v s (.ok (c + 1, v', s')) → iter R v s (.ok (c, v', s'))
  | again {v v₁ : List (Tagged Val)} {s s₁ : State Part}
      {o : Outcome (Nat × List (Tagged Val) × State Part)} :
      R v s (.ok (0, v₁, s₁)) → iter R v₁ s₁ o → iter R v s o
  | stop {v : List (Tagged Val)} {s : State Part} :
      R v s .stop → iter R v s .stop

/-- `R` with its exits renamed by `g`. -/
inductive mapExit (g : Nat → Nat) (R : ExitRel Val Part) : ExitRel Val Part where
  | ok {v v' : List (Tagged Val)} {s s' : State Part} {c : Nat} :
      R v s (.ok (c, v', s')) → mapExit g R v s (.ok (g c, v', s'))
  | stop {v : List (Tagged Val)} {s : State Part} :
      R v s .stop → mapExit g R v s .stop

/-- The test of a flag, which is the last value: exit `0` when it is true, and exit `1` when it
is false. The other values pass. -/
inductive branch (asBool : Tagged Val → Option Bool) : ExitRel Val Part where
  | ok {v : List (Tagged Val)} {c : Tagged Val} {b : Bool} (s : State Part) :
      asBool c = some b → branch asBool (v ++ [c]) s (.ok (if b then 0 else 1, v, s))

theorem seq_mono {R₁ R₁' R₂ R₂' : ExitRel Val Part} (h₁ : R₁ ≤ R₁') (h₂ : R₂ ≤ R₂') :
    seq R₁ R₂ ≤ seq R₁' R₂' := by
  intro v s o h
  cases h with
  | pass ha hb => exact .pass (h₁ _ _ _ ha) (h₂ _ _ _ hb)
  | exit ha => exact .exit (h₁ _ _ _ ha)
  | stop ha => exact .stop (h₁ _ _ _ ha)

theorem iter_mono {R R' : ExitRel Val Part} (h : R ≤ R') : iter R ≤ iter R' := by
  intro v s o hrun
  induction hrun with
  | done ha => exact .done (h _ _ _ ha)
  | again ha _ ih => exact .again (h _ _ _ ha) ih
  | stop ha => exact .stop (h _ _ _ ha)

theorem mapExit_mono (g : Nat → Nat) {R R' : ExitRel Val Part} (h : R ≤ R') :
    mapExit g R ≤ mapExit g R' := by
  intro v s o hrun
  cases hrun with
  | ok ha => exact .ok (h _ _ _ ha)
  | stop ha => exact .stop (h _ _ _ ha)

theorem ofStep_mono {R R' : StepRel Val Part} (h : ∀ v s o, R v s o → R' v s o) :
    ofStep R ≤ ofStep R' := by
  intro v s o hrun
  cases hrun with
  | ok ha => exact .ok (h _ _ _ ha)
  | stop ha => exact .stop (h _ _ _ ha)

/-- An iteration has no fault. -/
theorem iter_ne_fault {R : ExitRel Val Part} {v : List (Tagged Val)} {s : State Part}
    {o : Outcome (Nat × List (Tagged Val) × State Part)} (h : iter R v s o) : o ≠ .fault := by
  induction h with
  | done _ => exact fun h => by cases h
  | again _ _ ih => exact ih
  | stop _ => exact fun h => by cases h

/-- A test `T` that guards the loop of a step `S` and the test is the loop of the test and the
step: the rotation of the test from the head of a loop to its tail. -/
theorem guard_le_iter (T S : ExitRel Val Part) :
    mapExit Nat.pred (seq T (mapExit Nat.succ (iter (seq S T)))) ≤ iter (seq T S) := by
  have key : ∀ {v₁ : List (Tagged Val)} {s₁ : State Part}
      {o : Outcome (Nat × List (Tagged Val) × State Part)},
      iter (seq S T) v₁ s₁ o →
      ∀ {v : List (Tagged Val)} {s : State Part}, T v s (.ok (0, v₁, s₁)) →
        iter (seq T S) v s o := by
    intro v₁ s₁ o hloop
    induction hloop with
    | done hr =>
      intro v s ht
      cases hr with
      | pass hs ht' => exact .again (.pass ht hs) (.done (.exit ht'))
      | exit hs => exact .done (.pass ht hs)
    | again hr _ ih =>
      intro v s ht
      cases hr with
      | pass hs ht' => exact .again (.pass ht hs) (ih ht')
    | stop hr =>
      intro v s ht
      cases hr with
      | pass hs ht' => exact .again (.pass ht hs) (.stop (.stop ht'))
      | stop hs => exact .stop (.pass ht hs)
  intro v s o h
  cases h with
  | ok hseq =>
    cases hseq with
    | pass ht hloop =>
      cases hloop with
      | ok hloop => exact key hloop ht
    | exit ht => exact .done (.exit ht)
  | stop hseq =>
    cases hseq with
    | pass ht hloop =>
      cases hloop with
      | stop hloop => exact key hloop ht
    | stop ht => exact .stop (.stop ht)

end ExitRel

end Sonatina
