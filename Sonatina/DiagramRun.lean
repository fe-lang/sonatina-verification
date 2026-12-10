import Sonatina.LoopSimulation
import Sonatina.Trajectory
import Sonatina.OperationMachine
import Prelude.Eq

/-!
# The runs of a wiring diagram as a loop

One step of a diagram is a function of a configuration (`step`). At an exit the step ends the
run with the exit, its values, and the state. At a box the step runs the box (`boxStep`) and
follows the route of its output case (`follow`); an operation that stops the whole run ends the
run with the stop. A configuration with no step has no result: a missing box or route, a branch
box whose input is not one value with a truth value, and an operation with a fault. No run ends
with a fault (`runNotFault`).

`Stepped` is the graph of the step as a loop body, and a run of a diagram from a configuration
to an end (`Run`) is a run of the loop of this body (`Prelude.Loop`). `entryConfig` is the first
configuration from an outer input case, and `runner` is the search for a run with a bound on
the number of its steps.

The last section relates the runs to the trajectories of `Sonatina.Trajectory`: a trajectory to
an exit (`Runs`) is a run to that exit from the first configuration (`runs_iff_run`), and a
trajectory to an operation that stops (`Stops`) is a run to the stop (`stops_iff_run`).

## References

Kondyrev, Spivak, "The compact double category Int(Poly_★) models control flow and data
transformations", 2026, for the wiring diagrams and their trajectories. Bloom, Ésik, "Iteration
Theories", Springer 1993, for the iteration of a map `X → X + Y`.
-/

set_option autoImplicit false

namespace Sonatina

namespace WiringDiagram

open Prelude
open scoped Prelude

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}

/-- The end of a run: `.inl .stop` when an operation stops the whole run, and
`.inr (k, vals, s)` at the exit `k` with the values `vals` and the state `s`. -/
abbrev End {Ty Eff : Type} (Val : Ty → Type) (Part : Eff → Type) : Type :=
  Halt ⊕ (Nat × List (Tagged Val) × State Part)

/-- The end of the run of one box: `none` when the operation of the box stops the whole run,
and `some (q, vals, s)` at the output case `q` of the box with the values `vals` and the state
`s`. -/
abbrev BoxEnd {Ty Eff : Type} (Val : Ty → Type) (Part : Eff → Type) : Type :=
  Option (Nat × List (Tagged Val) × State Part)

/-- The configuration at the end of a route from the values `vals`, for the lookup of the route
in a list of routes. A lookup with no route has no configuration. -/
def routeConfig (vals : List (Tagged Val)) (s : State Part) :
    Option (Option WireRoute) → Option (Config Val Part)
  | none => none
  | some none => none
  | some (some r) => (routeVals r vals).map fun p => ⟨p.1, p.2, s⟩

/-- The first configuration of a run from the outer input case `inCase`. -/
def entryConfig (w : WiringDiagram S) (inCase : Nat) (inVals : List (Tagged Val))
    (s : State Part) : Option (Config Val Part) :=
  routeConfig inVals s (nth? w.entry inCase)

/-- The step after a box with the routes `routes`, from the end of the run of the box: a stop
ends the run, and an output case takes its route. -/
def follow (routes : List (Option WireRoute)) :
    BoxEnd Val Part → Option (End Val Part ⊕ Config Val Part)
  | none => some (.inl (.inl .stop))
  | some out => (routeConfig out.2.1 out.2.2 (nth? routes out.1)).map .inr

/-- The end of the run of a branch box from its input values: the output case `idx 0` for a
true value and `idx 1` for a false value, with the bypass values. -/
def branchStep (asBool : Tagged Val → Option Bool) (idx : Nat → Nat)
    (bypass : List (Tagged Val)) (s : State Part) : List (Tagged Val) → Option (BoxEnd Val Part)
  | [] => none
  | v :: [] => (asBool v).map fun b => some (idx (if b then 0 else 1), bypass, s)
  | _ :: _ :: _ => none

variable [DecidableEq Eff]

/-- The end of the run of a box of a kind, at the bypass case `m`. -/
def kindStep (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (m : Nat)
    (bypass ins : List (Tagged Val)) (s : State Part) : BoxKind S → Option (BoxEnd Val Part)
  | .op o =>
    match sem.stepOutcome o ins s with
    | .ok r => some (some (Boundary.prodCase (BoxKind.op o).outBoundary m 0, bypass ++ r.1, r.2))
    | .stop => some none
    | .fault => none
  | .branch boolTy =>
    branchStep asBool
      (fun c => Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m c) bypass s ins

/-- The end of the run of the box that a lookup gives, at the bypass case `m`, from the values
`vals` of the configuration. A lookup with no box has no end. -/
def boxStep (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (m : Nat)
    (vals : List (Tagged Val)) (s : State Part) : Option (BoxSpec S) → Option (BoxEnd Val Part)
  | none => none
  | some bspec =>
    kindStep sem asBool m (splitAt (bspec.bypass.portCount m) vals).1
      (splitAt (bspec.bypass.portCount m) vals).2 s bspec.kind

/-- One step of a diagram: an exit ends the run, and a box runs and its output case takes a
route. A configuration with no step has no result. -/
def step (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (w : WiringDiagram S) :
    Config Val Part → Option (End Val Part ⊕ Config Val Part)
  | ⟨.exit k, vals, s⟩ => some (.inl (.inr (k, vals, s)))
  | ⟨.box i m _, vals, s⟩ =>
    (boxStep sem asBool m vals s (nth? w.boxes i)).bind (follow (nthD w.afterBox i []))

/-- The graph of the step of a diagram, as a loop body: a configuration with a step has the
result of its step. -/
abbrev Stepped (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) : Rel.{0, 0, 0} (Config Val Part) (End Val Part ⊕ Config Val Part) :=
  fun c r => step sem asBool w c ≡ some r

/-- The runs of a diagram from a configuration to an end: the loop of its steps. -/
abbrev Run (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (w : WiringDiagram S) :
    Rel.{0, 0, 0} (Config Val Part) (End Val Part) :=
  Loop (Stepped sem asBool w)

/-- The run from a configuration with the result `r` of its step, from the search `rest` for a
run from the next configuration. -/
def runnerStep {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} {c : Config Val Part}
    (rest : (c' : Config Val Part) → Option ((e : End Val Part) × Run sem asBool w c' e)) :
    (r : Option (End Val Part ⊕ Config Val Part)) → step sem asBool w c ≡ r →
    Option ((e : End Val Part) × Run sem asBool w c e)
  | none, _ => none
  | some (.inl e), p => some ⟨e, .exit p⟩
  | some (.inr c'), p => (rest c').map fun found => ⟨found.1, .next p found.2⟩

/-- The search for a run with at most `n` steps. -/
def runner (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (w : WiringDiagram S) :
    Nat → (c : Config Val Part) → Option ((e : End Val Part) × Run sem asBool w c e)
  | 0, _ => none
  | n + 1, c => runnerStep (runner sem asBool w n) (step sem asBool w c) .refl

/-! ### No run ends with a fault -/

/-- The stop of a run is not the fault. -/
def stopNotFault (p : Halt.stop ≡ Halt.fault) : Empty :=
  Identity.transport (fun h => match h with | .stop => Unit | .fault => Empty) p ()

/-- A next configuration is not an end. -/
def mapInrNotInl {e : End Val Part} : (x : Option (Config Val Part)) →
    x.map (Sum.inr (α := End Val Part)) ≡ some (.inl e) → Empty
  | none, p => Identity.noneNotSome p
  | some _, p => Identity.inrNotInl (Identity.someInject p)

/-- The step after a box does not end with a fault. -/
def followNotFault (routes : List (Option WireRoute)) : (x : Option (BoxEnd Val Part)) →
    x.bind (follow routes) ≡ some (.inl (.inl .fault)) → Empty
  | none, p => Identity.noneNotSome p
  | some none, p => stopNotFault (Identity.inlInject (Identity.inlInject (Identity.someInject p)))
  | some (some out), p => mapInrNotInl (routeConfig out.2.1 out.2.2 (nth? routes out.1)) p

/-- One step of a diagram does not end with a fault. -/
def stepNotFault (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) :
    (c : Config Val Part) → step sem asBool w c ≡ some (.inl (.inl .fault)) → Empty
  | ⟨.exit _, _, _⟩, p => Identity.inrNotInl (Identity.inlInject (Identity.someInject p))
  | ⟨.box i m _, vals, s⟩, p =>
    followNotFault (nthD w.afterBox i []) (boxStep sem asBool m vals s (nth? w.boxes i)) p

/-- The end of a run of a diagram is not the fault. -/
def runNotFault {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} {c : Config Val Part} {e : End Val Part}
    (run : Run sem asBool w c e) : e ≡ .inl .fault → Empty :=
  Loop.elim (R := fun (_ : Config Val Part) (e : End Val Part) => e ≡ .inl .fault → Empty)
    (fun c _ p q => stepNotFault sem asBool w c
      (Identity.transport (fun e => step sem asBool w c ≡ some (.inl e)) q p))
    (fun _ _ _ _ rest => rest) run

/-! ### The trajectories of `Sonatina.Trajectory`

The theorems of this section are in `Prop`. They relate the function `step` to the relations
`Step` and `StopsAt`, whose statements have the list lookup `xs[i]?`. -/

section Trajectories

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {w : WiringDiagram S}

omit [DecidableEq Eff] in
/-- A lookup has a configuration at the end of its route when it has a route and the route has
an end from the values. -/
theorem routeConfig_eq_some {vals : List (Tagged Val)} {s : State Part}
    {o : Option (Option WireRoute)} {c : Config Val Part} :
    routeConfig vals s o = some c ↔
      ∃ r d vals', o = some (some r) ∧ routeVals r vals = some (d, vals') ∧ c = ⟨d, vals', s⟩ := by
  constructor
  · intro h
    cases o with
    | none => cases h
    | some o =>
      cases o with
      | none => cases h
      | some r =>
        simp only [routeConfig] at h
        cases hr : routeVals r vals with
        | none => rw [hr] at h; cases h
        | some p =>
          rw [hr] at h
          cases h
          exact ⟨r, p.1, p.2, rfl, hr, rfl⟩
  · rintro ⟨r, d, vals', rfl, hr, rfl⟩
    simp [routeConfig, hr]

omit [DecidableEq Eff] in
/-- The first configuration from an outer input case is the end of the route of the case. -/
theorem entryConfig_eq_some {inCase : Nat} {inVals : List (Tagged Val)} {s : State Part}
    {c : Config Val Part} :
    entryConfig w inCase inVals s = some c ↔
      ∃ r d vals, w.entry[inCase]? = some (some r) ∧ routeVals r inVals = some (d, vals) ∧
        c = ⟨d, vals, s⟩ := by
  rw [entryConfig, routeConfig_eq_some, nth?_eq_getElem?]

omit [DecidableEq Eff] in
/-- The step after a box is a stop for a box that stops, and the configuration at the end of
the route of the output case for a box with an output case. -/
theorem follow_eq_some {routes : List (Option WireRoute)} {out : BoxEnd Val Part}
    {r : End Val Part ⊕ Config Val Part} :
    follow routes out = some r ↔
      (out = none ∧ r = .inl (.inl .stop)) ∨
      ∃ q vals s rt d vals', out = some (q, vals, s) ∧ routes[q]? = some (some rt) ∧
        routeVals rt vals = some (d, vals') ∧ r = .inr ⟨d, vals', s⟩ := by
  constructor
  · intro h
    cases out with
    | none =>
      cases h
      exact .inl ⟨rfl, rfl⟩
    | some out =>
      obtain ⟨q, vals, s⟩ := out
      simp only [follow] at h
      cases hc : routeConfig vals s (nth? routes q) with
      | none => rw [hc] at h; cases h
      | some c =>
        rw [hc] at h
        cases h
        obtain ⟨rt, d, vals', hrt, hv, rfl⟩ := routeConfig_eq_some.mp hc
        rw [nth?_eq_getElem?] at hrt
        exact .inr ⟨q, vals, s, rt, d, vals', rfl, hrt, hv, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨q, vals, s, rt, d, vals', rfl, hrt, hv, rfl⟩)
    · rfl
    · simp [follow, routeConfig, hrt, hv]

/-- A box of a kind ends with a stop when it is an operation box whose operation stops. -/
theorem kindStep_eq_some_none {m : Nat} {bypass ins : List (Tagged Val)} {s : State Part}
    {k : BoxKind S} :
    kindStep sem asBool m bypass ins s k = some none ↔
      ∃ o, k = .op o ∧ sem.stepOutcome o ins s = .stop := by
  constructor
  · intro h
    cases k with
    | op o =>
      simp only [kindStep] at h
      cases ho : sem.stepOutcome o ins s with
      | ok r => rw [ho] at h; cases h
      | stop => exact ⟨o, rfl, ho⟩
      | fault => rw [ho] at h; cases h
    | branch boolTy =>
      simp only [kindStep] at h
      cases ins with
      | nil => cases h
      | cons v rest =>
        cases rest with
        | nil =>
          simp only [branchStep] at h
          cases hb : asBool v with
          | none => rw [hb] at h; cases h
          | some b => rw [hb] at h; cases h
        | cons _ _ => cases h
  · rintro ⟨o, rfl, ho⟩
    simp [kindStep, ho]

/-- A box of a kind ends at an output case when it is an operation box whose operation has a
result, or a branch box whose input is one value with a truth value. -/
theorem kindStep_eq_some_some {m : Nat} {bypass ins : List (Tagged Val)} {s : State Part}
    {k : BoxKind S} {q : Nat} {vals₁ : List (Tagged Val)} {s₁ : State Part} :
    kindStep sem asBool m bypass ins s k = some (some (q, vals₁, s₁)) ↔
      (∃ o outs, k = .op o ∧ sem.stepGlobal o ins s = some (outs, s₁) ∧
        q = Boundary.prodCase (BoxKind.op o).outBoundary m 0 ∧ vals₁ = bypass ++ outs) ∨
      (∃ boolTy v b, k = .branch boolTy ∧ ins = [v] ∧ asBool v = some b ∧
        q = Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m
          (if b then 0 else 1) ∧ vals₁ = bypass ∧ s₁ = s) := by
  constructor
  · intro h
    cases k with
    | op o =>
      simp only [kindStep] at h
      cases ho : sem.stepOutcome o ins s with
      | ok r =>
        rw [ho] at h
        cases h
        exact .inl ⟨o, r.1, rfl, (sem.stepGlobal_eq_some_iff o ins s r).mpr ho, rfl, rfl⟩
      | stop => rw [ho] at h; cases h
      | fault => rw [ho] at h; cases h
    | branch boolTy =>
      simp only [kindStep] at h
      cases ins with
      | nil => cases h
      | cons v rest =>
        cases rest with
        | nil =>
          simp only [branchStep] at h
          cases hb : asBool v with
          | none => rw [hb] at h; cases h
          | some b =>
            rw [hb] at h
            cases h
            exact .inr ⟨boolTy, v, b, rfl, rfl, hb, rfl, rfl, rfl⟩
        | cons _ _ => cases h
  · rintro (⟨o, outs, rfl, hstep, rfl, rfl⟩ | ⟨boolTy, v, b, rfl, rfl, hb, rfl, rfl, rfl⟩)
    · have ho := (sem.stepGlobal_eq_some_iff o ins s (outs, s₁)).mp hstep
      simp [kindStep, ho]
    · simp [kindStep, branchStep, hb]

/-- A step at a box is the end of the run of the box and the step after the box. -/
theorem step_box_eq_some {i m k : Nat} {vals : List (Tagged Val)} {s : State Part}
    {r : End Val Part ⊕ Config Val Part} :
    step sem asBool w ⟨.box i m k, vals, s⟩ = some r ↔
      ∃ bspec out, w.boxes[i]? = some bspec ∧
        kindStep sem asBool m (splitAt (bspec.bypass.portCount m) vals).1
          (splitAt (bspec.bypass.portCount m) vals).2 s bspec.kind = some out ∧
        follow (nthD w.afterBox i []) out = some r := by
  simp only [step, ← nth?_eq_getElem?]
  cases nth? w.boxes i with
  | none => simp [boxStep]
  | some bspec => simp [boxStep, Option.bind_eq_some_iff]

/-- An element of the list at a place of a list of lists, with the empty list at a place with
no list. -/
theorem getElem?_nthD_nil {α : Type} {xss : List (List α)} {i q : Nat} {x : α} :
    (nthD xss i [])[q]? = some x ↔ ∃ xs, xss[i]? = some xs ∧ xs[q]? = some x := by
  unfold nthD
  rw [nth?_eq_getElem?]
  cases xss[i]? <;> simp

/-- A step to a next configuration is a step of the trajectories. -/
theorem step_eq_inr_iff {c c' : Config Val Part} :
    step sem asBool w c = some (.inr c') ↔ Step sem asBool w c c' := by
  constructor
  · intro h
    obtain ⟨d, vals, s⟩ := c
    cases d with
    | exit k => cases h
    | box i m k =>
      obtain ⟨bspec, out, hb, hkind, hfollow⟩ := step_box_eq_some.mp h
      rcases follow_eq_some.mp hfollow with
        ⟨_, hr⟩ | ⟨q, vals₁, s₁, rt, d', vals', rfl, hrt, hnext, hr⟩
      · cases hr
      · cases hr
        obtain ⟨rs, hrs, hq⟩ := getElem?_nthD_nil.mp hrt
        rcases kindStep_eq_some_some.mp hkind with
          ⟨o, outs, hk, hstep, rfl, rfl⟩ | ⟨boolTy, v, b, hk, hin, hbool, rfl, rfl, rfl⟩
        · exact .op hb hrs hk hstep hq hnext
        · exact .branch hb hrs hk hin hbool hq hnext
  · intro h
    cases h with
    | op hbox hroutes hkind hstep hroute hnext =>
      exact step_box_eq_some.mpr ⟨_, _, hbox,
        kindStep_eq_some_some.mpr (.inl ⟨_, _, hkind, hstep, rfl, rfl⟩),
        follow_eq_some.mpr (.inr ⟨_, _, _, _, _, _, rfl,
          getElem?_nthD_nil.mpr ⟨_, hroutes, hroute⟩, hnext, rfl⟩)⟩
    | branch hbox hroutes hkind hin hbool hroute hnext =>
      exact step_box_eq_some.mpr ⟨_, _, hbox,
        kindStep_eq_some_some.mpr (.inr ⟨_, _, _, hkind, hin, hbool, rfl, rfl, rfl⟩),
        follow_eq_some.mpr (.inr ⟨_, _, _, _, _, _, rfl,
          getElem?_nthD_nil.mpr ⟨_, hroutes, hroute⟩, hnext, rfl⟩)⟩

/-- A step to the stop is an operation that stops the run. -/
theorem step_eq_stop_iff {c : Config Val Part} :
    step sem asBool w c = some (.inl (.inl .stop)) ↔ StopsAt sem w c := by
  constructor
  · intro h
    obtain ⟨d, vals, s⟩ := c
    cases d with
    | exit k => cases h
    | box i m k =>
      obtain ⟨bspec, out, hb, hkind, hfollow⟩ := step_box_eq_some.mp h
      rcases follow_eq_some.mp hfollow with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hr⟩
      · obtain ⟨o, hk, hstop⟩ := kindStep_eq_some_none.mp hkind
        exact ⟨i, m, k, bspec, o, rfl, hb, hk, hstop⟩
      · cases hr
  · rintro ⟨i, m, k, bspec, o, hd, hb, hk, hstop⟩
    obtain ⟨d, vals, s⟩ := c
    cases hd
    exact step_box_eq_some.mpr ⟨bspec, none, hb, kindStep_eq_some_none.mpr ⟨o, hk, hstop⟩,
      follow_eq_some.mpr (.inl ⟨rfl, rfl⟩)⟩

/-- A step to the end at an exit is the step of the configuration at the exit. -/
theorem step_eq_exit_iff {c : Config Val Part} {k : Nat} {vals : List (Tagged Val)}
    {s : State Part} :
    step sem asBool w c = some (.inl (.inr (k, vals, s))) ↔ c = ⟨.exit k, vals, s⟩ := by
  constructor
  · intro h
    obtain ⟨d, vals₀, s₀⟩ := c
    cases d with
    | exit k₀ => cases h; rfl
    | box i m k₀ =>
      obtain ⟨bspec, out, hb, hkind, hfollow⟩ := step_box_eq_some.mp h
      rcases follow_eq_some.mp hfollow with ⟨_, hr⟩ | ⟨_, _, _, _, _, _, _, _, _, hr⟩ <;>
        cases hr
  · rintro rfl
    rfl

/-- A finite sequence of steps of the trajectories is a path of steps to a next
configuration. -/
theorem steps_iff_path {c c' : Config Val Part} :
    Steps sem asBool w c c' ↔ Nonempty (Prelude.Steps (Stepped sem asBool w).continues c c') := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨.refl⟩
    | head hstep _ ih =>
      obtain ⟨p⟩ := ih
      exact ⟨.cons (Identity.ofEq (step_eq_inr_iff.mpr hstep)) p⟩
  · rintro ⟨p⟩
    induction p with
    | refl => exact .refl _
    | cons q _ ih => exact .head (step_eq_inr_iff.mp q.toEq) ih

/-- A run to an end is a finite sequence of steps of the trajectories and a step to the end. -/
theorem nonempty_run_iff {c : Config Val Part} {e : End Val Part} :
    Nonempty (Run sem asBool w c e) ↔
      ∃ c', Steps sem asBool w c c' ∧ step sem asBool w c' = some (.inl e) := by
  constructor
  · rintro ⟨l⟩
    obtain ⟨c', p, last⟩ := Loop.toPath l
    exact ⟨c', steps_iff_path.mpr ⟨p⟩, last.toEq⟩
  · rintro ⟨c', hsteps, hlast⟩
    obtain ⟨p⟩ := steps_iff_path.mp hsteps
    exact ⟨Loop.ofSteps p (Identity.ofEq hlast)⟩

/-- A trajectory from an outer input case to an exit is a run from the first configuration to
the end at the exit. -/
theorem runs_iff_run {inCase outCase : Nat} {inVals outVals : List (Tagged Val)}
    {s s' : State Part} :
    Runs sem asBool w inCase inVals s outCase outVals s' ↔
      ∃ c, entryConfig w inCase inVals s = some c ∧
        Nonempty (Run sem asBool w c (.inr (outCase, outVals, s'))) := by
  constructor
  · rintro ⟨r, d, vals, he, hr, hsteps⟩
    exact ⟨⟨d, vals, s⟩, entryConfig_eq_some.mpr ⟨r, d, vals, he, hr, rfl⟩,
      nonempty_run_iff.mpr ⟨_, hsteps, rfl⟩⟩
  · rintro ⟨c, hc, hrun⟩
    obtain ⟨r, d, vals, he, hr, rfl⟩ := entryConfig_eq_some.mp hc
    obtain ⟨c', hsteps, hlast⟩ := nonempty_run_iff.mp hrun
    rw [step_eq_exit_iff.mp hlast] at hsteps
    exact ⟨r, d, vals, he, hr, hsteps⟩

/-- A trajectory from an outer input case to an operation that stops the run is a run from the
first configuration to the stop. -/
theorem stops_iff_run {inCase : Nat} {inVals : List (Tagged Val)} {s : State Part} :
    Stops sem asBool w inCase inVals s ↔
      ∃ c, entryConfig w inCase inVals s = some c ∧
        Nonempty (Run sem asBool w c (.inl .stop)) := by
  constructor
  · rintro ⟨r, d, vals, cfg, he, hr, hsteps, hstop⟩
    exact ⟨⟨d, vals, s⟩, entryConfig_eq_some.mpr ⟨r, d, vals, he, hr, rfl⟩,
      nonempty_run_iff.mpr ⟨cfg, hsteps, step_eq_stop_iff.mpr hstop⟩⟩
  · rintro ⟨c, hc, hrun⟩
    obtain ⟨r, d, vals, he, hr, rfl⟩ := entryConfig_eq_some.mp hc
    obtain ⟨cfg, hsteps, hlast⟩ := nonempty_run_iff.mp hrun
    exact ⟨r, d, vals, cfg, he, hr, hsteps, step_eq_stop_iff.mp hlast⟩

end Trajectories

end WiringDiagram

end Sonatina
