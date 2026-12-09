import Sonatina.Wiring
import Sonatina.Iteration

/-!
# Trajectories of a wiring diagram, one box at a time

A configuration of a run is the destination of the control wire, the values on its ports, and
the machine state. `Step` runs the box at the destination and follows the route of its output
case, and `Steps` is a finite sequence of steps.

- `Runs` is a trajectory from an outer input case to an exit. It agrees with the executable
  `exec` (`runs_iff_exec`).
- `Stops` is a trajectory from an outer input case to an operation box where the operation
  stops the whole run (`OpSem.stepOutcome` gives `Outcome.stop`). A stop has no exit values and
  no final state.
- `rel` is the relation with exits of a diagram, from its first input case.
- An `Embedding` places the boxes of one diagram in another diagram and changes the routes
  after them. A sequence of steps of the first diagram is a sequence of steps of the second
  (`Steps.embed`), and a stop is a stop (`StopsAt.embed`).
-/

set_option autoImplicit false

namespace Sonatina

namespace WiringDiagram

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}

/-- A configuration of a run: the destination of the control wire, the values on its ports,
and the machine state. -/
structure Config {Ty Eff : Type} (Val : Ty → Type) (Part : Eff → Type) where
  dest : Dest
  vals : List (Tagged Val)
  state : State Part

variable [DecidableEq Eff]

/-- One step of a diagram: the box at the destination runs, and its output takes a route. -/
inductive Step (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) : Config Val Part → Config Val Part → Prop where
  | op {i m c : Nat} {bspec : BoxSpec S} {routes : List (Option WireRoute)} {o : S.Op}
      {vals outs vals' : List (Tagged Val)} {s s' : State Part} {r : WireRoute} {d' : Dest}
      (hbox : w.boxes[i]? = some bspec)
      (hroutes : w.afterBox[i]? = some routes)
      (hkind : bspec.kind = .op o)
      (hstep : sem.stepGlobal o (splitAt (bspec.bypass.portCount m) vals).2 s = some (outs, s'))
      (hroute : routes[Boundary.prodCase (BoxKind.op o).outBoundary m 0]? = some (some r))
      (hnext : routeVals r ((splitAt (bspec.bypass.portCount m) vals).1 ++ outs) =
        some (d', vals')) :
      Step sem asBool w ⟨.box i m c, vals, s⟩ ⟨d', vals', s'⟩
  | branch {i m c : Nat} {bspec : BoxSpec S} {routes : List (Option WireRoute)} {boolTy : Ty}
      {vals vals' : List (Tagged Val)} {v : Tagged Val} {b : Bool} {s : State Part}
      {r : WireRoute} {d' : Dest}
      (hbox : w.boxes[i]? = some bspec)
      (hroutes : w.afterBox[i]? = some routes)
      (hkind : bspec.kind = .branch boolTy)
      (hin : (splitAt (bspec.bypass.portCount m) vals).2 = [v])
      (hbool : asBool v = some b)
      (hroute : routes[Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m
        (if b then 0 else 1)]? = some (some r))
      (hnext : routeVals r (splitAt (bspec.bypass.portCount m) vals).1 = some (d', vals')) :
      Step sem asBool w ⟨.box i m c, vals, s⟩ ⟨d', vals', s⟩

/-- A finite sequence of steps. -/
inductive Steps (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) : Config Val Part → Config Val Part → Prop where
  | refl (c : Config Val Part) : Steps sem asBool w c c
  | head {c c' c'' : Config Val Part} :
      Step sem asBool w c c' → Steps sem asBool w c' c'' → Steps sem asBool w c c''

/-- The control wire is at an operation box, and the operation stops the run. -/
def StopsAt (sem : OpSem S Val Part) (w : WiringDiagram S) (cfg : Config Val Part) : Prop :=
  ∃ (i m c : Nat) (bspec : BoxSpec S) (o : S.Op),
    cfg.dest = .box i m c ∧ w.boxes[i]? = some bspec ∧ bspec.kind = .op o ∧
    sem.stepOutcome o (splitAt (bspec.bypass.portCount m) cfg.vals).2 cfg.state = .stop

/-- A trajectory from the outer input case `inCase` to the exit `outCase`. -/
def Runs (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (w : WiringDiagram S)
    (inCase : Nat) (inVals : List (Tagged Val)) (s : State Part)
    (outCase : Nat) (outVals : List (Tagged Val)) (s' : State Part) : Prop :=
  ∃ r d vals, w.entry[inCase]? = some (some r) ∧ routeVals r inVals = some (d, vals) ∧
    Steps sem asBool w ⟨d, vals, s⟩ ⟨.exit outCase, outVals, s'⟩

/-- A trajectory from the outer input case `inCase` to an operation that stops the run. -/
def Stops (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (w : WiringDiagram S)
    (inCase : Nat) (inVals : List (Tagged Val)) (s : State Part) : Prop :=
  ∃ r d vals cfg, w.entry[inCase]? = some (some r) ∧ routeVals r inVals = some (d, vals) ∧
    Steps sem asBool w ⟨d, vals, s⟩ cfg ∧ StopsAt sem w cfg

section Laws

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {w : WiringDiagram S}

theorem Steps.single {c c' : Config Val Part} (h : Step sem asBool w c c') :
    Steps sem asBool w c c' :=
  .head h (.refl c')

theorem Steps.trans {c c' c'' : Config Val Part} (h₁ : Steps sem asBool w c c')
    (h₂ : Steps sem asBool w c' c'') : Steps sem asBool w c c'' := by
  induction h₁ with
  | refl => exact h₂
  | head hstep _ ih => exact .head hstep (ih h₂)

theorem Steps.tail {c c' c'' : Config Val Part} (h₁ : Steps sem asBool w c c')
    (h₂ : Step sem asBool w c' c'') : Steps sem asBool w c c'' :=
  h₁.trans (.single h₂)

/-- A step starts at a box. -/
theorem Step.dest_box {c c' : Config Val Part} (h : Step sem asBool w c c') :
    ∃ i m k, c.dest = .box i m k := by
  cases h with
  | op => exact ⟨_, _, _, rfl⟩
  | branch => exact ⟨_, _, _, rfl⟩

/-- A sequence of steps from an exit has no step. -/
theorem Steps.of_exit {k : Nat} {c c' : Config Val Part} (hd : c.dest = .exit k)
    (h : Steps sem asBool w c c') : c' = c := by
  cases h with
  | refl => rfl
  | head hstep _ =>
    obtain ⟨i, m, k', hd'⟩ := hstep.dest_box
    rw [hd] at hd'
    cases hd'

/-- A run of the executable trajectory function is a sequence of steps to an exit. -/
theorem steps_of_runFromDest :
    ∀ {fuel : Nat} {d : Dest} {vs out : List (Tagged Val)} {s s' : State Part} {c : Nat}
      {lr log : List Nat},
      w.runFromDest sem asBool fuel d vs s lr = some (c, out, s', log) →
      Steps sem asBool w ⟨d, vs, s⟩ ⟨.exit c, out, s'⟩ := by
  intro fuel
  induction fuel with
  | zero =>
    intro d vs out s s' c lr log h
    cases d with
    | box _ _ _ => simp [runFromDest] at h
    | exit c₀ =>
      simp only [runFromDest, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, _⟩
      exact .refl _
  | succ f ih =>
    intro d vs out s s' c lr log h
    cases d with
    | exit c₀ =>
      simp only [runFromDest, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, _⟩
      exact .refl _
    | box i m c₀ =>
      simp only [runFromDest, nth?_eq_getElem?] at h
      cases hb : w.boxes[i]? with
      | none => simp [hb] at h
      | some bs =>
        simp only [hb] at h
        cases ha : w.afterBox[i]? with
        | none => simp [ha] at h
        | some rts =>
          simp only [ha] at h
          cases hk : bs.kind with
          | op o =>
            simp only [hk] at h
            cases hs : sem.stepGlobal o (splitAt (bs.bypass.portCount m) vs).2 s with
            | none => simp [hs] at h
            | some rs =>
              simp only [hs] at h
              cases hrt : rts[Boundary.prodCase (BoxKind.op o).outBoundary m 0]? with
              | none => simp [hrt] at h
              | some optR =>
                cases optR with
                | none => simp [hrt] at h
                | some nr =>
                  simp only [hrt] at h
                  cases hrv : routeVals nr ((splitAt (bs.bypass.portCount m) vs).1 ++ rs.1) with
                  | none => simp [hrv] at h
                  | some pv =>
                    simp only [hrv] at h
                    exact .head (.op hb ha hk hs hrt hrv) (ih h)
          | branch bty =>
            simp only [hk] at h
            cases hbi : (splitAt (bs.bypass.portCount m) vs).2 with
            | nil => simp [hbi] at h
            | cons v r =>
              cases r with
              | cons _ _ => simp [hbi] at h
              | nil =>
                simp only [hbi] at h
                cases hbo : asBool v with
                | none => simp [hbo] at h
                | some bv =>
                  simp only [hbo] at h
                  cases hrt : rts[Boundary.prodCase (BoxKind.branch (S := S) bty).outBoundary m
                      (if bv then 0 else 1)]? with
                  | none => simp [hrt] at h
                  | some optR =>
                    cases optR with
                    | none => simp [hrt] at h
                    | some nr =>
                      simp only [hrt] at h
                      cases hrv : routeVals nr (splitAt (bs.bypass.portCount m) vs).1 with
                      | none => simp [hrv] at h
                      | some pv =>
                        simp only [hrv] at h
                        exact .head (.branch hb ha hk hbi hbo hrt hrv) (ih h)

/-- A sequence of steps to an exit is a run of the executable trajectory function. -/
theorem runFromDest_of_steps {c₁ c₂ : Config Val Part} (h : Steps sem asBool w c₁ c₂) :
    ∀ {c : Nat} {out : List (Tagged Val)} {s' : State Part}, c₂ = ⟨.exit c, out, s'⟩ →
      ∀ lr, ∃ fuel log,
        w.runFromDest sem asBool fuel c₁.dest c₁.vals c₁.state lr = some (c, out, s', log) := by
  induction h with
  | refl c₀ =>
    intro c out s' heq lr
    subst heq
    exact ⟨0, lr.reverse, by simp [runFromDest]⟩
  | head hstep _ ih =>
    intro c out s' heq lr
    cases hstep with
    | @op i m c₀ bspec routes o vals outs vals' s s₁ r d' hbox hroutes hkind hs hroute hnext =>
      obtain ⟨fuel, log, hrun⟩ := ih heq (i :: lr)
      refine ⟨fuel + 1, log, ?_⟩
      simp only [runFromDest, nth?_eq_getElem?, hbox, hroutes, hkind, hs, hroute, hnext]
      exact hrun
    | @branch i m c₀ bspec routes boolTy vals vals' v b s r d' hbox hroutes hkind hin hbool
        hroute hnext =>
      obtain ⟨fuel, log, hrun⟩ := ih heq (i :: lr)
      refine ⟨fuel + 1, log, ?_⟩
      simp only [runFromDest, nth?_eq_getElem?, hbox, hroutes, hkind, hin, hbool, hroute, hnext]
      exact hrun

/-- A trajectory to an exit is a run of the executable `exec` with some fuel. -/
theorem runs_iff_exec {inCase outCase : Nat} {inVals outVals : List (Tagged Val)}
    {s s' : State Part} :
    Runs sem asBool w inCase inVals s outCase outVals s' ↔
      ∃ fuel log, w.exec sem asBool fuel inCase inVals s = some (outCase, outVals, s', log) := by
  constructor
  · rintro ⟨r, d, vals, he, hr, hsteps⟩
    obtain ⟨fuel, log, hrun⟩ := runFromDest_of_steps hsteps rfl []
    exact ⟨fuel, log, by simp only [exec, nth?_eq_getElem?, he, hr]; exact hrun⟩
  · rintro ⟨fuel, log, h⟩
    simp only [exec, nth?_eq_getElem?] at h
    cases he : w.entry[inCase]? with
    | none => simp [he] at h
    | some opt =>
      cases opt with
      | none => simp [he] at h
      | some r =>
        simp only [he] at h
        cases hr : routeVals r inVals with
        | none => simp [hr] at h
        | some p =>
          simp only [hr] at h
          exact ⟨r, p.1, p.2, he, hr, steps_of_runFromDest h⟩

end Laws

/-- The outcomes of a diagram from its first input case: an exit with its values and state, or
a stop. -/
def rel (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (w : WiringDiagram S) :
    ExitRel Val Part := fun vs s o =>
  match o with
  | .ok (c, vs', s') => w.Runs sem asBool 0 vs s c vs' s'
  | .stop => w.Stops sem asBool 0 vs s
  | .fault => False

section Embedding

/-- The destination and the values of a configuration after an embedding: box `i` is box `ρ i`
with the same values, and an exit with its values is each configuration that `exit` gives. -/
def Moved (ρ : Nat → Nat) (exit : Nat → List (Tagged Val) → Dest → List (Tagged Val) → Prop) :
    Dest → List (Tagged Val) → Dest → List (Tagged Val) → Prop
  | .box i m c, vs, d', vs' => d' = .box (ρ i) m c ∧ vs' = vs
  | .exit c, vs, d', vs' => exit c vs d' vs'

/-- An embedding of the boxes of `w` in `w'`: box `i` of `w` is box `ρ i` of `w'`, each route
after it is changed by `f`, and the changed route ends at each configuration that
`Moved ρ exit` gives for the end of the route. -/
structure Embedding (ρ : Nat → Nat) (f : WireRoute → WireRoute)
    (exit : Nat → List (Tagged Val) → Dest → List (Tagged Val) → Prop)
    (w w' : WiringDiagram S) : Prop where
  boxes : ∀ i b, w.boxes[i]? = some b → w'.boxes[ρ i]? = some b
  after : ∀ i rs, w.afterBox[i]? = some rs →
    w'.afterBox[ρ i]? = some (rs.map (Option.map f))
  route : ∀ (r : WireRoute) (vals : List (Tagged Val)) (d : Dest) (vs : List (Tagged Val)),
    routeVals r vals = some (d, vs) →
    ∀ d' vs', Moved ρ exit d vs d' vs' → routeVals (f r) vals = some (d', vs')

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {w w' : WiringDiagram S}
  {ρ : Nat → Nat} {f : WireRoute → WireRoute}
  {exit : Nat → List (Tagged Val) → Dest → List (Tagged Val) → Prop}

/-- A step of a diagram is a step of a diagram that embeds it. -/
theorem Step.embed (e : Embedding ρ f exit w w') {i m c : Nat} {vs : List (Tagged Val)}
    {s : State Part} {cfg : Config Val Part}
    (h : Step sem asBool w ⟨.box i m c, vs, s⟩ cfg) {d' : Dest} {vs' : List (Tagged Val)}
    (hm : Moved ρ exit cfg.dest cfg.vals d' vs') :
    Step sem asBool w' ⟨.box (ρ i) m c, vs, s⟩ ⟨d', vs', cfg.state⟩ := by
  cases h with
  | op hbox hroutes hkind hstep hroute hnext =>
    refine .op (e.boxes _ _ hbox) (e.after _ _ hroutes) hkind hstep ?_
      (e.route _ _ _ _ hnext _ _ hm)
    rw [List.getElem?_map, hroute]; rfl
  | branch hbox hroutes hkind hin hbool hroute hnext =>
    refine .branch (e.boxes _ _ hbox) (e.after _ _ hroutes) hkind hin hbool ?_
      (e.route _ _ _ _ hnext _ _ hm)
    rw [List.getElem?_map, hroute]; rfl

/-- A sequence of steps of a diagram from a box is a sequence of steps of a diagram that embeds
it. -/
theorem Steps.embed (e : Embedding ρ f exit w w') {c₁ c₂ : Config Val Part}
    (h : Steps sem asBool w c₁ c₂) :
    ∀ {i m c : Nat}, c₁.dest = .box i m c →
      ∀ {d' : Dest} {vs' : List (Tagged Val)}, Moved ρ exit c₂.dest c₂.vals d' vs' →
        Steps sem asBool w' ⟨.box (ρ i) m c, c₁.vals, c₁.state⟩ ⟨d', vs', c₂.state⟩ := by
  induction h with
  | refl c₀ =>
    intro i m c hd d' vs' hm
    rw [hd] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact .refl _
  | @head c₀ c' c'' hstep hrest ih =>
    intro i m c hd d' vs' hm
    obtain ⟨d₀, v₀, s₀⟩ := c₀
    cases hd
    cases hdc : c'.dest with
    | box j m' k =>
      have hstep' := Step.embed e hstep (d' := .box (ρ j) m' k) (vs' := c'.vals)
        (by rw [hdc]; exact ⟨rfl, rfl⟩)
      exact .head hstep' (ih hdc hm)
    | exit k =>
      have heq : c'' = c' := Steps.of_exit hdc hrest
      subst heq
      exact .single (Step.embed e hstep hm)

/-- A stop of a diagram is a stop of a diagram that embeds it. -/
theorem StopsAt.embed (e : Embedding ρ f exit w w') {i m c : Nat} {vs : List (Tagged Val)}
    {s : State Part} (h : StopsAt sem w ⟨.box i m c, vs, s⟩) :
    StopsAt sem w' ⟨.box (ρ i) m c, vs, s⟩ := by
  obtain ⟨i', m', c', bspec, o, hd, hbox, hkind, hstop⟩ := h
  cases hd
  exact ⟨ρ i, m, c, bspec, o, rfl, e.boxes _ _ hbox, hkind, hstop⟩

/-- A sequence of steps to a stop is a sequence of steps to a stop of a diagram that embeds the
diagram. -/
theorem Steps.embed_stop (e : Embedding ρ f exit w w') {c₁ c₂ : Config Val Part}
    (h : Steps sem asBool w c₁ c₂) (hstop : StopsAt sem w c₂) {i m c : Nat}
    (hd : c₁.dest = .box i m c) :
    ∃ cfg, Steps sem asBool w' ⟨.box (ρ i) m c, c₁.vals, c₁.state⟩ cfg ∧ StopsAt sem w' cfg := by
  obtain ⟨j, m', k, bspec, o, hd₂, hrest⟩ := hstop
  have hsteps := Steps.embed e h hd (d' := .box (ρ j) m' k) (vs' := c₂.vals)
    (by rw [hd₂]; exact ⟨rfl, rfl⟩)
  refine ⟨_, hsteps, StopsAt.embed e ?_⟩
  exact ⟨j, m', k, bspec, o, rfl, hrest⟩

/-- A route and a sequence of steps from its end, in a diagram that embeds the diagram. -/
theorem Embedding.run (e : Embedding ρ f exit w w') {r : WireRoute}
    {v vals : List (Tagged Val)} {d : Dest} {s : State Part} {c₂ : Config Val Part}
    (hr : routeVals r v = some (d, vals)) (h : Steps sem asBool w ⟨d, vals, s⟩ c₂)
    {d' : Dest} {vs' : List (Tagged Val)} (hm : Moved ρ exit c₂.dest c₂.vals d' vs') :
    ∃ d₁ vals₁, routeVals (f r) v = some (d₁, vals₁) ∧
      Steps sem asBool w' ⟨d₁, vals₁, s⟩ ⟨d', vs', c₂.state⟩ := by
  cases d with
  | box i m c =>
    exact ⟨_, _, e.route _ _ _ _ hr _ _ ⟨rfl, rfl⟩, Steps.embed e h rfl hm⟩
  | exit k =>
    have heq := Steps.of_exit (k := k) rfl h
    subst heq
    exact ⟨_, _, e.route _ _ _ _ hr _ _ hm, .refl _⟩

/-- A route and a sequence of steps from its end to a stop, in a diagram that embeds the
diagram. -/
theorem Embedding.run_stop (e : Embedding ρ f exit w w') {r : WireRoute}
    {v vals : List (Tagged Val)} {d : Dest} {s : State Part} {c₂ : Config Val Part}
    (hr : routeVals r v = some (d, vals)) (h : Steps sem asBool w ⟨d, vals, s⟩ c₂)
    (hstop : StopsAt sem w c₂) :
    ∃ d₁ vals₁ cfg, routeVals (f r) v = some (d₁, vals₁) ∧
      Steps sem asBool w' ⟨d₁, vals₁, s⟩ cfg ∧ StopsAt sem w' cfg := by
  cases d with
  | box i m c =>
    obtain ⟨cfg, hsteps, hstop'⟩ := Steps.embed_stop e h hstop (i := i) (m := m) (c := c) rfl
    exact ⟨_, _, cfg, e.route _ _ _ _ hr _ _ ⟨rfl, rfl⟩, hsteps, hstop'⟩
  | exit k =>
    have heq := Steps.of_exit (k := k) rfl h
    subst heq
    obtain ⟨j, m', k', bspec, o, hd, _⟩ := hstop
    cases hd

end Embedding

end WiringDiagram

end Sonatina
