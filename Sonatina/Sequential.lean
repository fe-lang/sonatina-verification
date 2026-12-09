import Sonatina.Schedule
import Sonatina.Iteration

/-!
# Sequential runs of a region

A sequential run of a Layer 1 region takes the nodes of a schedule in order. An environment
(`Env`) holds the values of the references that the run has bound, and the machine state is
one total state. The effect references of a node are not read: the order of the schedule gives
the state that a node sees.

- `NodeRun` is one node: an operation gives its outputs or stops the run, a `select` reads the
  arm that its flag takes, a `gamma` runs the branch that its flag takes, and a `theta` runs
  the loop of its body (`ThetaRun`).
- `NodesRun` is a list of nodes in order. A stop of a node stops the list.
- `RegionRun` is the nodes that a schedule policy `pick` gives for the region, from the
  arguments of the region to its output values.
- `RunSeqAt d` is the run of a region with sub-regions to depth `d`, and `RunSeq` is a run at
  some depth.
-/

set_option autoImplicit false

namespace Sonatina

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}

/-- The values of the references that a sequential run has bound. -/
abbrev Env {Ty : Type} (Val : Ty → Type) : Type := ValRef → Option (Tagged Val)

namespace Env

/-- The environment at the entry of a region: the arguments. -/
def ofArgs (args : List (Tagged Val)) : Env Val
  | .arg i => nth? args i
  | .res _ _ => none

/-- The environment with the outputs of node `u`. -/
def bind (env : Env Val) (u : NodeId) (outs : List (Tagged Val)) : Env Val
  | .arg i => env (.arg i)
  | .res u' p => if u' = u then nth? outs p else env (.res u' p)

@[simp] theorem ofArgs_arg (args : List (Tagged Val)) (i : Nat) :
    ofArgs args (.arg i) = args[i]? := nth?_eq_getElem? args i

@[simp] theorem ofArgs_res (args : List (Tagged Val)) (u : NodeId) (p : Nat) :
    ofArgs args (.res u p) = none := rfl

@[simp] theorem bind_arg (env : Env Val) (u : NodeId) (outs : List (Tagged Val)) (i : Nat) :
    env.bind u outs (.arg i) = env (.arg i) := rfl

theorem bind_res (env : Env Val) (u : NodeId) (outs : List (Tagged Val)) (u' : NodeId)
    (p : Nat) : env.bind u outs (.res u' p) = if u' = u then outs[p]? else env (.res u' p) := by
  show (if u' = u then nth? outs p else env (.res u' p)) = _
  rw [nth?_eq_getElem?]

@[simp] theorem bind_self (env : Env Val) (u : NodeId) (outs : List (Tagged Val)) (p : Nat) :
    env.bind u outs (.res u p) = outs[p]? := by
  rw [bind_res, if_pos rfl]

end Env

variable [DecidableEq Eff]

/-- One node of a sequential run, with the runs `sub` of the sub-regions. -/
inductive NodeRun (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (sub : Region S → StepRel Val Part) (env : Env Val) :
    Node S → State Part → Outcome (List (Tagged Val) × State Part) → Prop where
  | op {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
      {args outs : List (Tagged Val)} {s s' : State Part} :
      vs.mapM env = some args → sem.stepGlobal o args s = some (outs, s') →
      NodeRun sem asBool sub env (.op o vs es) s (.ok (outs, s'))
  | opStop {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
      {args : List (Tagged Val)} {s : State Part} :
      vs.mapM env = some args → sem.stepOutcome o args s = .stop →
      NodeRun sem asBool sub env (.op o vs es) s .stop
  | select {outTys : List Ty} {c : ValRef} {ts fs : List ValRef} {flag : Tagged Val} {b : Bool}
      {outs : List (Tagged Val)} {s : State Part} :
      env c = some flag → asBool flag = some b →
      (if b then ts else fs).mapM env = some outs →
      NodeRun sem asBool sub env (.select outTys c ts fs) s (.ok (outs, s))
  | gamma {c : ValRef} {vs : List ValRef} {es : List (Eff × EffRef Eff)} {brs : List (Region S)}
      {flag : Tagged Val} {b : Bool} {br : Region S} {args : List (Tagged Val)} {s : State Part}
      {o : Outcome (List (Tagged Val) × State Part)} :
      env c = some flag → asBool flag = some b → brs[if b then 0 else 1]? = some br →
      vs.mapM env = some args → sub br args s o →
      NodeRun sem asBool sub env (.gamma c vs es brs) s o
  | theta {vs : List ValRef} {es : List (Eff × EffRef Eff)} {body : Region S}
      {args : List (Tagged Val)} {s : State Part}
      {o : Outcome (List (Tagged Val) × State Part)} :
      vs.mapM env = some args → ThetaRun asBool (sub body) args s o →
      NodeRun sem asBool sub env (.theta vs es body) s o

/-- A list of nodes of a region in order. -/
inductive NodesRun (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (sub : Region S → StepRel Val Part) (r : Region S) :
    List NodeId → Env Val → State Part → Outcome (Env Val × State Part) → Prop where
  | nil {env : Env Val} {s : State Part} : NodesRun sem asBool sub r [] env s (.ok (env, s))
  | cons {u : NodeId} {us : List NodeId} {n : Node S} {env : Env Val}
      {outs : List (Tagged Val)} {s s₁ : State Part} {o : Outcome (Env Val × State Part)} :
      r.nodes[u]? = some n → NodeRun sem asBool sub env n s (.ok (outs, s₁)) →
      NodesRun sem asBool sub r us (env.bind u outs) s₁ o →
      NodesRun sem asBool sub r (u :: us) env s o
  | stop {u : NodeId} {us : List NodeId} {n : Node S} {env : Env Val} {s : State Part} :
      r.nodes[u]? = some n → NodeRun sem asBool sub env n s .stop →
      NodesRun sem asBool sub r (u :: us) env s .stop

/-- The run of a region along the schedule that `pick` gives for it. -/
def RegionRun (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (sub : Region S → StepRel Val Part) (pick : Region S → List NodeId) (r : Region S) :
    StepRel Val Part := fun args s o =>
  match o with
  | .ok (outs, s') =>
      ∃ env, NodesRun sem asBool sub r (pick r) (Env.ofArgs args) s (.ok (env, s')) ∧
        r.outVals.mapM env = some outs
  | .stop => NodesRun sem asBool sub r (pick r) (Env.ofArgs args) s .stop
  | .fault => False

/-- The run of a region with sub-regions to depth `d`. -/
def RunSeqAt (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (pick : Region S → List NodeId) : Nat → Region S → StepRel Val Part
  | 0 => fun _ _ _ _ => False
  | d + 1 => RegionRun sem asBool (RunSeqAt sem asBool pick d) pick

/-- The sequential run of a region along the schedules of `pick`. -/
def RunSeq (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (pick : Region S → List NodeId) (r : Region S) : StepRel Val Part :=
  fun args s o => ∃ d, RunSeqAt sem asBool pick d r args s o

section Laws

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

theorem NodeRun.mono {sub sub' : Region S → StepRel Val Part}
    (h : ∀ r v s o, sub r v s o → sub' r v s o) {env : Env Val} {n : Node S} {s : State Part}
    {o : Outcome (List (Tagged Val) × State Part)} (hrun : NodeRun sem asBool sub env n s o) :
    NodeRun sem asBool sub' env n s o := by
  cases hrun with
  | op ha hs => exact .op ha hs
  | opStop ha hs => exact .opStop ha hs
  | select hc hb ho => exact .select hc hb ho
  | gamma hc hb hbr ha hsub => exact .gamma hc hb hbr ha (h _ _ _ _ hsub)
  | theta ha hloop => exact .theta ha (hloop.mono (h _))

theorem NodesRun.mono {sub sub' : Region S → StepRel Val Part}
    (h : ∀ r v s o, sub r v s o → sub' r v s o) {r : Region S} {us : List NodeId}
    {env : Env Val} {s : State Part} {o : Outcome (Env Val × State Part)}
    (hrun : NodesRun sem asBool sub r us env s o) : NodesRun sem asBool sub' r us env s o := by
  induction hrun with
  | nil => exact .nil
  | cons hn hnode _ ih => exact .cons hn (hnode.mono h) ih
  | stop hn hnode => exact .stop hn (hnode.mono h)

theorem RegionRun.mono {sub sub' : Region S → StepRel Val Part}
    (h : ∀ r v s o, sub r v s o → sub' r v s o) {pick : Region S → List NodeId} {r : Region S}
    {args : List (Tagged Val)} {s : State Part} {o : Outcome (List (Tagged Val) × State Part)}
    (hrun : RegionRun sem asBool sub pick r args s o) : RegionRun sem asBool sub' pick r args s o := by
  cases o with
  | ok res =>
    obtain ⟨outs, s'⟩ := res
    obtain ⟨env, hnodes, hout⟩ := hrun
    exact ⟨env, hnodes.mono h, hout⟩
  | stop => exact NodesRun.mono h hrun
  | fault => exact hrun

/-- A run at a depth is a run at each greater depth. -/
theorem RunSeqAt.succ {pick : Region S → List NodeId} :
    ∀ {d : Nat} {r : Region S} {args : List (Tagged Val)} {s : State Part}
      {o : Outcome (List (Tagged Val) × State Part)},
      RunSeqAt sem asBool pick d r args s o → RunSeqAt sem asBool pick (d + 1) r args s o := by
  intro d
  induction d with
  | zero => intro r args s o h; exact absurd h id
  | succ d ih =>
    intro r args s o h
    exact RegionRun.mono (fun _ _ _ _ h' => ih h') h

theorem RunSeqAt.le {pick : Region S → List NodeId} {d d' : Nat} (hle : d ≤ d') {r : Region S}
    {args : List (Tagged Val)} {s : State Part} {o : Outcome (List (Tagged Val) × State Part)}
    (h : RunSeqAt sem asBool pick d r args s o) : RunSeqAt sem asBool pick d' r args s o := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- A sequential run has no fault. -/
theorem RunSeqAt.ne_fault {pick : Region S → List NodeId} {d : Nat} {r : Region S}
    {args : List (Tagged Val)} {s : State Part}
    (h : RunSeqAt sem asBool pick d r args s .fault) : False := by
  cases d with
  | zero => exact h
  | succ d => exact h

/-- A run of two lists of nodes in order is a run of the first list and then a run of the
second, or a stop in the first. -/
theorem NodesRun.of_append {sub : Region S → StepRel Val Part} {r : Region S}
    {us₁ us₂ : List NodeId} {env : Env Val} {s : State Part}
    {o : Outcome (Env Val × State Part)}
    (h : NodesRun sem asBool sub r (us₁ ++ us₂) env s o) :
    (∃ env₁ s₁, NodesRun sem asBool sub r us₁ env s (.ok (env₁, s₁)) ∧
        NodesRun sem asBool sub r us₂ env₁ s₁ o) ∨
      (o = .stop ∧ NodesRun sem asBool sub r us₁ env s .stop) := by
  induction us₁ generalizing env s with
  | nil => exact .inl ⟨env, s, .nil, h⟩
  | cons u us ih =>
    cases h with
    | cons hn hnode hrest =>
      rcases ih hrest with ⟨env₁, s₁, h₁, h₂⟩ | ⟨ho, h₁⟩
      · exact .inl ⟨env₁, s₁, .cons hn hnode h₁, h₂⟩
      · exact .inr ⟨ho, by subst ho; exact .cons hn hnode h₁⟩
    | stop hn hnode => exact .inr ⟨rfl, .stop hn hnode⟩

/-- A run of a list of nodes and then a run of a second list is a run of the two lists. -/
theorem NodesRun.append {sub : Region S → StepRel Val Part} {r : Region S}
    {us₁ us₂ : List NodeId} {env env₁ : Env Val} {s s₁ : State Part}
    {o : Outcome (Env Val × State Part)}
    (h₁ : NodesRun sem asBool sub r us₁ env s (.ok (env₁, s₁)))
    (h₂ : NodesRun sem asBool sub r us₂ env₁ s₁ o) :
    NodesRun sem asBool sub r (us₁ ++ us₂) env s o := by
  induction us₁ generalizing env s with
  | nil => cases h₁; exact h₂
  | cons u us ih =>
    cases h₁ with
    | cons hn hnode hrest => exact .cons hn hnode (ih hrest)

/-- A stop in a list of nodes is a stop in each list that starts with it. -/
theorem NodesRun.stop_append {sub : Region S → StepRel Val Part} {r : Region S}
    {us₁ : List NodeId} (us₂ : List NodeId) {env : Env Val} {s : State Part}
    (h : NodesRun sem asBool sub r us₁ env s .stop) :
    NodesRun sem asBool sub r (us₁ ++ us₂) env s .stop := by
  induction us₁ generalizing env s with
  | nil => cases h
  | cons u us ih =>
    cases h with
    | cons hn hnode hrest => exact .cons hn hnode (ih hrest)
    | stop hn hnode => exact .stop hn hnode

/-- A loop whose rounds are sequential runs has its rounds at one depth. -/
theorem thetaRun_depth {pick : Region S → List NodeId} {body : Region S}
    {v : List (Tagged Val)} {s : State Part} {o : Outcome (List (Tagged Val) × State Part)}
    (h : ThetaRun asBool (RunSeq sem asBool pick body) v s o) :
    ∃ d, ThetaRun asBool (RunSeqAt sem asBool pick d body) v s o := by
  induction h with
  | done hb hc =>
    obtain ⟨d, hd⟩ := hb
    exact ⟨d, .done hd hc⟩
  | again hb hc _ ih =>
    obtain ⟨d₁, h₁⟩ := hb
    obtain ⟨d₂, h₂⟩ := ih
    exact ⟨max d₁ d₂, .again (h₁.le (Nat.le_max_left ..)) hc
      (h₂.mono fun _ _ _ h => h.le (Nat.le_max_right ..))⟩
  | stop hb =>
    obtain ⟨d, hd⟩ := hb
    exact ⟨d, .stop hd⟩

/-- A node whose sub-regions have sequential runs has them at one depth. -/
theorem NodeRun.depth {pick : Region S → List NodeId} {env : Env Val} {n : Node S}
    {s : State Part} {o : Outcome (List (Tagged Val) × State Part)}
    (h : NodeRun sem asBool (RunSeq sem asBool pick) env n s o) :
    ∃ d, NodeRun sem asBool (RunSeqAt sem asBool pick d) env n s o := by
  cases h with
  | op ha hs => exact ⟨0, .op ha hs⟩
  | opStop ha hs => exact ⟨0, .opStop ha hs⟩
  | select hc hb ho => exact ⟨0, .select hc hb ho⟩
  | gamma hc hb hbr ha hsub =>
    obtain ⟨d, hd⟩ := hsub
    exact ⟨d, .gamma hc hb hbr ha hd⟩
  | theta ha hloop =>
    obtain ⟨d, hd⟩ := thetaRun_depth hloop
    exact ⟨d, .theta ha hd⟩

/-- A list of nodes whose sub-regions have sequential runs has them at one depth. -/
theorem NodesRun.depth {pick : Region S → List NodeId} {r : Region S} {us : List NodeId}
    {env : Env Val} {s : State Part} {o : Outcome (Env Val × State Part)}
    (h : NodesRun sem asBool (RunSeq sem asBool pick) r us env s o) :
    ∃ d, NodesRun sem asBool (RunSeqAt sem asBool pick d) r us env s o := by
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons hn hnode _ ih =>
    obtain ⟨d₁, h₁⟩ := hnode.depth
    obtain ⟨d₂, h₂⟩ := ih
    exact ⟨max d₁ d₂, .cons hn (h₁.mono fun _ _ _ _ h => h.le (Nat.le_max_left ..))
      (h₂.mono fun _ _ _ _ h => h.le (Nat.le_max_right ..))⟩
  | stop hn hnode =>
    obtain ⟨d, hd⟩ := hnode.depth
    exact ⟨d, .stop hn hd⟩

/-- The run of a region along its schedule, with sequential runs of its sub-regions, is a
sequential run. -/
theorem RunSeq.of_region {pick : Region S → List NodeId} {r : Region S}
    {args : List (Tagged Val)} {s : State Part} {o : Outcome (List (Tagged Val) × State Part)}
    (h : RegionRun sem asBool (RunSeq sem asBool pick) pick r args s o) :
    RunSeq sem asBool pick r args s o := by
  cases o with
  | ok res =>
    obtain ⟨outs, s'⟩ := res
    obtain ⟨env, hnodes, hout⟩ := h
    obtain ⟨d, hd⟩ := hnodes.depth
    exact ⟨d + 1, env, hd, hout⟩
  | stop =>
    obtain ⟨d, hd⟩ := NodesRun.depth h
    exact ⟨d + 1, hd⟩
  | fault => exact h.elim

end Laws

end Region

end Sonatina
