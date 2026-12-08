import Sonatina.Plan

/-!
# Layer 1 Demand Analysis, Proceduralization (`Layer 1 → Layer 2`), and Plan Certification

Implements Milestone M2 from `ARCHITECTURE.md` (Lawrence Ch. 3):
1. **Demand algebra (`Demand`)**: Boolean demand conditions over flat pure `select` nodes
   (`never`, `always`, `branch`, `disj`) with simplification under a partial predicate
   assignment `env`, conjunction, and backward propagation (`Region.computeDemand`).
2. **General Layer 1 → Layer 2 proceduralizer (`Region.buildPlan`, `Region.proceduralize`)**:
   parameterized by a `Strategy` (`hoist`, `shareTails`, `gammaOrder`, `selectOrder`) so ONE
   unordered Layer 1 RVSDG emits:
   - Speculative / call-by-value realizations (Lawrence Figs. 3.1(b), 3.2(b)),
   - Duplicating / call-by-name realizations (Lawrence Figs. 3.1(c), 3.2(c)),
   - Call-by-need realizations with `γ`-ordering and bottom-up `∇` tail sharing (Lawrence
     Fig. 3.5(b) and §3.4.1).
   Effectful operations are never hoisted, duplicated, or skipped (enforcing `NOTES.md` N3).
3. **Constructive certified plan verifier (`Plan.verify`) + Universal soundness (`Plan.verify_sound`)**:
   - Non-strict soundness (`verify_sound_nonstrict`) requires **no `TotalPure` assumption**,
     faithfully certifying partial pure operations guarded by `select` (Lawrence App. B.7,
     Stele `div`).
   - Speculative soundness (`verify_sound_speculative`) extends any non-strict `SelectValuation`
     to a total one under `TotalPure ∧ BoolSem` (Lawrence §2.2.3).
-/

set_option autoImplicit false

namespace Sonatina

/-! ### 1. Demand conditions (Lawrence §3.3.2) -/

/-- Boolean demand condition over Layer 1 `select` node predicates. -/
inductive Demand where
  | never
  | always
  | branch (sel : NodeId) (onTrue : Demand) (onFalse : Demand)
  | disj (d₁ d₂ : Demand)
  deriving DecidableEq, Repr

namespace Demand

/-- Smart disjunction collapsing `never`, `always`, and identical branches (axiom-free). -/
def mkOr : Demand → Demand → Demand
  | .never, d => d
  | .always, _ => .always
  | .branch s t f, d₂ =>
      match d₂ with
      | .never => .branch s t f
      | .always => .always
      | .branch s' t' f' =>
          let d₁ := Demand.branch s t f
          let d₂' := Demand.branch s' t' f'
          if d₁ = d₂' then d₁ else .disj d₁ d₂'
      | .disj a b => .disj (.branch s t f) (.disj a b)
  | .disj a b, d₂ =>
      match d₂ with
      | .never => .disj a b
      | .always => .always
      | .branch s' t' f' => .disj (.disj a b) (.branch s' t' f')
      | .disj a' b' =>
          let d₁ := Demand.disj a b
          let d₂' := Demand.disj a' b'
          if d₁ = d₂' then d₁ else .disj d₁ d₂'

/-- Smart conditional collapsing equal arms (`select(P, x, x)` demands `x` unconditionally). -/
def mkBranch (sel : NodeId) (t f : Demand) : Demand :=
  if t = f then t else .branch sel t f

/-- Conjunction of two demand conditions (gating a child's demand by its parent's demand, axiom-free). -/
def conj : Demand → Demand → Demand
  | .never, _ => .never
  | .always, d => d
  | .branch sel t f, d =>
      match d with
      | .never => .never
      | .always => .branch sel t f
      | .branch s' t' f' =>
          let d' := Demand.branch s' t' f'
          mkBranch sel (t.conj d') (f.conj d')
      | .disj a b =>
          let d' := Demand.disj a b
          mkBranch sel (t.conj d') (f.conj d')
  | .disj d₁ d₂, d =>
      match d with
      | .never => .never
      | .always => .disj d₁ d₂
      | .branch s' t' f' =>
          let d' := Demand.branch s' t' f'
          mkOr (d₁.conj d') (d₂.conj d')
      | .disj a b =>
          let d' := Demand.disj a b
          mkOr (d₁.conj d') (d₂.conj d')

/-- Simplify a demand condition under a partial assignment `env` of already-tested `select` nodes. -/
def simplify (env : List (NodeId × Bool)) : Demand → Demand
  | .never => .never
  | .always => .always
  | .branch sel t f =>
      match assocLookup sel env with
      | none => mkBranch sel (t.simplify env) (f.simplify env)
      | some b => if b then t.simplify env else f.simplify env
  | .disj d₁ d₂ => mkOr (d₁.simplify env) (d₂.simplify env)

/-- Whether a demand condition is `.never`. -/
def isNever : Demand → Bool
  | .never => true
  | .always => false
  | .branch _ _ _ => false
  | .disj _ _ => false

/-- Whether a demand condition is `.always`. -/
def isAlways : Demand → Bool
  | .never => false
  | .always => true
  | .branch _ _ _ => false
  | .disj _ _ => false

end Demand

/-! ### 2. Topological sort, symbolic `select` resolution, and backward demand propagation -/

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- Constructive topological sort of `r.nodes` (returns `none` if cyclic). -/
def topoSortAux (r : Region S) : Nat → List NodeId → Option (List NodeId)
  | 0, done => some done.reverse
  | k + 1, done =>
      match r.readyNodes done with
      | [] => none
      | u :: _ => topoSortAux r k (u :: done)

def topoSort (r : Region S) : Option (List NodeId) :=
  r.topoSortAux r.nodes.length []

/-- Whether node `u` is a pure `.op` node (`S.effects o = []`). -/
def isPureOp (r : Region S) (u : NodeId) : Bool :=
  match nth? r.nodes u with
  | none => false
  | some nd =>
      match nd with
      | .op o _ _ => (S.effects o).isEmpty
      | .select _ _ _ _ => false
      | .gamma _ _ _ _ => false
      | .theta _ _ _ => false

/-- Whether node `u` is an effectful `.op` node (`S.effects o ≠ []`). -/
def isEffOp (r : Region S) (u : NodeId) : Bool :=
  match nth? r.nodes u with
  | none => false
  | some nd =>
      match nd with
      | .op o _ _ => !(S.effects o).isEmpty
      | .select _ _ _ _ => false
      | .gamma _ _ _ _ => false
      | .theta _ _ _ => false

/-- Whether node `u` is a flat pure `.select` node. -/
def isSelectNode (r : Region S) (u : NodeId) : Bool :=
  match nth? r.nodes u with
  | none => false
  | some nd =>
      match nd with
      | .op _ _ _ => false
      | .select _ _ _ _ => true
      | .gamma _ _ _ _ => false
      | .theta _ _ _ => false

/-- Resolve a `ValRef` through any `select` nodes already decided in `env` (bounded by `fuel`). -/
def resolveRef (r : Region S) (env : List (NodeId × Bool)) : Nat → ValRef → ValRef
  | 0, ref => ref
  | fuel + 1, ref =>
      match ref with
      | .arg i => .arg i
      | .res u p =>
          match nth? r.nodes u with
          | none => .res u p
          | some nd =>
              match nd with
              | .op _ _ _ => .res u p
              | .select _ _ onTrue onFalse =>
                  match assocLookup u env with
                  | none => .res u p
                  | some b =>
                      match nth? (if b then onTrue else onFalse) p with
                      | none => .res u p
                      | some ref' => resolveRef r env fuel ref'
              | .gamma _ _ _ _ => .res u p
              | .theta _ _ _ => .res u p

/-- Resolve a `ValRef` through `env`, stopping at any node already materialized in `avail`. -/
def resolveRefStop (r : Region S) (env : List (NodeId × Bool)) (avail : List NodeId) :
    Nat → ValRef → ValRef
  | 0, ref => ref
  | fuel + 1, ref =>
      match ref with
      | .arg i => .arg i
      | .res u p =>
          if avail.contains u then .res u p
          else
            match nth? r.nodes u with
            | none => .res u p
            | some nd =>
                match nd with
                | .op _ _ _ => .res u p
                | .select _ _ onTrue onFalse =>
                    match assocLookup u env with
                    | none => .res u p
                    | some b =>
                        match nth? (if b then onTrue else onFalse) p with
                        | none => .res u p
                        | some ref' => resolveRefStop r env avail fuel ref'
                | .gamma _ _ _ _ => .res u p
                | .theta _ _ _ => .res u p

/-- Look up a node's demand in an association table (defaulting to `.never`). -/
def lookupDemand (dm : List (NodeId × Demand)) (u : NodeId) : Demand :=
  match assocLookup u dm with
  | none => .never
  | some d => d

/-- Join `d` into node `u`'s entry in the demand table. -/
def addDemand (dm : List (NodeId × Demand)) (u : NodeId) (d : Demand) : List (NodeId × Demand) :=
  match dm with
  | [] => [(u, d)]
  | (v, dv) :: rest =>
      if u = v then (v, Demand.mkOr dv d) :: rest
      else (v, dv) :: addDemand rest u d

/-- Join `d` into the demand of every producer node of a list of `ValRef`s. -/
def addDemandRefs (dm : List (NodeId × Demand)) (refs : List ValRef) (d : Demand) :
    List (NodeId × Demand) :=
  refs.foldl (fun acc ref =>
    match ref with
    | .arg _ => acc
    | .res v _ => addDemand acc v d) dm

/-- Join `d` into the demand of every producer node of a list of `EffRef`s. -/
def addDemandEffs (dm : List (NodeId × Demand)) (effs : List (Eff × EffRef Eff)) (d : Demand) :
    List (NodeId × Demand) :=
  effs.foldl (fun acc p =>
    match p.2 with
    | .entry _ => acc
    | .after v _ => addDemand acc v d) dm

/-- Backward demand propagation along reverse topological order (Lawrence §3.3.3).
Does not propagate past nodes already computed in `avail` or `doneEff`. -/
def computeDemand (r : Region S) (topo : List NodeId) (env : List (NodeId × Bool))
    (avail : List NodeId) (doneEff : List NodeId) (hoist : List NodeId) :
    List (NodeId × Demand) :=
  let dm0 : List (NodeId × Demand) := addDemandRefs [] r.outVals .always
  -- Effectful ops not yet executed are unconditionally demanded
  let dm1 := (List.range r.nodes.length).foldl (fun acc u =>
    if r.isEffOp u && !(doneEff.contains u) then addDemand acc u .always else acc) dm0
  -- Hoisted pure ops (only at root `env = []`) are treated as unconditionally demanded
  let dm2 :=
    match env with
    | [] => hoist.foldl (fun acc u =>
        if r.isPureOp u && !(avail.contains u) then addDemand acc u .always else acc) dm1
    | _ :: _ => dm1
  -- Propagate backward along `topo.reverse`
  topo.reverse.foldl (fun acc u =>
    if avail.contains u || doneEff.contains u then acc
    else
      let du := (lookupDemand acc u).simplify env
      if du.isNever then acc
      else
        match nth? r.nodes u with
        | none => acc
        | some nd =>
            match nd with
            | .op _ vs es =>
                addDemandEffs (addDemandRefs acc vs du) es du
            | .select _ cond onTrue onFalse =>
                match assocLookup u env with
                | none =>
                    let acc1 := addDemandRefs acc [cond] du
                    let acc2 := addDemandRefs acc1 onTrue (du.conj (.branch u .always .never))
                    addDemandRefs acc2 onFalse (du.conj (.branch u .never .always))
                | some b =>
                    if b then addDemandRefs acc onTrue du
                    else addDemandRefs acc onFalse du
            | .gamma _ _ _ _ => acc
            | .theta _ _ _ => acc) dm2

/-! ### 3. General Layer 1 → Layer 2 Proceduralizer -/

/-- Proceduralization strategy from unordered Layer 1 RVSDG to Layer 2 `Plan` / `WiringDiagram`. -/
structure Strategy where
  /-- Pure `.op` nodes to speculate eagerly before branching (non-pure nodes are ignored). -/
  hoist       : List NodeId := []
  /-- Whether to bottom-up hash-cons identical continuations (`∇` tail sharing). -/
  shareTails  : Bool := true
  /-- `true`: Lawrence's demand-driven `γ`-ordering (call-by-need);
      `false`: independent per-`select` sequentialization (Fig. 3.2(b) / 3.2(c)). -/
  gammaOrder  : Bool := true
  /-- Preferred predicate ordering over `select` `NodeId`s (dominant predicate first). -/
  selectOrder : List NodeId := []
  deriving DecidableEq, Repr

/-- Convenience presets matching Lawrence Table 3.1. -/
def Strategy.speculative (hoist : List NodeId) (gammaOrder : Bool := true)
    (selectOrder : List NodeId := []) : Strategy :=
  { hoist := hoist, shareTails := true, gammaOrder := gammaOrder, selectOrder := selectOrder }

def Strategy.duplicating (gammaOrder : Bool := true)
    (selectOrder : List NodeId := []) : Strategy :=
  { hoist := [], shareTails := false, gammaOrder := gammaOrder, selectOrder := selectOrder }

def Strategy.callByNeed (selectOrder : List NodeId := []) : Strategy :=
  { hoist := [], shareTails := true, gammaOrder := true, selectOrder := selectOrder }

/-- Allocate a `PlanNode` in the bottom-up node table, hash-consing when `shareTails = true`. -/
def allocPlanNode (shareTails : Bool) (nodes : List (PlanNode S)) (nd : PlanNode S) :
    PlanId × List (PlanNode S) :=
  if shareTails then
    match indexOf? nd nodes with
    | some j => (j, nodes)
    | none => (nodes.length, nodes ++ [nd])
  else
    (nodes.length, nodes ++ [nd])

/-- Check whether a `ValRef` is currently available (region argument or node in `avail`/`doneEff`). -/
def isRefReady (r : Region S) (env : List (NodeId × Bool)) (avail doneEff : List NodeId)
    (ref : ValRef) : Bool :=
  match r.resolveRefStop env avail (r.nodes.length + 1) ref with
  | .arg _ => true
  | .res v _ => avail.contains v || doneEff.contains v

/-- Check whether an `.op` node `u` is ready to schedule under `(env, avail, doneEff)`. -/
def isOpReady (r : Region S) (env : List (NodeId × Bool)) (avail doneEff : List NodeId)
    (u : NodeId) : Bool :=
  if avail.contains u || doneEff.contains u then false
  else
    match nth? r.nodes u with
    | none => false
    | some nd =>
        match nd with
        | .op _ vs es =>
            (vs.all (r.isRefReady env avail doneEff)) &&
            (es.all fun p =>
              match p.2 with
              | .entry _ => true
              | .after v _ => doneEff.contains v)
        | .select _ _ _ _ => false
        | .gamma _ _ _ _ => false
        | .theta _ _ _ => false

/-- Check whether a `.select` node `sel` is unresolved, unconditionally demanded (`.always`),
and has a ready condition (so branching on `sel` never speculates an undemanded `select`!). -/
def isSelectReady (r : Region S) (env : List (NodeId × Bool)) (avail doneEff : List NodeId)
    (dm : List (NodeId × Demand)) (sel : NodeId) : Bool :=
  if avail.contains sel then false
  else
    match assocLookup sel env with
    | some _ => false
    | none =>
        if !((lookupDemand dm sel).simplify env).isAlways then false
        else
          match nth? r.nodes sel with
          | none => false
          | some nd =>
              match nd with
              | .op _ _ _ => false
              | .select _ cond _ _ => r.isRefReady env avail doneEff cond
              | .gamma _ _ _ _ => false
              | .theta _ _ _ => false

/-- Pick the first element of `cands` satisfying `pred`. -/
def findFirst {α : Type} (pred : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if pred x then some x else findFirst pred xs

/-- Attach value-coalescing bindings onto a `PlanTarget`. -/
def attachBindings (bindings : List (ValRef × ValRef)) : PlanTarget → PlanTarget
  | .exit outs => .exit (outs.map (applyBindings bindings))
  | .node j existing =>
      let composed := existing.map fun p => (p.1, applyBindings bindings p.2)
      .node j (composed ++ bindings)

/-- Materialize any already-decided `select` node in `env` whose chosen branch values are all
already available, returning `(newEnv, newAvail, bindings)` so subsequent branches can tail-share! -/
def materializeResolved (r : Region S) (env : List (NodeId × Bool)) (avail doneEff : List NodeId) :
    List (NodeId × Bool) × List NodeId × List (ValRef × ValRef) :=
  env.foldl (fun (accEnv, accAvail, accBinds) pair =>
    let sel := pair.1
    let b := pair.2
    if accAvail.contains sel then (accEnv, accAvail, accBinds)
    else
      match nth? r.nodes sel with
      | none => (pair :: accEnv, accAvail, accBinds)
      | some nd =>
          match nd with
          | .select _ _ onTrue onFalse =>
              let chosen := (if b then onTrue else onFalse).map
                (r.resolveRefStop env accAvail (r.nodes.length + 1))
              if chosen.all (fun ref =>
                match ref with
                | .arg _ => true
                | .res v _ => accAvail.contains v || doneEff.contains v) then
                let newBinds := (List.range chosen.length).map fun p =>
                  (ValRef.res sel p, nthD chosen p (ValRef.arg 0))
                (accEnv, sel :: accAvail, accBinds ++ newBinds)
              else
                (pair :: accEnv, accAvail, accBinds)
          | .op _ _ _ => (pair :: accEnv, accAvail, accBinds)
          | .gamma _ _ _ _ => (pair :: accEnv, accAvail, accBinds)
          | .theta _ _ _ => (pair :: accEnv, accAvail, accBinds)) ([], avail, [])

/-- Mode 1 (`gammaOrder = true`): demand-driven proceduralizer with `γ`-ordering, optional
pure speculation (`hoist`), canonical `select` materialization, and bottom-up `∇` tail sharing. -/
def buildPlanDemand (r : Region S) (topo : List NodeId) (st : Strategy) :
    Nat → List (NodeId × Bool) → List NodeId → List NodeId → List (PlanNode S) →
    Option (PlanTarget × List (PlanNode S))
  | 0, _, _, _, _ => none
  | fuel + 1, env, avail, doneEff, planNodes =>
      let dm := r.computeDemand topo env avail doneEff st.hoist
      -- Step 1: Pick any ready `.op` whose simplified demand is `.always`
      let readyAlwaysOp := findFirst (fun u =>
        r.isOpReady env avail doneEff u && ((lookupDemand dm u).simplify env).isAlways) topo
      match readyAlwaysOp with
      | some u =>
          let (avail', doneEff') :=
            if r.isEffOp u then (avail, u :: doneEff) else (u :: avail, doneEff)
          match buildPlanDemand r topo st fuel env avail' doneEff' planNodes with
          | none => none
          | some (nextTgt, nodes1) =>
              let (pid, nodes2) := allocPlanNode st.shareTails nodes1 (.op u nextTgt)
              some (.node pid [], nodes2)
      | none =>
          -- Step 2: Materialize resolved `select`s whose values are already computed (for `∇` sharing)
          let (envM, availM, matBinds) :=
            if st.shareTails then r.materializeResolved env avail doneEff
            else (env, avail, [])
          let dmM := r.computeDemand topo envM availM doneEff st.hoist
          let selPriority := dedupList (st.selectOrder ++ topo)
          let readySel := findFirst (r.isSelectReady envM availM doneEff dmM) selPriority
          match readySel with
          | some sel =>
              match nth? r.nodes sel with
              | none => none
              | some nd =>
                  match nd with
                  | .select _ cond _ _ =>
                      let condRes := r.resolveRefStop envM availM (r.nodes.length + 1) cond
                      match buildPlanDemand r topo st fuel ((sel, true) :: envM) availM doneEff planNodes with
                      | none => none
                      | some (tTgt, nodes1) =>
                          match buildPlanDemand r topo st fuel ((sel, false) :: envM) availM doneEff nodes1 with
                          | none => none
                          | some (fTgt, nodes2) =>
                              let (pid, nodes3) :=
                                allocPlanNode st.shareTails nodes2 (.branch sel condRes tTgt fTgt)
                              some (attachBindings matBinds (.node pid []), nodes3)
                  | .op _ _ _ => none
                  | .gamma _ _ _ _ => none
                  | .theta _ _ _ => none
          | none =>
              -- Step 3: All demanded ops & selects are resolved; exit with resolved outputs!
              let outs := r.outVals.map (r.resolveRefStop env avail (r.nodes.length + 1))
              some (.exit outs, planNodes)

/-- Pure ancestor ops of `targets` (in topological order) not yet in `avail` or `doneEff`. -/
def pureDepsFor (r : Region S) (topo : List NodeId) (avail doneEff : List NodeId)
    (targets : List ValRef) : List NodeId :=
  let dm0 := addDemandRefs [] targets .always
  let dm := topo.reverse.foldl (fun acc u =>
    if avail.contains u || doneEff.contains u then acc
    else if (lookupDemand acc u).isNever then acc
    else
      match nth? r.nodes u with
      | none => acc
      | some nd =>
          match nd with
          | .op o vs _ =>
              if (S.effects o).isEmpty then addDemandRefs acc vs .always else acc
          | .select _ _ _ _ => acc
          | .gamma _ _ _ _ => acc
          | .theta _ _ _ => acc) dm0
  topo.filter fun u =>
    r.isPureOp u && !(avail.contains u) && !(lookupDemand dm u).isNever

/-- Wrap a `PlanTarget` with a sequence of `.op` nodes `ops` (in execution order). -/
def wrapOps (shareTails : Bool) :
    List NodeId → PlanTarget → List (PlanNode S) → PlanTarget × List (PlanNode S)
  | [], tgt, nodes => (tgt, nodes)
  | u :: rest, tgt, nodes =>
      let (innerTgt, nodes1) := wrapOps shareTails rest tgt nodes
      let (pid, nodes2) := allocPlanNode shareTails nodes1 (.op u innerTgt)
      (.node pid [], nodes2)

/-- Mode 2 (`gammaOrder = false`): independent per-`select` sequentialization (Lawrence
Figs. 3.2(b) and 3.2(c)), emitting a single shared continuation after each `select`. -/
def buildPlanPerSelectAux (r : Region S) (topo : List NodeId) (st : Strategy) :
    List NodeId → List NodeId → List NodeId → List (PlanNode S) →
    Option (PlanTarget × List (PlanNode S))
  | [], avail, doneEff, nodes =>
      -- Schedule any remaining pure/effectful ops demanded by `r.outVals`
      let dm := r.computeDemand topo [] avail doneEff []
      let remOps := topo.filter fun u =>
        !(avail.contains u) && !(doneEff.contains u) &&
        !(r.isSelectNode u) && !(lookupDemand dm u).isNever
      some (wrapOps st.shareTails remOps (.exit r.outVals) nodes)
  | sel :: restSels, avail, doneEff, nodes =>
      match nth? r.nodes sel with
      | none => none
      | some nd =>
          match nd with
          | .select _ cond onTrue onFalse =>
              -- Compute pure deps of `cond` first (if not already in `avail`)
              let condOps := r.pureDepsFor topo avail doneEff [cond]
              let availAfterCond := condOps ++ avail
              -- Build ONE shared continuation for `restSels` with `sel` now available!
              match buildPlanPerSelectAux r topo st restSels (sel :: availAfterCond) doneEff nodes with
              | none => none
              | some (contTgt, nodes1) =>
                  let tOps := r.pureDepsFor topo availAfterCond doneEff onTrue
                  let fOps := r.pureDepsFor topo availAfterCond doneEff onFalse
                  let tBinds := (List.range onTrue.length).map fun p =>
                    (ValRef.res sel p, nthD onTrue p (ValRef.arg 0))
                  let fBinds := (List.range onFalse.length).map fun p =>
                    (ValRef.res sel p, nthD onFalse p (ValRef.arg 0))
                  let (tTgt, nodes2) :=
                    wrapOps st.shareTails tOps (attachBindings tBinds contTgt) nodes1
                  let (fTgt, nodes3) :=
                    wrapOps st.shareTails fOps (attachBindings fBinds contTgt) nodes2
                  let (brId, nodes4) :=
                    allocPlanNode st.shareTails nodes3 (.branch sel cond tTgt fTgt)
                  some (wrapOps st.shareTails condOps (.node brId []) nodes4)
          | .op _ _ _ => buildPlanPerSelectAux r topo st restSels avail doneEff nodes
          | .gamma _ _ _ _ => none
          | .theta _ _ _ => none

/-- Build a symbolic Layer 2 `Plan S` from an unordered Layer 1 region `r` under `st`. -/
def buildPlan (r : Region S) (st : Strategy) : Option (Plan S) :=
  match r.topoSort with
  | none => none
  | some topo =>
      if st.gammaOrder then
        let fuel := (r.nodes.length + 1) * (r.nodes.length + 2)
        match r.buildPlanDemand topo st fuel [] [] [] [] with
        | none => none
        | some (entry, nodes) => some ⟨nodes, entry⟩
      else
        -- Compute hoisted pure ops (and their pure dependencies!) upfront
        let hoistPure := st.hoist.filter r.isPureOp
        let hoistRefs := hoistPure.map fun u => ValRef.res u 0
        let prefixOps := r.pureDepsFor topo [] [] hoistRefs
        -- Select order: respect `st.selectOrder` among all `select` nodes in `r`
        let allSels := topo.filter r.isSelectNode
        let orderedSels :=
          (dedupList (st.selectOrder ++ allSels)).filter fun u => allSels.contains u
        match r.buildPlanPerSelectAux topo st orderedSels prefixOps [] [] with
        | none => none
        | some (bodyTgt, nodes1) =>
            let (entry, nodes2) := wrapOps st.shareTails prefixOps bodyTgt nodes1
            some ⟨nodes2, entry⟩

/-- Compile an unordered Layer 1 region `r` into a concrete Layer 2 `WiringDiagram S`
under strategy `st`. -/
def proceduralize (r : Region S) (boolTy : Ty) (st : Strategy) : Option (WiringDiagram S) :=
  match r.buildPlan st with
  | none => none
  | some plan => plan.toWiring r boolTy

/-! ### 4. Constructive Plan Verifier (`Plan.verify`) & Universal Soundness -/

/-- Refs that are actively demanded from `r.outVals` (and effectful ops) along the taken arms of
`env`. Every ref in this set is guaranteed to be defined in ANY non-strict `SelectValuation`
agreeing with `env` — without needing `TotalPure`! -/
def activeDemandedStep (r : Region S) (env : List (NodeId × Bool)) (refs : List ValRef) :
    List ValRef :=
  let extra := refs.flatMap fun ref =>
    match ref with
    | .arg _ => []
    | .res u _ =>
        match nth? r.nodes u with
        | none => []
        | some nd =>
            match nd with
            | .op _ vs _ => vs
            | .select _ cond onTrue onFalse =>
                match assocLookup u env with
                | none => [cond]
                | some true => cond :: onTrue
                | some false => cond :: onFalse
            | .gamma _ _ _ _ => []
            | .theta _ _ _ => []
  dedupList (refs ++ extra)

def activeDemandedIter (r : Region S) (env : List (NodeId × Bool)) :
    Nat → List ValRef → List ValRef
  | 0, refs => refs
  | k + 1, refs => activeDemandedIter r env k (r.activeDemandedStep env refs)

def activeDemandedRefs (r : Region S) (env : List (NodeId × Bool)) : List ValRef :=
  let effRefs := (List.range r.nodes.length).flatMap fun u =>
    match nth? r.nodes u with
    | none => []
    | some nd =>
        match nd with
        | .op o vs _ => if (S.effects o).isEmpty then [] else vs
        | .select _ _ _ _ => []
        | .gamma _ _ _ _ => []
        | .theta _ _ _ => []
  r.activeDemandedIter env r.nodes.length (dedupList (r.outVals ++ effRefs))

/-- Whether node `u` has at least one output port in `activeDemandedRefs r env`. -/
def isNodeDemanded (r : Region S) (env : List (NodeId × Bool)) (u : NodeId) : Bool :=
  (r.activeDemandedRefs env).any fun ref =>
    match ref with
    | .arg _ => false
    | .res v _ => v = u

end Region

namespace Plan

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- Check that a `PlanTarget` respects a strict upper bound `bound`. -/
def checkTargetLt (bound : Nat) : PlanTarget → Bool
  | .exit _ => true
  | .node k _ => decide (k < bound)

/-- Constructive boolean checker for `Plan.WellFormed r plan` (axiom-free). -/
def checkWF (r : Region S) (plan : Plan S) : Bool :=
  let layout := plan.computeLive r
  let initCtx := (List.range r.inVals.length).map ValRef.arg
  let nodesOk := (List.range plan.nodes.length).all fun i =>
    match nth? plan.nodes i with
    | none => false
    | some nd =>
        match nd with
        | .op u next =>
            (match nth? r.nodes u with
             | none => false
             | some rnd =>
                 match rnd with
                 | .op _ _ _ => true
                 | .select _ _ _ _ => false
                 | .gamma _ _ _ _ => false
                 | .theta _ _ _ => false) &&
            checkTargetLt i next
        | .branch _ _ onTrue onFalse =>
            checkTargetLt i onTrue && checkTargetLt i onFalse
  let entryLtOk := checkTargetLt plan.nodes.length plan.entry
  let entryLiveOk := (targetLive layout plan.entry).all fun ref => initCtx.contains ref
  let bpTypedOk := layout.all fun pair => pair.1.all fun ref => (r.valRefType? ref).isSome
  nodesOk && entryLtOk && entryLiveOk && bpTypedOk

/-- Check that `r1` and `r2` resolve to the same `ValRef` under `env`. -/
def refsEqUnder (r : Region S) (env : List (NodeId × Bool)) (r1 r2 : ValRef) : Bool :=
  let fuel := r.nodes.length + 1
  r.resolveRef env fuel r1 = r.resolveRef env fuel r2

/-- Check that two lists of `ValRef`s are pointwise equivalent under `env` (axiom-free). -/
def refListsEqUnder (r : Region S) (env : List (NodeId × Bool)) :
    List ValRef → List ValRef → Bool
  | [], ys =>
      match ys with
      | [] => true
      | _ :: _ => false
  | x :: xs, ys =>
      match ys with
      | [] => false
      | y :: ys' => refsEqUnder r env x y && refListsEqUnder r env xs ys'

/-- Check whether any node `w ∈ doneEff` consumes `(e, .after u e)`. -/
def anyDoneConsumes [DecidableEq Eff] (r : Region S) (doneEff : List NodeId) (u : NodeId) : Bool :=
  doneEff.any fun w =>
    match nth? r.nodes w with
    | none => false
    | some nd =>
        match nd with
        | .op _ _ es =>
            es.any fun p =>
              match p.2 with
              | .entry _ => false
              | .after v e' => v = u && p.1 = e'
        | .select _ _ _ _ => false
        | .gamma _ _ _ _ => false
        | .theta _ _ _ => false

/-- Constructive static semantic verifier for a `PlanTarget` (axiom-free).
Verifies every path of `plan` against `r`, checking:
- Acyclicity (`TargetLt bound`),
- Edge binding validity (`resolveRef r env k = resolveRef r env v`),
- Live bypass definedness (every bypass ref in `defRefs` when `allowSpec = false`),
- Linear effect ordering & completeness (every effectful op runs once in valid order),
- Non-speculation when `allowSpec = false` (only demanded pure ops & selects execute!). -/
def verifyTarget [DecidableEq Eff] (r : Region S) (plan : Plan S)
    (layout : List (List ValRef × List ValRef)) (allowSpec : Bool) :
    Nat → List (NodeId × Bool) → List ValRef → List NodeId → PlanTarget → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, env, defRefs, doneEff, tgt =>
      match tgt with
      | .exit outs =>
          let outsOk := refListsEqUnder r env outs r.outVals
          let effsComplete := (List.range r.nodes.length).all fun u =>
            !(r.isEffOp u) || doneEff.contains u
          outsOk && effsComplete
      | .node j bindings =>
          let bindsOk := bindings.all fun p => refsEqUnder r env p.1 p.2
          let bp := (nthD layout j ([], [])).1
          let bpOk := allowSpec || bp.all fun ref => defRefs.contains (applyBindings bindings ref)
          if !(bindsOk && bpOk) then false
          else
            match nth? plan.nodes j with
            | none => false
            | some nd =>
                match nd with
                | .op u next =>
                    match nth? r.nodes u with
                    | none => false
                    | some rnd =>
                        match rnd with
                        | .op o _ es =>
                            let defRefs' := dedupList (defRefs ++ r.nodeOutRefs u)
                            if (S.effects o).isEmpty then
                              let demOk := allowSpec || r.isNodeDemanded env u
                              demOk && verifyTarget r plan layout allowSpec fuel env defRefs' doneEff next
                            else
                              let freshOk := !(doneEff.contains u)
                              let depsOk := es.all fun p =>
                                match p.2 with
                                | .entry _ => true
                                | .after v _ => doneEff.contains v
                              let noConsOk := !(anyDoneConsumes r doneEff u)
                              freshOk && depsOk && noConsOk &&
                              verifyTarget r plan layout allowSpec fuel env defRefs' (u :: doneEff) next
                        | .select _ _ _ _ => false
                        | .gamma _ _ _ _ => false
                        | .theta _ _ _ => false
                | .branch sel cond onTrue onFalse =>
                    match nth? r.nodes sel with
                    | none => false
                    | some rnd =>
                        match rnd with
                        | .select outTys c _ _ =>
                            let condOk := refsEqUnder r env cond c
                            let selDemOk := allowSpec || r.isNodeDemanded env sel
                            let selOutRefs := (List.range outTys.length).map (ValRef.res sel)
                            let defRefs' := dedupList (defRefs ++ selOutRefs)
                            condOk && selDemOk &&
                            verifyTarget r plan layout allowSpec fuel ((sel, true) :: env) defRefs' doneEff onTrue &&
                            verifyTarget r plan layout allowSpec fuel ((sel, false) :: env) defRefs' doneEff onFalse
                        | .op _ _ _ => false
                        | .gamma _ _ _ _ => false
                        | .theta _ _ _ => false

/-- Complete constructive static certification of a `Plan` against Layer 1 region `r`. -/
def verify [DecidableEq Eff] (r : Region S) (plan : Plan S) (allowSpec : Bool) : Bool :=
  let layout := plan.computeLive r
  let initRefs := (List.range r.inVals.length).map ValRef.arg
  plan.checkWF r &&
  verifyTarget r plan layout allowSpec (plan.nodes.length + 1) [] initRefs [] plan.entry

/-! ### 5. Soundness Proofs of `Plan.verify` (in `Prop`) -/

section VerifySoundness

theorem checkTargetLt_sound {bound : Nat} {tgt : PlanTarget} (h : checkTargetLt bound tgt = true) :
    TargetLt bound tgt := by
  cases tgt with
  | exit _ => trivial
  | node k _ =>
    simp only [checkTargetLt, decide_eq_true_eq] at h
    exact h

theorem checkWF_sound {r : Region S} {plan : Plan S} (h : plan.checkWF r = true) :
    plan.WellFormed r := by
  unfold checkWF at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hnodes, hentryLt⟩, hentryLive⟩, hbpTyped⟩
  refine ⟨?_, checkTargetLt_sound hentryLt, ?_, ?_⟩
  · intro i nd hnd
    have hi : i < plan.nodes.length := (List.getElem?_eq_some_iff.mp hnd).1
    have hmem : i ∈ List.range plan.nodes.length := List.mem_range.mpr hi
    have hi_ok := List.all_eq_true.mp hnodes i hmem
    simp only [nth?_eq_getElem?, hnd] at hi_ok
    cases nd with
    | op u next =>
      simp only [Bool.and_eq_true] at hi_ok
      refine ⟨?_, checkTargetLt_sound hi_ok.2⟩
      cases hru : r.nodes[u]? with
      | none => simp [hru] at hi_ok
      | some rnd =>
        cases rnd with
        | op o vs es => exact ⟨o, vs, es, rfl⟩
        | select _ _ _ _ => simp [hru] at hi_ok
        | gamma _ _ _ _ => simp [hru] at hi_ok
        | theta _ _ _ => simp [hru] at hi_ok
    | branch sel cond onTrue onFalse =>
      simp only [Bool.and_eq_true] at hi_ok
      exact ⟨checkTargetLt_sound hi_ok.1, checkTargetLt_sound hi_ok.2⟩
  · intro ref href
    exact List.contains_iff_mem.mp (List.all_eq_true.mp hentryLive ref href)
  · intro i bp args hlay ref href
    have hmem : (bp, args) ∈ plan.computeLive r := List.mem_of_getElem? hlay
    exact List.all_eq_true.mp (List.all_eq_true.mp hbpTyped (bp, args) hmem) ref href

/-- Consistency between a symbolic branch assignment `env` and a declarative `SelectValuation`. -/
def EnvConsistent {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀)
    (env : List (NodeId × Bool)) : Prop :=
  ∀ sel b, assocLookup sel env = some b →
    ∃ outTys c ts fs cVal,
      r.nodes[sel]? = some (.select outTys c ts fs) ∧
      val.valOf c = some cVal ∧
      asBool cVal = some b ∧
      ∀ p, val.valOf (.res sel p) =
        (match (if b then ts else fs)[p]? with
         | some ref' => val.valOf ref'
         | none => none)

theorem resolveRef_valOf {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    {env : List (NodeId × Bool)} (henv : EnvConsistent val env)
    (fuel : Nat) (ref : ValRef) :
    val.valOf (r.resolveRef env fuel ref) = val.valOf ref := by
  induction fuel generalizing ref with
  | zero => rfl
  | succ k ih =>
    cases ref with
    | arg i => rfl
    | res u p =>
      simp only [Region.resolveRef, nth?_eq_getElem?]
      cases hnu : r.nodes[u]? with
      | none => rfl
      | some nd =>
        cases nd with
        | op _ _ _ => rfl
        | gamma _ _ _ _ => rfl
        | theta _ _ _ => rfl
        | select outTys c ts fs =>
          cases hlu : assocLookup u env with
          | none => rfl
          | some b =>
            rcases henv u b hlu with ⟨outTys', c', ts', fs', _, hnu', _, _, hval_eq⟩
            rw [hnu] at hnu'
            injection hnu' with heq
            injection heq with _ _ hts hfs
            subst hts; subst hfs
            cases href' : (if b then ts else fs)[p]? with
            | none =>
              dsimp only
              simp only [href']
            | some ref' =>
              dsimp only
              simp only [href']
              rw [ih ref', hval_eq p, href']

theorem refsEqUnder_valOf {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    {env : List (NodeId × Bool)} (henv : EnvConsistent val env)
    {r1 r2 : ValRef} (h : refsEqUnder r env r1 r2 = true) :
    val.valOf r1 = val.valOf r2 := by
  simp only [refsEqUnder, decide_eq_true_eq] at h
  rw [← resolveRef_valOf henv (r.nodes.length + 1) r1,
      ← resolveRef_valOf henv (r.nodes.length + 1) r2, h]

theorem refListsEqUnder_mapM {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    {env : List (NodeId × Bool)} (henv : EnvConsistent val env)
    {xs ys : List ValRef} (h : refListsEqUnder r env xs ys = true) :
    xs.mapM val.valOf = ys.mapM val.valOf := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [refListsEqUnder] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [refListsEqUnder] at h
    | cons y ys =>
      simp only [refListsEqUnder, Bool.and_eq_true] at h
      simp only [List.mapM_cons, bind, Option.bind, refsEqUnder_valOf henv h.1, ih h.2]

theorem activeDemandedStep_defined {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    {env : List (NodeId × Bool)} (henv : EnvConsistent val env)
    {refs : List ValRef} (hdef : ∀ ref ∈ refs, (val.valOf ref).isSome) :
    ∀ ref ∈ r.activeDemandedStep env refs, (val.valOf ref).isSome := by
  intro ref href
  simp only [Region.activeDemandedStep, mem_dedupList_iff, List.mem_append, List.mem_flatMap] at href
  cases href with
  | inl h => exact hdef ref h
  | inr h =>
    rcases h with ⟨parent, hparent, hchild⟩
    have hpdef := hdef parent hparent
    cases parent with
    | arg _ => simp at hchild
    | res u p =>
      simp only [nth?_eq_getElem?] at hchild
      cases hnu : r.nodes[u]? with
      | none => simp [hnu] at hchild
      | some nd =>
        simp only [hnu] at hchild
        cases nd with
        | op o vs es =>
          rcases val.op_eq u o vs es hnu (Or.inr ⟨p, hpdef⟩) with ⟨vIn, _, _, _, hvIn, _⟩
          exact Region.mapM_mem_isSome hvIn hchild
        | select outTys c ts fs =>
          rcases val.select_eq u outTys c ts fs hnu ⟨p, hpdef⟩ with ⟨cVal, b, hc, hb, hT, hF⟩
          cases hlu : assocLookup u env with
          | none =>
            simp only [hlu, List.mem_singleton] at hchild
            subst hchild; simp [hc]
          | some b' =>
            rcases henv u b' hlu with ⟨outTys', c', ts', fs', cVal', hnu', hc', hb', _⟩
            rw [hnu] at hnu'
            injection hnu' with heq; injection heq with _ hc_eq _ _
            subst hc_eq
            rw [hc] at hc'; injection hc' with hcval; subst hcval
            rw [hb] at hb'; injection hb' with hb_eq; subst hb_eq
            cases b with
            | true =>
              simp only [hlu, List.mem_cons] at hchild
              cases hchild with
              | inl heq => subst heq; simp [hc]
              | inr hmem =>
                rcases hT rfl with ⟨vOut, hvOut, _⟩
                exact Region.mapM_mem_isSome hvOut hmem
            | false =>
              simp only [hlu, List.mem_cons] at hchild
              cases hchild with
              | inl heq => subst heq; simp [hc]
              | inr hmem =>
                rcases hF rfl with ⟨vOut, hvOut, _⟩
                exact Region.mapM_mem_isSome hvOut hmem
        | gamma _ _ _ _ => simp at hchild
        | theta _ _ _ => simp at hchild

theorem activeDemandedRefs_defined {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals resVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    (hout : r.outVals.mapM val.valOf = some resVals)
    {env : List (NodeId × Bool)} (henv : EnvConsistent val env) :
    ∀ ref ∈ r.activeDemandedRefs env, (val.valOf ref).isSome := by
  have hbase : ∀ ref ∈ dedupList (r.outVals ++ (List.range r.nodes.length).flatMap fun u =>
      match nth? r.nodes u with
      | none => []
      | some nd =>
          match nd with
          | .op o vs _ => if (S.effects o).isEmpty then [] else vs
          | .select _ _ _ _ => []
          | .gamma _ _ _ _ => []
          | .theta _ _ _ => []), (val.valOf ref).isSome := by
    intro ref href
    simp only [mem_dedupList_iff, List.mem_append, List.mem_flatMap] at href
    cases href with
    | inl h => exact Region.mapM_mem_isSome hout h
    | inr h =>
      rcases h with ⟨u, _, hmem⟩
      simp only [nth?_eq_getElem?] at hmem
      cases hnu : r.nodes[u]? with
      | none => simp [hnu] at hmem
      | some nd =>
        simp only [hnu] at hmem
        cases nd with
        | op o vs es =>
          by_cases hemp : (S.effects o).isEmpty = true
          · simp [hemp] at hmem
          · have hne : S.effects o ≠ [] := by
              intro hnil; apply hemp; simp [hnil]
            simp only [Bool.eq_false_iff.mpr hemp, Bool.false_eq_true, ↓reduceIte] at hmem
            rcases val.op_eq u o vs es hnu (Or.inl hne) with ⟨vIn, _, _, _, hvIn, _⟩
            exact Region.mapM_mem_isSome hvIn hmem
        | select _ _ _ _ => simp at hmem
        | gamma _ _ _ _ => simp at hmem
        | theta _ _ _ => simp at hmem
  have hiter : ∀ k refs, (∀ ref ∈ refs, (val.valOf ref).isSome) →
      ∀ ref ∈ r.activeDemandedIter env k refs, (val.valOf ref).isSome := by
    intro k
    induction k with
    | zero => intro refs hr; exact hr
    | succ k ih =>
      intro refs hr
      exact ih _ (activeDemandedStep_defined henv hr)
  exact hiter r.nodes.length _ hbase

theorem isNodeDemanded_defined {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals resVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    (hout : r.outVals.mapM val.valOf = some resVals)
    {env : List (NodeId × Bool)} (henv : EnvConsistent val env)
    {u : NodeId} (hdem : r.isNodeDemanded env u = true) :
    ∃ p, (val.valOf (.res u p)).isSome := by
  simp only [Region.isNodeDemanded, List.any_eq_true] at hdem
  rcases hdem with ⟨ref, hmem, hmatch⟩
  cases ref with
  | arg _ => simp at hmatch
  | res v p =>
    simp only [decide_eq_true_eq] at hmatch
    subst hmatch
    exact ⟨p, activeDemandedRefs_defined hout henv (.res v p) hmem⟩

theorem envConsistent_cons {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    {env : List (NodeId × Bool)} (henv : EnvConsistent val env)
    {sel : NodeId} {outTys : List Ty} {c : ValRef} {ts fs : List ValRef}
    {cVal : Tagged Val} {b : Bool}
    (hnd : r.nodes[sel]? = some (.select outTys c ts fs))
    (hc : val.valOf c = some cVal)
    (hb : asBool cVal = some b)
    (hres : ∀ p, val.valOf (.res sel p) =
      match (if b then ts else fs)[p]? with
      | some ref' => val.valOf ref'
      | none => none) :
    EnvConsistent val ((sel, b) :: env) := by
  intro sel' b' hlu
  unfold assocLookup at hlu
  by_cases heq : sel' = sel
  · subst heq
    simp only [↓reduceIte, Option.some.injEq] at hlu
    subst hlu
    exact ⟨outTys, c, ts, fs, cVal, hnd, hc, hb, hres⟩
  · simp only [heq, ↓reduceIte] at hlu
    exact henv sel' b' hlu

/-- Extract the branch equation of a defined `select` node in `EnvConsistent` form. -/
theorem select_branch_eq {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀)
    {sel : NodeId} {outTys : List Ty} {c : ValRef} {ts fs : List ValRef}
    (hnd : r.nodes[sel]? = some (.select outTys c ts fs))
    (hdef : ∃ p, (val.valOf (.res sel p)).isSome) :
    ∃ cVal b,
      val.valOf c = some cVal ∧
      asBool cVal = some b ∧
      (∀ p, val.valOf (.res sel p) =
        match (if b then ts else fs)[p]? with
        | some ref' => val.valOf ref'
        | none => none) := by
  rcases val.select_eq sel outTys c ts fs hnd hdef with ⟨cVal, b, hc, hb, hT, hF⟩
  refine ⟨cVal, b, hc, hb, ?_⟩
  cases b with
  | true =>
    rcases hT rfl with ⟨vOut, hvOut_m, hvOut_eq⟩
    intro p
    simp only [↓reduceIte]
    cases hget : ts[p]? with
    | none =>
      have hge : ts.length ≤ p := List.getElem?_eq_none_iff.mp hget
      have hlen := Region.mapM_length hvOut_m
      rw [hvOut_eq p, List.getElem?_eq_none_iff.mpr (by omega)]
    | some ref' =>
      rw [hvOut_eq p, Region.mapM_getElem? hvOut_m hget]
  | false =>
    rcases hF rfl with ⟨vOut, hvOut_m, hvOut_eq⟩
    intro p
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hget : fs[p]? with
    | none =>
      have hge : fs.length ≤ p := List.getElem?_eq_none_iff.mp hget
      have hlen := Region.mapM_length hvOut_m
      rw [hvOut_eq p, List.getElem?_eq_none_iff.mpr (by omega)]
    | some ref' =>
      rw [hvOut_eq p, Region.mapM_getElem? hvOut_m hget]

/-- Core verification theorem: if `verifyTarget` succeeds on `plan` and either `allowSpec = false`
or `val` is total on every well-typed ref, then `ValidTarget` holds! -/
theorem verifyTarget_sound {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {asBool : Tagged Val → Option Bool}
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {plan : Plan S} (hpwf : plan.WellFormed r)
    {argVals resVals : List (Tagged Val)} {s₀ : State Part}
    (hargs : TypedVals r.inVals argVals)
    (val : Region.SelectValuation sem asBool r argVals s₀)
    (hout : r.outVals.mapM val.valOf = some resVals)
    {allowSpec : Bool}
    (hspec_total : allowSpec = true →
      (∀ ref, (r.valRefType? ref).isSome → (val.valOf ref).isSome) ∧
      (∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
        r.nodes[u]? = some (.op o vs es) → S.effects o = [] →
        ∃ vIn vOut, vs.mapM val.valOf = some vIn ∧ sem.eval o vIn [] = some (vOut, []) ∧
          ∀ p, val.valOf (.res u p) = vOut[p]?) ∧
      (∀ (sel : NodeId) (outTys : List Ty) (c : ValRef) (ts fs : List ValRef),
        r.nodes[sel]? = some (.select outTys c ts fs) →
        ∃ cVal b, val.valOf c = some cVal ∧ asBool cVal = some b ∧
          ∀ p, val.valOf (.res sel p) =
            match (if b then ts else fs)[p]? with
            | some ref' => val.valOf ref'
            | none => none)) :
    ∀ (fuel : Nat) (env : List (NodeId × Bool)) (defRefs : List ValRef)
      (doneEff : List NodeId) (tgt : PlanTarget),
      EnvConsistent val env →
      (∀ ref ∈ defRefs, (val.valOf ref).isSome) →
      verifyTarget r plan (plan.computeLive r) allowSpec fuel env defRefs doneEff tgt = true →
      ValidTarget r plan val resVals doneEff tgt := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ h; simp [verifyTarget] at h
  | succ fuel' ih =>
    intro env defRefs doneEff tgt henv hdefRefs hvt
    cases tgt with
    | exit outs =>
      simp only [verifyTarget, Bool.and_eq_true] at hvt
      apply ValidTarget.exit
      · rw [refListsEqUnder_mapM henv hvt.1, hout]
      · intro u o vs es hnu hne
        have hu_lt : u < r.nodes.length := (List.getElem?_eq_some_iff.mp hnu).1
        have hok := List.all_eq_true.mp hvt.2 u (List.mem_range.mpr hu_lt)
        have heff_true : r.isEffOp u = true := by
          simp only [Region.isEffOp, nth?_eq_getElem?, hnu]
          cases h : S.effects o with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        simp only [heff_true, Bool.not_true, Bool.false_or] at hok
        exact List.contains_iff_mem.mp hok
    | node j bindings =>
      simp only [verifyTarget] at hvt
      cases hpre : ((bindings.all fun p => refsEqUnder r env p.1 p.2) &&
          (allowSpec || ((nthD (plan.computeLive r) j ([], [])).1.all fun ref =>
            defRefs.contains (applyBindings bindings ref)))) with
      | false =>
        simp only [hpre, Bool.not_false, ↓reduceIte] at hvt
        cases hvt
      | true =>
        simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte, nth?_eq_getElem?] at hvt
        simp only [Bool.and_eq_true] at hpre
        have hbind : ∀ p ∈ bindings, val.valOf p.1 = val.valOf p.2 := fun p hp =>
          refsEqUnder_valOf henv (List.all_eq_true.mp hpre.1 p hp)
        have hbp_def : ∀ ref ∈ (nthD (plan.computeLive r) j ([], [])).1,
            (val.valOf ref).isSome := by
          intro ref href
          cases hallow : allowSpec with
          | true =>
            have hlay_len : (plan.computeLive r).length = plan.nodes.length := by
              simp [computeLive, computeLiveAux_length]
            cases hj_lt : decide (j < plan.nodes.length) with
            | false =>
              have hge : (plan.computeLive r).length ≤ j := by
                rw [hlay_len]; exact Nat.le_of_not_lt (of_decide_eq_false hj_lt)
              have hnone : (plan.computeLive r)[j]? = none := List.getElem?_eq_none_iff.mpr hge
              simp [nthD, nth?_eq_getElem?, hnone] at href
            | true =>
              have hjlt : j < (plan.computeLive r).length := by
                rw [hlay_len]; exact of_decide_eq_true hj_lt
              have hget : (plan.computeLive r)[j]? = some ((plan.computeLive r)[j]'hjlt) :=
                List.getElem?_eq_getElem hjlt
              have hpair : (nthD (plan.computeLive r) j ([], [])) = (plan.computeLive r)[j]'hjlt := by
                simp [nthD, nth?_eq_getElem?, hget]
              have hty := hpwf.bypass_typed j ((plan.computeLive r)[j]'hjlt).1
                ((plan.computeLive r)[j]'hjlt).2 hget ref (hpair ▸ href)
              exact (hspec_total hallow).1 ref hty
          | false =>
            simp only [hallow, Bool.false_or] at hpre
            have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hpre.2 ref href)
            have hdef_b := hdefRefs (applyBindings bindings ref) hm
            rwa [applyBindings_valOf hbind ref] at hdef_b
        cases hpn : plan.nodes[j]? with
        | none => simp [hpn] at hvt
        | some nd =>
          simp only [hpn] at hvt
          cases nd with
          | op u next =>
            cases hru : r.nodes[u]? with
            | none => simp [hru] at hvt
            | some rnd =>
              simp only [hru] at hvt
              cases rnd with
              | select _ _ _ _ => simp at hvt
              | gamma _ _ _ _ => simp at hvt
              | theta _ _ _ => simp at hvt
              | op o vs es =>
                by_cases hpure_b : (S.effects o).isEmpty = true
                · have hpure : S.effects o = [] := by
                    cases h : S.effects o with
                    | nil => rfl
                    | cons _ _ => simp [h] at hpure_b
                  simp only [hpure_b, ↓reduceIte, Bool.and_eq_true] at hvt
                  have hstep_pure : ∃ vIn vOut, vs.mapM val.valOf = some vIn ∧
                      sem.eval o vIn [] = some (vOut, []) ∧ ∀ p, val.valOf (.res u p) = vOut[p]? := by
                    cases hallow : allowSpec with
                    | false =>
                      simp only [hallow, Bool.false_or] at hvt
                      have hu_def := isNodeDemanded_defined hout henv hvt.1
                      rcases selectFrontier_step_pure (s := s₀) hlaw hwf val hru hpure hu_def with
                        ⟨vIn, vOut, fpOut, hvIn, heval, _, hvOut⟩
                      have hfpNil : fpOut = [] := by
                        cases fpOut with
                        | nil => rfl
                        | cons p _ =>
                          have hm := hlaw.footprint_sub o vIn [] vOut _ heval p (List.mem_cons_self ..)
                          rw [hpure] at hm; cases hm
                      subst hfpNil
                      exact ⟨vIn, vOut, hvIn, heval, hvOut⟩
                    | true =>
                      exact (hspec_total hallow).2.1 u o vs es hru hpure
                  have hdefRefs' : ∀ ref ∈ dedupList (defRefs ++ r.nodeOutRefs u),
                      (val.valOf ref).isSome := by
                    intro ref href
                    simp only [mem_dedupList_iff, List.mem_append] at href
                    cases href with
                    | inl h => exact hdefRefs ref h
                    | inr h =>
                      unfold Region.nodeOutRefs at h
                      rw [nth?_eq_getElem?, hru] at h
                      rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
                      have hplt : p < (S.outVals o).length := List.mem_range.mp hp
                      rcases hstep_pure with ⟨vIn, vOut, hvIn, heval, hvOut⟩
                      have hlen := selectValuation_op_out_len hlaw hwf hargs val hru hvIn heval
                      rw [hvOut p, List.getElem?_eq_getElem (hlen ▸ hplt)]
                      rfl
                  exact ValidTarget.node_op_pure hpn hru hpure hbind hbp_def hstep_pure
                    (ih env _ doneEff next henv hdefRefs' hvt.2)
                · have heff : S.effects o ≠ [] := fun hnil => by simp [hnil] at hpure_b
                  simp only [Bool.eq_false_iff.mpr hpure_b, Bool.false_eq_true, ↓reduceIte,
                    Bool.and_eq_true] at hvt
                  rcases hvt with ⟨⟨⟨hfresh_b, hdeps_b⟩, hnocons_b⟩, hnext_b⟩
                  have hu_fresh : u ∉ doneEff := by
                    simp only [Bool.not_eq_true', Bool.eq_false_iff] at hfresh_b
                    exact fun hm => hfresh_b (List.contains_iff_mem.mpr hm)
                  have heff_deps : ∀ e v, (e, EffRef.after v e) ∈ es → v ∈ doneEff := by
                    intro e v hm
                    have hok := List.all_eq_true.mp hdeps_b (e, .after v e) hm
                    exact List.contains_iff_mem.mp hok
                  have hno_cons : ∀ w ∈ doneEff, ∀ (ow : S.Op) (vsw : List ValRef)
                      (esw : List (Eff × EffRef Eff)), r.nodes[w]? = some (.op ow vsw esw) →
                      ∀ e, (e, EffRef.after u e) ∉ esw := by
                    intro w hw ow vsw esw hnw e hmemw
                    have hany : anyDoneConsumes r doneEff u = true := by
                      simp only [anyDoneConsumes, List.any_eq_true]
                      refine ⟨w, hw, ?_⟩
                      simp only [nth?_eq_getElem?, hnw, List.any_eq_true]
                      exact ⟨(e, .after u e), hmemw, by simp⟩
                    simp [hany] at hnocons_b
                  have hdefRefs' : ∀ ref ∈ dedupList (defRefs ++ r.nodeOutRefs u),
                      (val.valOf ref).isSome := by
                    intro ref href
                    simp only [mem_dedupList_iff, List.mem_append] at href
                    cases href with
                    | inl h => exact hdefRefs ref h
                    | inr h =>
                      unfold Region.nodeOutRefs at h
                      rw [nth?_eq_getElem?, hru] at h
                      rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
                      have hplt : p < (S.outVals o).length := List.mem_range.mp hp
                      rcases val.op_eq u o vs es hru (Or.inl heff) with
                        ⟨vIn, fpIn, vOut, fpOut, hvIn, _, heval, hvOut, _⟩
                      have hlen := selectValuation_op_out_len hlaw hwf hargs val hru hvIn heval
                      rw [hvOut p, List.getElem?_eq_getElem (hlen ▸ hplt)]
                      rfl
                  exact ValidTarget.node_op_eff hpn hru heff hbind hbp_def hu_fresh heff_deps hno_cons
                    (ih env _ (u :: doneEff) next henv hdefRefs' hnext_b)
          | branch sel cond onTrue onFalse =>
            cases hrs : r.nodes[sel]? with
            | none => simp [hrs] at hvt
            | some rnd =>
              simp only [hrs] at hvt
              cases rnd with
              | op _ _ _ => simp at hvt
              | gamma _ _ _ _ => simp at hvt
              | theta _ _ _ => simp at hvt
              | select outTys c ts fs =>
                simp only [Bool.and_eq_true] at hvt
                rcases hvt with ⟨⟨⟨hcond_eq, hselDem⟩, htrue_b⟩, hfalse_b⟩
                have hsel_res : ∃ cVal b, val.valOf c = some cVal ∧ asBool cVal = some b ∧
                    ∀ p, val.valOf (.res sel p) =
                      match (if b then ts else fs)[p]? with
                      | some ref' => val.valOf ref'
                      | none => none := by
                  cases hallow : allowSpec with
                  | false =>
                    simp only [hallow, Bool.false_or] at hselDem
                    exact select_branch_eq val hrs (isNodeDemanded_defined hout henv hselDem)
                  | true =>
                    exact (hspec_total hallow).2.2 sel outTys c ts fs hrs
                rcases hsel_res with ⟨cVal, b, hc, hb, hres⟩
                have hcond_val : val.valOf cond = some cVal := by
                  rw [refsEqUnder_valOf henv hcond_eq, hc]
                have henv' : EnvConsistent val ((sel, b) :: env) :=
                  envConsistent_cons henv hrs hc hb hres
                have hdefRefs' : ∀ ref ∈ dedupList (defRefs ++ (List.range outTys.length).map (ValRef.res sel)),
                    (val.valOf ref).isSome := by
                  intro ref href
                  simp only [mem_dedupList_iff, List.mem_append] at href
                  cases href with
                  | inl h => exact hdefRefs ref h
                  | inr h =>
                    rcases List.mem_map.mp h with ⟨p, hp, rfl⟩
                    have hplt : p < outTys.length := List.mem_range.mp hp
                    cases hallow : allowSpec with
                    | true =>
                      have hty : (r.valRefType? (.res sel p)).isSome := by
                        simp [Region.valRefType?, hrs, List.getElem?_eq_getElem hplt]
                      exact (hspec_total hallow).1 (.res sel p) hty
                    | false =>
                      simp only [hallow, Bool.false_or] at hselDem
                      rcases val.select_eq sel outTys c ts fs hrs
                        (isNodeDemanded_defined hout henv hselDem) with ⟨cVal', b', hc', hb', hT, hF⟩
                      rw [hc] at hc'; injection hc' with hcval; subst hcval
                      rw [hb] at hb'; injection hb' with hbeq; subst hbeq
                      have ⟨_, hts_wf, hfs_wf⟩ := hwf.select_wf sel outTys c ts fs hrs
                      cases b with
                      | true =>
                        rcases hT rfl with ⟨vOut, hvOut_m, hvOut_eq⟩
                        have hlen : vOut.length = outTys.length := by
                          rw [Region.mapM_length hvOut_m, ← Region.mapM_length hts_wf]
                        rw [hvOut_eq p, List.getElem?_eq_getElem (hlen.symm ▸ hplt)]; rfl
                      | false =>
                        rcases hF rfl with ⟨vOut, hvOut_m, hvOut_eq⟩
                        have hlen : vOut.length = outTys.length := by
                          rw [Region.mapM_length hvOut_m, ← Region.mapM_length hfs_wf]
                        rw [hvOut_eq p, List.getElem?_eq_getElem (hlen.symm ▸ hplt)]; rfl
                refine ValidTarget.node_branch hpn hbind hbp_def hcond_val hb ?_
                cases b with
                | true => exact ih ((sel, true) :: env) _ doneEff onTrue henv' hdefRefs' htrue_b
                | false => exact ih ((sel, false) :: env) _ doneEff onFalse henv' hdefRefs' hfalse_b

/-- **Non-strict Soundness Theorem (no `TotalPure` required!)**:
If `plan.verify r false = true`, then for EVERY non-strict Layer 1 `EvalSelect` evaluation
(including regions with partial pure operations guarded by `select`, Lawrence App. B.7),
`plan.toWiring r boolTy` produces a concrete Layer 2 `WiringDiagram S` evaluating to the
exact same `(resVals, sOut)`. -/
theorem verify_sound_nonstrict {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (hlaw : sem.Lawful) (asBool : Tagged Val → Option Bool)
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {plan : Plan S} (hver : plan.verify r false = true)
    {argVals resVals : List (Tagged Val)} {s₀ sOut : State Part}
    (hargs : TypedVals r.inVals argVals)
    (heval : r.EvalSelect sem asBool argVals s₀ resVals sOut) :
    ∃ w, plan.toWiring r boolTy = some w ∧
      ∃ log, w.exec sem asBool (plan.nodes.length + 1) 0 argVals s₀ =
        some (0, resVals, sOut, log) := by
  unfold verify at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨hwf_b, hvt_b⟩
  have hpwf := checkWF_sound hwf_b
  rcases heval with ⟨val, houtVals, houtEffs, houtFrame⟩
  have hinitDef : ∀ ref ∈ (List.range r.inVals.length).map ValRef.arg, (val.valOf ref).isSome := by
    intro ref href
    rcases List.mem_map.mp href with ⟨i, hi, rfl⟩
    have hilt : i < argVals.length := Region.typedVals_length hargs ▸ List.mem_range.mp hi
    rw [val.arg_eq i hilt, List.getElem?_eq_getElem hilt]
    rfl
  have henv0 : EnvConsistent val [] := fun _ _ h => by simp [assocLookup] at h
  have hvalid := verifyTarget_sound hlaw hwf hpwf hargs val houtVals
    (fun hc => by cases hc)
    (plan.nodes.length + 1) [] ((List.range r.inVals.length).map ValRef.arg) [] plan.entry
    henv0 hinitDef hvt_b
  exact plan.toWiring_sound sem hlaw asBool hwf hpwf hargs val houtEffs houtFrame hvalid

/-- Extending a partial `valOf` along a single node `u` preserves all existing `some` entries. -/
theorem mapM_agree_some {α β : Type} {f g : α → Option β} {xs : List α} {ys : List β}
    (hagree : ∀ x y, f x = some y → g x = some y)
    (hm : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil =>
    simp at hm; subst hm; rfl
  | cons a as ih =>
    simp only [List.mapM_cons, bind, Option.bind] at hm ⊢
    cases hfa : f a with
    | none => simp [hfa] at hm
    | some b =>
      simp [hfa] at hm
      cases hrest : as.mapM f with
      | none => simp [hrest] at hm
      | some bs =>
        simp [hrest] at hm; subst hm
        rw [hagree a b hfa, ih hrest]
        rfl

/-- Under `TotalPure sem` and `BoolSem boolTy asBool`, any non-strict `SelectValuation` on a
well-formed acyclic region extends to a total `SelectValuation` agreeing on all previously
defined values and all effect tokens (justifying speculative evaluation, Lawrence §2.2.3). -/
theorem extend_total_selectValuation {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {asBool : Tagged Val → Option Bool}
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    (htot : Region.TotalPure sem) (hbool : Region.BoolSem boolTy asBool)
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (hargs : TypedVals r.inVals argVals)
    (val : Region.SelectValuation sem asBool r argVals s₀) :
    ∃ val' : Region.SelectValuation sem asBool r argVals s₀,
      (∀ ref v, val.valOf ref = some v → val'.valOf ref = some v) ∧
      val'.effOf = val.effOf ∧
      (∀ ref, (r.valRefType? ref).isSome → (val'.valOf ref).isSome) ∧
      (∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
        r.nodes[u]? = some (.op o vs es) → S.effects o = [] →
        ∃ vIn vOut, vs.mapM val'.valOf = some vIn ∧ sem.eval o vIn [] = some (vOut, []) ∧
          ∀ p, val'.valOf (.res u p) = vOut[p]?) ∧
      (∀ (sel : NodeId) (outTys : List Ty) (c : ValRef) (ts fs : List ValRef),
        r.nodes[sel]? = some (.select outTys c ts fs) →
        ∃ cVal b, val'.valOf c = some cVal ∧ asBool cVal = some b ∧
          ∀ p, val'.valOf (.res sel p) =
            match (if b then ts else fs)[p]? with
            | some ref' => val'.valOf ref'
            | none => none) := by
  rcases hwf.acyclic with ⟨topo, htopo⟩
  -- Build a total `SelectValuation` prefix by prefix along `topo` (for `k = 0 .. topo.length`)
  have hprefix : ∀ (k : Nat), k ≤ topo.length →
      ∃ valk : Region.SelectValuation sem asBool r argVals s₀,
        (∀ ref v, val.valOf ref = some v → valk.valOf ref = some v) ∧
        valk.effOf = val.effOf ∧
        (∀ j, j < k → ∀ u, topo[j]? = some u →
          (∀ p t, r.valRefType? (.res u p) = some t → (valk.valOf (.res u p)).isSome) ∧
          (∀ o vs es, r.nodes[u]? = some (.op o vs es) → S.effects o = [] →
            ∃ vIn vOut, vs.mapM valk.valOf = some vIn ∧ sem.eval o vIn [] = some (vOut, []) ∧
              ∀ p, valk.valOf (.res u p) = vOut[p]?) ∧
          (∀ outTys c ts fs, r.nodes[u]? = some (.select outTys c ts fs) →
            ∃ cVal b, valk.valOf c = some cVal ∧ asBool cVal = some b ∧
              ∀ p, valk.valOf (.res u p) =
                match (if b then ts else fs)[p]? with
                | some ref' => valk.valOf ref'
                | none => none)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨val, fun _ _ h => h, rfl, fun j hj => by omega⟩
    | succ k ih =>
      intro hk_le
      rcases ih (Nat.le_of_succ_le hk_le) with ⟨valk, hagree_k, heff_k, hcov_k⟩
      have hk_lt : k < topo.length := hk_le
      let u := topo[k]'hk_lt
      have hu_opt : topo[k]? = some u := List.getElem?_eq_getElem hk_lt
      have hu_lt : u < r.nodes.length := (htopo.mem_iff u).mp (List.mem_of_getElem? hu_opt)
      have hgetu : ∃ nd, r.nodes[u]? = some nd :=
        ⟨r.nodes[u]'hu_lt, List.getElem?_eq_getElem hu_lt⟩
      rcases hgetu with ⟨nd, hnd⟩
      -- Helper: every well-typed input ref of `u` is already defined in `valk`!
      have hdep_def : ∀ ref ∈ nd.valInputs, (r.valRefType? ref).isSome →
          (valk.valOf ref).isSome := by
        intro ref href hty
        cases ref with
        | arg i =>
          simp only [Region.valRefType?, nth?_eq_getElem?] at hty
          have hilt : i < argVals.length := by
            rw [← Region.typedVals_length hargs]
            cases hgi : r.inVals[i]? with
            | none => simp [hgi] at hty
            | some _ => exact (List.getElem?_eq_some_iff.mp hgi).1
          rw [valk.arg_eq i hilt, List.getElem?_eq_getElem hilt]; rfl
        | res v q =>
          have hv_dep : v ∈ nd.deps := by
            simp only [Node.deps, List.mem_append, List.mem_filterMap]
            left; exact ⟨.res v q, href, rfl⟩
          simp only [Region.valRefType?, nth?_eq_getElem?] at hty
          have hv_lt : v < r.nodes.length := by
            cases hnv : r.nodes[v]? with
            | none => simp [hnv] at hty
            | some _ => exact (List.getElem?_eq_some_iff.mp hnv).1
          rcases List.getElem_of_mem ((htopo.mem_iff v).mpr hv_lt) with ⟨j, hjlt, hj⟩
          have hj_opt : topo[j]? = some v := by rw [List.getElem?_eq_getElem hjlt, hj]
          have hj_lt_k : j < k := htopo.respects_deps k j u v nd hu_opt hj_opt hnd hv_dep
          cases htq : r.valRefType? (.res v q) with
          | none => simp [Region.valRefType?, nth?_eq_getElem?] at htq; rw [htq] at hty; simp at hty
          | some ty => exact (hcov_k j hj_lt_k v hj_opt).1 q ty htq
      -- Helper: typed mapM from defined inputs
      have hinputs_typed : ∀ (xs : List ValRef) (ts : List Ty),
          (∀ ref ∈ xs, ref ∈ nd.valInputs) →
          xs.mapM r.valRefType? = some ts →
          ∃ ys, xs.mapM valk.valOf = some ys ∧ TypedVals ts ys := by
        intro xs
        induction xs with
        | nil =>
          intro ts _ hts; simp at hts; subst hts; exact ⟨[], rfl, trivial⟩
        | cons x xs ihx =>
          intro ts hsub hts
          simp only [List.mapM_cons, bind, Option.bind] at hts
          cases htx : r.valRefType? x with
          | none => simp [htx] at hts
          | some tx =>
            simp [htx] at hts
            cases hts' : xs.mapM r.valRefType? with
            | none => simp [hts'] at hts
            | some ts' =>
              simp [hts'] at hts; subst hts
              have hxdef := hdep_def x (hsub x (List.mem_cons_self ..)) (by simp [htx])
              cases hvx : valk.valOf x with
              | none => simp [hvx] at hxdef
              | some vx =>
                rcases ihx ts' (fun r' hr' => hsub r' (List.mem_cons_of_mem x hr')) hts' with
                  ⟨ys', hys', hty'⟩
                refine ⟨vx :: ys', by simp [hvx, hys', pure],
                  ⟨selectValuation_typed hlaw hwf hargs valk x tx vx htx hvx, hty'⟩⟩
      -- Helper: override `valk` at a pure/select node `u` (effectful nodes are handled separately)
      have hstep_override : ∀ (vOut : List (Tagged Val)),
          (∀ o vs es, r.nodes[u]? = some (.op o vs es) → S.effects o = []) →
          (∀ p, (valk.valOf (.res u p)).isSome → valk.valOf (.res u p) = vOut[p]?) →
          (∀ o vs es, r.nodes[u]? = some (.op o vs es) → S.effects o = [] →
            ∃ vIn, vs.mapM valk.valOf = some vIn ∧ sem.eval o vIn [] = some (vOut, [])) →
          (∀ outTys c ts fs, r.nodes[u]? = some (.select outTys c ts fs) →
            ∃ cVal b, valk.valOf c = some cVal ∧ asBool cVal = some b ∧
              (if b then ts else fs).mapM valk.valOf = some vOut) →
          (∀ p t, r.valRefType? (.res u p) = some t → p < vOut.length) →
          ∃ valk' : Region.SelectValuation sem asBool r argVals s₀,
            (∀ ref v, val.valOf ref = some v → valk'.valOf ref = some v) ∧
            valk'.effOf = val.effOf ∧
            (∀ j, j < k + 1 → ∀ w, topo[j]? = some w →
              (∀ p t, r.valRefType? (.res w p) = some t → (valk'.valOf (.res w p)).isSome) ∧
              (∀ o vs es, r.nodes[w]? = some (.op o vs es) → S.effects o = [] →
                ∃ vIn vOut', vs.mapM valk'.valOf = some vIn ∧ sem.eval o vIn [] = some (vOut', []) ∧
                  ∀ p, valk'.valOf (.res w p) = vOut'[p]?) ∧
              (∀ outTys c ts fs, r.nodes[w]? = some (.select outTys c ts fs) →
                ∃ cVal b, valk'.valOf c = some cVal ∧ asBool cVal = some b ∧
                  ∀ p, valk'.valOf (.res w p) =
                    match (if b then ts else fs)[p]? with
                    | some ref' => valk'.valOf ref'
                    | none => none)) := by
        intro vOut hnot_eff hcompat hop_new hsel_new hlen_new
        let f' : ValRef → Option (Tagged Val) := fun ref =>
          match ref with
          | .res w p => if w = u then vOut[p]? else valk.valOf (.res w p)
          | .arg i => valk.valOf (.arg i)
        have hf'_agree : ∀ ref v, valk.valOf ref = some v → f' ref = some v := by
          intro ref v hv
          cases ref with
          | arg i => exact hv
          | res w p =>
            simp only [f']
            by_cases hwu : w = u
            · subst hwu
              simp only [↓reduceIte]
              rw [← hcompat p (by simp [hv]), hv]
            · simp only [hwu, ↓reduceIte]; exact hv
        have hf'_u : ∀ p, f' (.res u p) = vOut[p]? := fun p => by simp [f']
        have hf'_other : ∀ w p, w ≠ u → f' (.res w p) = valk.valOf (.res w p) := by
          intro w p hne; simp [f', hne]
        let valk' : Region.SelectValuation sem asBool r argVals s₀ := {
          valOf := f'
          effOf := valk.effOf
          arg_eq := fun i hi => valk.arg_eq i hi
          entry_eq := valk.entry_eq
          op_eq := fun w o vs es hnw hcond => by
            by_cases hwu : w = u
            · subst hwu
              by_cases hpure : S.effects o = []
              · have hes_nil : es = [] := by
                  have hkeys := (hwf.op_wf u o vs es hnw).2.1
                  rw [hpure] at hkeys
                  cases es with | nil => rfl | cons _ _ => simp at hkeys
                subst hes_nil
                rcases hop_new o vs [] hnw hpure with ⟨vIn, hvIn, heval⟩
                exact ⟨vIn, [], vOut, [], mapM_agree_some hf'_agree hvIn, rfl, heval,
                  hf'_u, fun _ _ hm => nomatch hm⟩
              · exact absurd (hnot_eff o vs es hnw) hpure
            · have hcond' : S.effects o ≠ [] ∨ ∃ p, (valk.valOf (.res w p)).isSome := by
                cases hcond with
                | inl h => exact Or.inl h
                | inr h => rcases h with ⟨p, hp⟩; rw [hf'_other w p hwu] at hp; exact Or.inr ⟨p, hp⟩
              rcases valk.op_eq w o vs es hnw hcond' with
                ⟨vIn, fpIn, vOut0, fpOut, hvIn, hfpIn, heval, hvOut0, hfpOut⟩
              exact ⟨vIn, fpIn, vOut0, fpOut, mapM_agree_some hf'_agree hvIn, hfpIn, heval,
                fun p => by rw [hf'_other w p hwu, hvOut0 p], hfpOut⟩
          select_eq := fun w outTys c ts fs hnw hcond => by
            by_cases hwu : w = u
            · subst hwu
              rcases hsel_new outTys c ts fs hnw with ⟨cVal, b, hc, hb, hbr⟩
              refine ⟨cVal, b, hf'_agree c cVal hc, hb, ?_, ?_⟩
              · intro hbt; subst hbt; simp only [↓reduceIte] at hbr
                exact ⟨vOut, mapM_agree_some hf'_agree hbr, hf'_u⟩
              · intro hbf; subst hbf; simp only [Bool.false_eq_true, ↓reduceIte] at hbr
                exact ⟨vOut, mapM_agree_some hf'_agree hbr, hf'_u⟩
            · rcases hcond with ⟨p, hp⟩
              rw [hf'_other w p hwu] at hp
              rcases valk.select_eq w outTys c ts fs hnw ⟨p, hp⟩ with ⟨cVal, b, hc, hb, hT, hF⟩
              refine ⟨cVal, b, hf'_agree c cVal hc, hb, ?_, ?_⟩
              · intro hbt; rcases hT hbt with ⟨vOut0, hm, heq⟩
                exact ⟨vOut0, mapM_agree_some hf'_agree hm, fun p => by rw [hf'_other w p hwu, heq p]⟩
              · intro hbf; rcases hF hbf with ⟨vOut0, hm, heq⟩
                exact ⟨vOut0, mapM_agree_some hf'_agree hm, fun p => by rw [hf'_other w p hwu, heq p]⟩
        }
        refine ⟨valk', fun ref v hv => hf'_agree ref v (hagree_k ref v hv), heff_k, ?_⟩
        intro j hj w hw
        by_cases hjk : j < k
        · have hne : w ≠ u := by
            have hj_lt : j < topo.length := Nat.lt_trans hjk hk_lt
            have hget_j : topo[j]'hj_lt = w := by
              rw [List.getElem?_eq_getElem hj_lt] at hw; injection hw
            exact fun heq => Region.nodup_getElem_ne htopo.nodup hj_lt hk_lt hjk (hget_j.trans heq)
          rcases hcov_k j hjk w hw with ⟨h1, h2, h3⟩
          refine ⟨fun p t ht => ?_, fun o vs es hnw hpure => ?_, fun outTys c ts fs hnw => ?_⟩
          · rw [show valk'.valOf (.res w p) = valk.valOf (.res w p) from hf'_other w p hne]
            exact h1 p t ht
          · rcases h2 o vs es hnw hpure with ⟨vIn, vOut0, hvIn, heval, hvOut0⟩
            exact ⟨vIn, vOut0, mapM_agree_some hf'_agree hvIn, heval,
              fun p => by rw [show valk'.valOf (.res w p) = valk.valOf (.res w p) from hf'_other w p hne, hvOut0 p]⟩
          · rcases h3 outTys c ts fs hnw with ⟨cVal, b, hc, hb, hres⟩
            refine ⟨cVal, b, hf'_agree c cVal hc, hb, fun p => ?_⟩
            rw [show valk'.valOf (.res w p) = valk.valOf (.res w p) from hf'_other w p hne, hres p]
            cases hgp : (if b then ts else fs)[p]? with
            | none => rfl
            | some ref' =>
              dsimp only
              cases hv' : valk.valOf ref' with
              | some x => exact (hf'_agree ref' x hv').symm
              | none =>
                cases ref' with
                | arg _ => exact hv'.symm
                | res w' p' =>
                  by_cases hw'u : w' = u
                  · subst hw'u
                    exfalso
                    have hu_dep : u ∈ (Node.select (S := S) outTys c ts fs).deps := by
                      simp only [Node.deps, Node.valInputs, List.mem_append, List.mem_filterMap]
                      left
                      refine ⟨.res u p', ?_, rfl⟩
                      right
                      cases b with
                      | true => exact List.mem_append_left _ (List.mem_of_getElem? hgp)
                      | false => exact List.mem_append_right _ (List.mem_of_getElem? hgp)
                    have hk_lt_j := htopo.respects_deps j k w u (.select outTys c ts fs) hw hu_opt hnw hu_dep
                    omega
                  · rw [show valk'.valOf (.res w' p') = valk.valOf (.res w' p') from hf'_other w' p' hw'u, hv']
        · have hjeq : j = k := by omega
          subst hjeq
          rw [hu_opt] at hw; injection hw with hweq; subst hweq
          refine ⟨fun p t ht => ?_, fun o vs es hnw hpure => ?_, fun outTys c ts fs hnw => ?_⟩
          · rw [show valk'.valOf (.res u p) = vOut[p]? from hf'_u p,
                List.getElem?_eq_getElem (hlen_new p t ht)]
            rfl
          · rcases hop_new o vs es hnw hpure with ⟨vIn, hvIn, heval⟩
            exact ⟨vIn, vOut, mapM_agree_some hf'_agree hvIn, heval, hf'_u⟩
          · rcases hsel_new outTys c ts fs hnw with ⟨cVal, b, hc, hb, hbr⟩
            refine ⟨cVal, b, hf'_agree c cVal hc, hb, fun p => ?_⟩
            have hbr' := mapM_agree_some hf'_agree hbr
            rw [show valk'.valOf (.res u p) = vOut[p]? from hf'_u p]
            cases hgp : (if b then ts else fs)[p]? with
            | none =>
              have hge : (if b then ts else fs).length ≤ p := List.getElem?_eq_none_iff.mp hgp
              rw [List.getElem?_eq_none_iff.mpr (by rw [Region.mapM_length hbr']; exact hge)]
            | some ref' =>
              exact Region.mapM_getElem? hbr' hgp
      -- Now split on `nd` (op pure, op eff, or select)
      cases hwf.opOrSelect u nd hnd with
      | inl hop =>
        rcases hop with ⟨o, vs, es, rfl⟩
        by_cases hpure : S.effects o = []
        · have hes_nil : es = [] := by
            have hkeys := (hwf.op_wf u o vs es hnd).2.1
            rw [hpure] at hkeys
            cases es with | nil => rfl | cons _ _ => simp at hkeys
          subst hes_nil
          rcases hinputs_typed vs (S.inVals o) (fun _ h => h) (hwf.op_wf u o vs [] hnd).2.2.1 with
            ⟨vIn, hvIn, hvIn_typed⟩
          rcases htot o vIn hpure hvIn_typed with ⟨vOut, heval⟩
          have hvOut_len : (S.outVals o).length = vOut.length :=
            Region.typedVals_length (hlaw.out_typed o vIn [] vOut [] hvIn_typed heval)
          apply hstep_override vOut
          · intro o' vs' es' hnw
            rw [hnd] at hnw; injection hnw with heq; injection heq with ho _ _
            subst ho; exact hpure
          · intro p hp
            rcases valk.op_eq u o vs [] hnd (Or.inr ⟨p, hp⟩) with
              ⟨vIn0, fpIn0, vOut0, fpOut0, hvIn0, hfpIn0, heval0, hvOut0, _⟩
            rw [hvIn] at hvIn0; injection hvIn0 with h1; subst h1
            simp at hfpIn0; subst hfpIn0
            rw [heval] at heval0; injection heval0 with h2; injection h2 with h3 _
            subst h3
            exact hvOut0 p
          · intro o' vs' es' hnw _
            rw [hnd] at hnw; injection hnw with heq; injection heq with ho hvs hes
            subst ho; subst hvs; subst hes
            exact ⟨vIn, hvIn, heval⟩
          · intro _ _ _ _ hnw; rw [hnd] at hnw; cases hnw
          · intro p t ht
            simp only [Region.valRefType?, nth?_eq_getElem?, hnd] at ht
            rw [← hvOut_len]
            exact (List.getElem?_eq_some_iff.mp ht).1
        · -- Effectful op: already completely defined in `valk`! No override needed!
          rcases valk.op_eq u o vs es hnd (Or.inl hpure) with
            ⟨vIn, fpIn, vOut, fpOut, hvIn, _, heval, hvOut, _⟩
          have hvOut_len := selectValuation_op_out_len hlaw hwf hargs valk hnd hvIn heval
          refine ⟨valk, hagree_k, heff_k, ?_⟩
          intro j hj w hw
          by_cases hjk : j < k
          · exact hcov_k j hjk w hw
          · have hjeq : j = k := by omega
            subst hjeq
            rw [hu_opt] at hw; injection hw with hweq; subst hweq
            refine ⟨fun p t ht => ?_, fun o' vs' es' hnw hp' => ?_, fun _ _ _ _ hnw => ?_⟩
            · simp only [Region.valRefType?, nth?_eq_getElem?, hnd] at ht
              have hplt : p < vOut.length := hvOut_len ▸ (List.getElem?_eq_some_iff.mp ht).1
              rw [hvOut p, List.getElem?_eq_getElem hplt]; rfl
            · rw [hnd] at hnw; injection hnw with heq; injection heq with ho _ _
              subst ho; exact absurd hp' hpure
            · rw [hnd] at hnw; cases hnw
      | inr hsel =>
        rcases hsel with ⟨outTys, c, ts, fs, rfl⟩
        have ⟨hc_ty, hts_wf, hfs_wf⟩ := hwf.select_wf u outTys c ts fs hnd
        have hc_def := hdep_def c (by simp [Node.valInputs]) (by simp [hc_ty])
        cases hvc : valk.valOf c with
        | none => simp [hvc] at hc_def
        | some cVal =>
          have hc_tag : cVal.1 = boolTy := selectValuation_typed hlaw hwf hargs valk c boolTy cVal hc_ty hvc
          rcases hbool cVal hc_tag with ⟨b, hb⟩
          have hbr_m : ∃ vOut, (if b then ts else fs).mapM valk.valOf = some vOut ∧
              outTys.length = vOut.length := by
            cases b with
            | true =>
              rcases hinputs_typed ts outTys (fun r' hr' => by simp [Node.valInputs, hr']) hts_wf with
                ⟨vOut, hm, hty⟩
              exact ⟨vOut, hm, Region.typedVals_length hty⟩
            | false =>
              rcases hinputs_typed fs outTys (fun r' hr' => by simp [Node.valInputs, hr']) hfs_wf with
                ⟨vOut, hm, hty⟩
              exact ⟨vOut, hm, Region.typedVals_length hty⟩
          rcases hbr_m with ⟨vOut, hvOut_m, hvOut_len⟩
          apply hstep_override vOut
          · intro _ _ _ hnw; rw [hnd] at hnw; cases hnw
          · intro p hp
            rcases valk.select_eq u outTys c ts fs hnd ⟨p, hp⟩ with ⟨cVal0, b0, hc0, hb0, hT0, hF0⟩
            rw [hvc] at hc0; injection hc0 with h1; subst h1
            rw [hb] at hb0; injection hb0 with h2; subst h2
            cases b with
            | true =>
              simp only [↓reduceIte] at hvOut_m
              rcases hT0 rfl with ⟨vOut0, hm0, heq0⟩
              rw [hvOut_m] at hm0; injection hm0 with h3; subst h3
              exact heq0 p
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hvOut_m
              rcases hF0 rfl with ⟨vOut0, hm0, heq0⟩
              rw [hvOut_m] at hm0; injection hm0 with h3; subst h3
              exact heq0 p
          · intro _ _ _ hnw _; rw [hnd] at hnw; cases hnw
          · intro outTys' c' ts' fs' hnw
            rw [hnd] at hnw; injection hnw with heq; injection heq with h1 h2 h3 h4
            subst h1; subst h2; subst h3; subst h4
            exact ⟨cVal, b, hvc, hb, hvOut_m⟩
          · intro p t ht
            simp only [Region.valRefType?, nth?_eq_getElem?, hnd] at ht
            rw [← hvOut_len]
            exact (List.getElem?_eq_some_iff.mp ht).1
  rcases hprefix topo.length (Nat.le_refl _) with ⟨val', hagree, heff, hcov⟩
  have hall_u : ∀ u, u < r.nodes.length →
      ∃ j, j < topo.length ∧ topo[j]? = some u := by
    intro u hu
    rcases List.getElem_of_mem ((htopo.mem_iff u).mpr hu) with ⟨j, hjlt, hj⟩
    exact ⟨j, hjlt, by rw [List.getElem?_eq_getElem hjlt, hj]⟩
  refine ⟨val', hagree, heff, ?_, ?_, ?_⟩
  · intro ref hty
    cases ref with
    | arg i =>
      simp only [Region.valRefType?, nth?_eq_getElem?] at hty
      have hilt : i < argVals.length := by
        rw [← Region.typedVals_length hargs]
        cases hgi : r.inVals[i]? with
        | none => simp [hgi] at hty
        | some _ => exact (List.getElem?_eq_some_iff.mp hgi).1
      rw [val'.arg_eq i hilt, List.getElem?_eq_getElem hilt]; rfl
    | res u p =>
      cases ht : r.valRefType? (.res u p) with
      | none => rw [ht] at hty; simp at hty
      | some ty =>
        have hu_lt : u < r.nodes.length := by
          simp only [Region.valRefType?, nth?_eq_getElem?] at ht
          cases hnu : r.nodes[u]? with
          | none => simp [hnu] at ht
          | some _ => exact (List.getElem?_eq_some_iff.mp hnu).1
        rcases hall_u u hu_lt with ⟨j, hjlt, hj⟩
        exact (hcov j hjlt u hj).1 p ty ht
  · intro u o vs es hnu hpure
    rcases hall_u u (List.getElem?_eq_some_iff.mp hnu).1 with ⟨j, hjlt, hj⟩
    exact (hcov j hjlt u hj).2.1 o vs es hnu hpure
  · intro sel outTys c ts fs hns
    rcases hall_u sel (List.getElem?_eq_some_iff.mp hns).1 with ⟨j, hjlt, hj⟩
    exact (hcov j hjlt sel hj).2.2 outTys c ts fs hns

/-- **Speculative Soundness Theorem (Lawrence §2.2.3)**:
Under `TotalPure sem` and `BoolSem boolTy asBool`, if `plan.verify r true = true`
(allowing hoisted/speculated pure ops, while still forbidding effect speculation/reordering),
then `plan.toWiring r boolTy` produces a concrete Layer 2 `WiringDiagram S` evaluating to the
exact same `(resVals, sOut)` for ALL inputs and ALL initial states. -/
theorem verify_sound_speculative {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (hlaw : sem.Lawful) (asBool : Tagged Val → Option Bool)
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    (htot : Region.TotalPure sem) (hbool : Region.BoolSem boolTy asBool)
    {plan : Plan S} (hver : plan.verify r true = true)
    {argVals resVals : List (Tagged Val)} {s₀ sOut : State Part}
    (hargs : TypedVals r.inVals argVals)
    (heval : r.EvalSelect sem asBool argVals s₀ resVals sOut) :
    ∃ w, plan.toWiring r boolTy = some w ∧
      ∃ log, w.exec sem asBool (plan.nodes.length + 1) 0 argVals s₀ =
        some (0, resVals, sOut, log) := by
  unfold verify at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨hwf_b, hvt_b⟩
  have hpwf := checkWF_sound hwf_b
  rcases heval with ⟨val, houtVals, houtEffs, houtFrame⟩
  rcases extend_total_selectValuation hlaw hwf htot hbool hargs val with
    ⟨val', hagree, heff_eq, htot_ref, htot_op, htot_sel⟩
  have houtVals' : r.outVals.mapM val'.valOf = some resVals :=
    mapM_agree_some hagree houtVals
  have houtEffs' : ∀ e ref, (e, ref) ∈ r.outEffs → val'.effOf e ref = some (sOut e) := by
    rw [heff_eq]; exact houtEffs
  have hinitDef : ∀ ref ∈ (List.range r.inVals.length).map ValRef.arg, (val'.valOf ref).isSome := by
    intro ref href
    rcases List.mem_map.mp href with ⟨i, hi, rfl⟩
    have hilt : i < argVals.length := Region.typedVals_length hargs ▸ List.mem_range.mp hi
    rw [val'.arg_eq i hilt, List.getElem?_eq_getElem hilt]
    rfl
  have henv0 : EnvConsistent val' [] := fun _ _ h => by simp [assocLookup] at h
  have hvalid := verifyTarget_sound hlaw hwf hpwf hargs val' houtVals'
    (fun _ => ⟨htot_ref, htot_op, htot_sel⟩)
    (plan.nodes.length + 1) [] ((List.range r.inVals.length).map ValRef.arg) [] plan.entry
    henv0 hinitDef hvt_b
  exact plan.toWiring_sound sem hlaw asBool hwf hpwf hargs val' houtEffs' houtFrame hvalid

end VerifySoundness

end Plan

end Sonatina
