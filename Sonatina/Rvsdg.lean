import Sonatina.Semantics

/-!
# Layer 1: Dependence IR (RVSDG + flat pure `select`)

Regions contain an **unordered** directed acyclic graph of nodes addressed by `NodeId`
(a flat node table with explicit value and linear-effect edges). No execution order is baked
into independent nodes, and pure `select` nodes sit directly inside the DAG without region
boundaries.

Effectful conditionals (`gamma`) and tail-controlled loops (`theta`) are structured regions
that own their linear effect tokens locally. Milestone M1 exercises the op-only straight-line
DAG fragment (`Region.IsOpOnly`); M2–M4 populate `select`, `gamma`, and `theta`.

Semantics (`Region.Eval`) is declarative and purely dependency-driven: permuting the node
table leaves the meaning unchanged.
-/

set_option autoImplicit false

namespace Sonatina

/-- Identifier of a node inside a region's node table. -/
abbrev NodeId := Nat

/-- Reference to a typed value in a region: either a region argument or an output port of a node. -/
inductive ValRef where
  | arg (idx : Nat)
  | res (node : NodeId) (port : Nat)
  deriving DecidableEq, Repr

/-- Reference to a linear effect token in a region: either a region entry or a node's effect output. -/
inductive EffRef (Eff : Type) where
  | entry (e : Eff)
  | after (node : NodeId) (e : Eff)
  deriving DecidableEq, Repr

/-- The effect token carried by an `EffRef`. -/
def EffRef.token {Eff : Type} : EffRef Eff → Eff
  | .entry e => e
  | .after _ e => e

/-- Extract the producer node of a `ValRef`, if any. -/
def ValRef.producer? : ValRef → Option NodeId
  | .arg _ => none
  | .res n _ => some n

/-- Extract the producer node of an `EffRef`, if any. -/
def EffRef.producer? {Eff : Type} : EffRef Eff → Option NodeId
  | .entry _ => none
  | .after n _ => some n

mutual
  /-- A node inside a Layer 1 RVSDG region. -/
  inductive Node {Ty Eff : Type} (S : Signature Ty Eff) where
    /-- Primitive pure or effectful operation with explicit value and linear effect inputs. -/
    | op (o : S.Op) (valArgs : List ValRef) (effArgs : List (Eff × EffRef Eff))
    /-- Flat pure value multiplexer (Lawrence pure γ-node): sits directly in the DAG. -/
    | select (outTys : List Ty) (cond : ValRef) (onTrue : List ValRef) (onFalse : List ValRef)
    /-- Structured conditional region (for effectful / guarded branches). -/
    | gamma (cond : ValRef) (valArgs : List ValRef) (effArgs : List (Eff × EffRef Eff))
        (branches : List (Region S))
    /-- Structured tail-controlled loop region. -/
    | theta (valArgs : List ValRef) (effArgs : List (Eff × EffRef Eff)) (body : Region S)

  /-- A Layer 1 RVSDG region: typed entry ports, unordered node table, and exit references. -/
  inductive Region {Ty Eff : Type} (S : Signature Ty Eff) where
    | mk (inVals : List Ty) (inEffs : List Eff) (nodes : List (Node S))
        (outVals : List ValRef) (outEffs : List (Eff × EffRef Eff))
end

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff}

def inVals : Region S → List Ty
  | .mk vs _ _ _ _ => vs

def inEffs : Region S → List Eff
  | .mk _ es _ _ _ => es

def nodes : Region S → List (Node S)
  | .mk _ _ ns _ _ => ns

def outVals : Region S → List ValRef
  | .mk _ _ _ os _ => os

def outEffs : Region S → List (Eff × EffRef Eff)
  | .mk _ _ _ _ oes => oes

@[simp] theorem inVals_mk (vs : List Ty) (es : List Eff) (ns : List (Node S))
    (os : List ValRef) (oes : List (Eff × EffRef Eff)) :
    (Region.mk vs es ns os oes).inVals = vs := rfl

@[simp] theorem inEffs_mk (vs : List Ty) (es : List Eff) (ns : List (Node S))
    (os : List ValRef) (oes : List (Eff × EffRef Eff)) :
    (Region.mk vs es ns os oes).inEffs = es := rfl

@[simp] theorem nodes_mk (vs : List Ty) (es : List Eff) (ns : List (Node S))
    (os : List ValRef) (oes : List (Eff × EffRef Eff)) :
    (Region.mk vs es ns os oes).nodes = ns := rfl

@[simp] theorem outVals_mk (vs : List Ty) (es : List Eff) (ns : List (Node S))
    (os : List ValRef) (oes : List (Eff × EffRef Eff)) :
    (Region.mk vs es ns os oes).outVals = os := rfl

@[simp] theorem outEffs_mk (vs : List Ty) (es : List Eff) (ns : List (Node S))
    (os : List ValRef) (oes : List (Eff × EffRef Eff)) :
    (Region.mk vs es ns os oes).outEffs = oes := rfl

end Region

namespace Node

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- All `ValRef`s directly read by a node. -/
def valInputs : Node S → List ValRef
  | .op _ vs _ => vs
  | .select _ c ts fs => c :: (ts ++ fs)
  | .gamma c vs _ _ => c :: vs
  | .theta vs _ _ => vs

/-- All `EffRef`s directly consumed by a node. -/
def effInputs : Node S → List (Eff × EffRef Eff)
  | .op _ _ es => es
  | .select _ _ _ _ => []
  | .gamma _ _ es _ => es
  | .theta _ es _ => es

/-- All producer `NodeId`s that a node directly depends on (via value or effect edges). -/
def deps (nd : Node S) : List NodeId :=
  nd.valInputs.filterMap ValRef.producer? ++ nd.effInputs.filterMap (fun p => p.2.producer?)

/-- Whether a node is a primitive `.op`. -/
def isOp : Node S → Bool
  | .op _ _ _ => true
  | _ => false

/-- Output value types of a primitive `.op` node (empty for non-ops here; extended in M2–M4). -/
def opOutVals : Node S → List Ty
  | .op o _ _ => S.outVals o
  | _ => []

/-- Linear effect tokens threaded by a primitive `.op` node. -/
def opEffects : Node S → List Eff
  | .op o _ _ => S.effects o
  | _ => []

end Node

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- Every node in the region is a primitive `.op` (the M1 straight-line DAG fragment). -/
def IsOpOnly (r : Region S) : Prop :=
  ∀ (u : NodeId) (nd : Node S), r.nodes[u]? = some nd → ∃ o vs es, nd = .op o vs es

/-- The type of a `ValRef` in an op/select region. -/
def valRefType? (r : Region S) : ValRef → Option Ty
  | .arg i => nth? r.inVals i
  | .res u p =>
      match nth? r.nodes u with
      | none => none
      | some nd =>
          match nd with
          | .op o _ _ => nth? (S.outVals o) p
          | .select outTys _ _ _ => nth? outTys p
          | .gamma _ _ _ _ => none
          | .theta _ _ _ => none

/-- Output value types of an op-only region (derived from its `outVals` references). -/
def outValTypes? (r : Region S) : Option (List Ty) :=
  r.outVals.mapM r.valRefType?

/-- An effect reference `ref` is produced inside `r` at token `e`. -/
def EffProduced (r : Region S) (e : Eff) : EffRef Eff → Prop
  | .entry e' => e' = e ∧ e ∈ r.inEffs
  | .after u e' => e' = e ∧ ∃ o vs es, r.nodes[u]? = some (.op o vs es) ∧ e ∈ S.effects o

/-- All effect-token consumption sites in `r`: either a node `u` consuming `ref`, or the region
exit consuming `ref`. -/
inductive EffUse (r : Region S) (e : Eff) (ref : EffRef Eff) : Type where
  | node (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff))
      (hnode : r.nodes[u]? = some (.op o vs es)) (hmem : (e, ref) ∈ es) : EffUse r e ref
  | exit (hmem : (e, ref) ∈ r.outEffs) : EffUse r e ref

/-- Well-formedness of an op-only Layer 1 region:
1. All nodes are `.op` nodes with well-typed value arguments and valid effect references.
2. Each operation's effect list is duplicate-free and matches its `effArgs` keys.
3. **Linearity of effect tokens**: every produced `EffRef` is consumed at most once (no effect
   duplication / branching), and every entry effect token exits the region in `outEffs`. -/
structure WellFormedOp (r : Region S) : Prop where
  opOnly : r.IsOpOnly
  inEffs_nodup : r.inEffs.Nodup
  outEffs_keys : r.outEffs.map Prod.fst = r.inEffs
  outVals_typed : ∀ ref ∈ r.outVals, (r.valRefType? ref).isSome
  outEffs_produced : ∀ p ∈ r.outEffs, r.EffProduced p.1 p.2
  node_wf : ∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
    r.nodes[u]? = some (.op o vs es) →
    (S.effects o).Nodup ∧
    es.map Prod.fst = S.effects o ∧
    vs.mapM r.valRefType? = some (S.inVals o) ∧
    ∀ p ∈ es, r.EffProduced p.1 p.2
  /-- Linear effect discipline: no two distinct nodes consume the same `EffRef`. -/
  eff_linear_nodes : ∀ (u₁ u₂ : NodeId) (o₁ o₂ : S.Op) (vs₁ vs₂ : List ValRef)
    (es₁ es₂ : List (Eff × EffRef Eff)) (e : Eff) (ref : EffRef Eff),
    r.nodes[u₁]? = some (.op o₁ vs₁ es₁) →
    r.nodes[u₂]? = some (.op o₂ vs₂ es₂) →
    (e, ref) ∈ es₁ → (e, ref) ∈ es₂ → u₁ = u₂
  /-- Linear effect discipline: no node consumes an `EffRef` that also exits the region. -/
  eff_linear_exit : ∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff))
    (e : Eff) (ref : EffRef Eff),
    r.nodes[u]? = some (.op o vs es) →
    (e, ref) ∈ es → (e, ref) ∉ r.outEffs

/-- A valid topological schedule of `r`: a permutation of `0 .. nodes.length - 1` respecting
all value and effect dependencies. -/
structure ValidSchedule (r : Region S) (sched : List NodeId) : Prop where
  nodup : sched.Nodup
  mem_iff : ∀ u, u ∈ sched ↔ u < r.nodes.length
  respects_deps : ∀ (i j : Nat) (u v : NodeId) (nd : Node S),
    sched[i]? = some u →
    sched[j]? = some v →
    r.nodes[u]? = some nd →
    v ∈ nd.deps →
    j < i

/-- Helper: look up the value assigned to a token `e` in a partial footprint. -/
def lookupFootprint {Eff : Type} [DecidableEq Eff] {Part : Eff → Type}
    (fp : Footprint Part) (e : Eff) : Option (Part e) :=
  match fp with
  | [] => none
  | ⟨e', v⟩ :: rest =>
      if h : e' = e then some (h ▸ v) else lookupFootprint rest e

/-- Declarative, **order-independent** relational semantics of an op-only Layer 1 region.

A valuation assigns a tagged value to every `ValRef` and a local state part to every `EffRef`,
satisfying the local operation equation at every node `u` regardless of the ordering of `r.nodes`. -/
structure Valuation {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (r : Region S)
    (argVals : List (Tagged Val)) (s₀ : State Part) where
  valOf : ValRef → Option (Tagged Val)
  effOf : (e : Eff) → EffRef Eff → Option (Part e)
  arg_eq : ∀ i, i < argVals.length → valOf (.arg i) = argVals[i]?
  entry_eq : ∀ e, e ∈ r.inEffs → effOf e (.entry e) = some (s₀ e)
  node_eq : ∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
    r.nodes[u]? = some (.op o vs es) →
    ∃ vInputs fpIn vOutputs fpOut,
      vs.mapM valOf = some vInputs ∧
      es.mapM (fun p => (effOf p.1 p.2).map fun v => (⟨p.1, v⟩ : (e : Eff) × Part e)) = some fpIn ∧
      sem.eval o vInputs fpIn = some (vOutputs, fpOut) ∧
      (∀ p, valOf (.res u p) = vOutputs[p]?) ∧
      (∀ e v, ⟨e, v⟩ ∈ fpOut → effOf e (.after u e) = some v)

/-- Declarative evaluation relation for an op-only Layer 1 region: `r` evaluates `(argVals, s₀)`
to `(outVals, sOut)` iff there exists a dependency-consistent `Valuation` realizing those outputs. -/
def Eval {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (r : Region S)
    (argVals : List (Tagged Val)) (s₀ : State Part)
    (resVals : List (Tagged Val)) (sOut : State Part) : Prop :=
  ∃ val : Valuation sem r argVals s₀,
    r.outVals.mapM val.valOf = some resVals ∧
    (∀ e ref, (e, ref) ∈ r.outEffs → val.effOf e ref = some (sOut e)) ∧
    (∀ e, e ∉ r.inEffs → sOut e = s₀ e)

/-! ### M2: Flat pure `select` regions (non-strict declarative semantics, Lawrence §2.7.2) -/

/-- Every node in the region is either a primitive `.op` or a flat pure `.select`. -/
def IsOpOrSelect (r : Region S) : Prop :=
  ∀ (u : NodeId) (nd : Node S), r.nodes[u]? = some nd →
    (∃ o vs es, nd = .op o vs es) ∨ (∃ outTys c ts fs, nd = .select outTys c ts fs)

/-- Well-formedness of a Layer 1 region containing primitive `.op`s (pure or effectful) and
flat pure `.select` nodes. -/
structure WellFormedSelect (boolTy : Ty) (r : Region S) : Prop where
  opOrSelect : r.IsOpOrSelect
  inEffs_nodup : r.inEffs.Nodup
  outEffs_keys : r.outEffs.map Prod.fst = r.inEffs
  outVals_typed : ∀ ref ∈ r.outVals, (r.valRefType? ref).isSome
  outEffs_produced : ∀ p ∈ r.outEffs, r.EffProduced p.1 p.2
  op_wf : ∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
    r.nodes[u]? = some (.op o vs es) →
    (S.effects o).Nodup ∧
    es.map Prod.fst = S.effects o ∧
    vs.mapM r.valRefType? = some (S.inVals o) ∧
    ∀ p ∈ es, r.EffProduced p.1 p.2
  select_wf : ∀ (u : NodeId) (outTys : List Ty) (c : ValRef) (ts fs : List ValRef),
    r.nodes[u]? = some (.select outTys c ts fs) →
    r.valRefType? c = some boolTy ∧
    ts.mapM r.valRefType? = some outTys ∧
    fs.mapM r.valRefType? = some outTys
  eff_linear_nodes : ∀ (u₁ u₂ : NodeId) (o₁ o₂ : S.Op) (vs₁ vs₂ : List ValRef)
    (es₁ es₂ : List (Eff × EffRef Eff)) (e : Eff) (ref : EffRef Eff),
    r.nodes[u₁]? = some (.op o₁ vs₁ es₁) →
    r.nodes[u₂]? = some (.op o₂ vs₂ es₂) →
    (e, ref) ∈ es₁ → (e, ref) ∈ es₂ → u₁ = u₂
  eff_linear_exit : ∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff))
    (e : Eff) (ref : EffRef Eff),
    r.nodes[u]? = some (.op o vs es) →
    (e, ref) ∈ es → (e, ref) ∉ r.outEffs
  acyclic : ∃ topo : List NodeId, r.ValidSchedule topo

/-- Boolean decoder law: every value of type `boolTy` decodes to a boolean. -/
def BoolSem {Val : Ty → Type} (boolTy : Ty) (asBool : Tagged Val → Option Bool) : Prop :=
  ∀ v : Tagged Val, v.1 = boolTy → ∃ b, asBool v = some b

/-- Totality of pure operations (required for speculative evaluation, Lawrence §2.2.3). -/
def TotalPure {Val : Ty → Type} {Part : Eff → Type} (sem : OpSem S Val Part) : Prop :=
  ∀ o args, S.effects o = [] → TypedVals (S.inVals o) args →
    ∃ outs, sem.eval o args [] = some (outs, [])

/-- Non-strict, order-independent declarative valuation of a Layer 1 region with `.op` and flat
pure `.select` nodes (Lawrence §2.7.2: unselected arms of `select` need not be defined). -/
structure SelectValuation {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (r : Region S)
    (argVals : List (Tagged Val)) (s₀ : State Part) where
  valOf : ValRef → Option (Tagged Val)
  effOf : (e : Eff) → EffRef Eff → Option (Part e)
  arg_eq : ∀ i, i < argVals.length → valOf (.arg i) = argVals[i]?
  entry_eq : ∀ e, e ∈ r.inEffs → effOf e (.entry e) = some (s₀ e)
  op_eq : ∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
    r.nodes[u]? = some (.op o vs es) →
    (S.effects o ≠ [] ∨ ∃ p, (valOf (.res u p)).isSome) →
    ∃ vInputs fpIn vOutputs fpOut,
      vs.mapM valOf = some vInputs ∧
      es.mapM (fun p => (effOf p.1 p.2).map fun v => (⟨p.1, v⟩ : (e : Eff) × Part e)) = some fpIn ∧
      sem.eval o vInputs fpIn = some (vOutputs, fpOut) ∧
      (∀ p, valOf (.res u p) = vOutputs[p]?) ∧
      (∀ e v, ⟨e, v⟩ ∈ fpOut → effOf e (.after u e) = some v)
  select_eq : ∀ (u : NodeId) (outTys : List Ty) (c : ValRef) (ts fs : List ValRef),
    r.nodes[u]? = some (.select outTys c ts fs) →
    (∃ p, (valOf (.res u p)).isSome) →
    ∃ cVal b,
      valOf c = some cVal ∧
      asBool cVal = some b ∧
      (b = true → ∃ vOut, ts.mapM valOf = some vOut ∧ ∀ p, valOf (.res u p) = vOut[p]?) ∧
      (b = false → ∃ vOut, fs.mapM valOf = some vOut ∧ ∀ p, valOf (.res u p) = vOut[p]?)

/-- Declarative non-strict evaluation relation for a Layer 1 `.op` + `.select` region. -/
def EvalSelect {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (r : Region S)
    (argVals : List (Tagged Val)) (s₀ : State Part)
    (resVals : List (Tagged Val)) (sOut : State Part) : Prop :=
  ∃ val : SelectValuation sem asBool r argVals s₀,
    r.outVals.mapM val.valOf = some resVals ∧
    (∀ e ref, (e, ref) ∈ r.outEffs → val.effOf e ref = some (sOut e)) ∧
    (∀ e, e ∉ r.inEffs → sOut e = s₀ e)

end Region

end Sonatina
