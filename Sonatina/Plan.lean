import Sonatina.Schedule

/-!
# Symbolic Realization Plans (`Plan`) and Universal Layer 2 Lowering

A `Plan S` is an internal acyclic control-flow DAG produced by Layer 1 → Layer 2
sequentialization (before port-index and live-bypass lowering):
- Every `PlanNode` at index `i` becomes box `i` of a concrete Layer 2 `WiringDiagram S`
  (either `.op u next` or `.branch sel cond onTrue onFalse`).
- Every edge targets `.exit outs` or `.node j bindings` with `j < i` (bottom-up DAG order).
- **Tail sharing (`∇`)** is represented directly by multiple edges targeting the same `PlanId`.
- **Value coalescing at joins** (e.g., merging `op1(A)` and `B` into a `select` result) is
  represented by `bindings : List (ValRef × ValRef)` on edges, compiled purely into backward
  port maps (`portSrc`) with zero extra move boxes.

`Plan.toWiring` computes exact live bypasses `M_i` in a single forward pass over `0 .. n-1`
and emits a concrete `WiringDiagram S` (constructively, axiom-free).
`Plan.toWiring_sound` proves ONCE for all strategies (speculative, duplicating, call-by-need,
and tail-shared) that any valid `Plan` lowers to a semantically sound Layer 2 `WiringDiagram`.
-/

set_option autoImplicit false

namespace Sonatina

/-- Identifier of a symbolic box in a `Plan` (matches its 1-to-1 `boxIdx` in `WiringDiagram`). -/
abbrev PlanId := Nat

/-- Outgoing target of a symbolic box in a `Plan`: either region exit or an earlier box `id`
with optional value-coalescing bindings `(targetRef, sourceRef)`. -/
inductive PlanTarget where
  | exit (outs : List ValRef)
  | node (id : PlanId) (bindings : List (ValRef × ValRef))
  deriving DecidableEq, Repr

/-- One symbolic box in a `Plan` (maps 1-to-1 to a `BoxSpec` in `WiringDiagram`). -/
inductive PlanNode {Ty Eff : Type} (S : Signature Ty Eff) where
  | op (u : NodeId) (next : PlanTarget)
  | branch (sel : NodeId) (cond : ValRef) (onTrue : PlanTarget) (onFalse : PlanTarget)
  deriving Repr

/-- Explicit `DecidableEq (PlanNode S)` without requiring `DecidableEq` on `Signature` (axiom-free). -/
instance instDecidableEqPlanNode {Ty Eff : Type} {S : Signature Ty Eff} :
    DecidableEq (PlanNode S)
  | .op u₁ n₁, .op u₂ n₂ =>
      if h1 : u₁ = u₂ then
        if h2 : n₁ = n₂ then isTrue (by subst h1; subst h2; rfl)
        else isFalse (fun h => by injection h with _ hn; exact h2 hn)
      else isFalse (fun h => by injection h with hu _; exact h1 hu)
  | .branch s₁ c₁ t₁ f₁, .branch s₂ c₂ t₂ f₂ =>
      if h1 : s₁ = s₂ then
        if h2 : c₁ = c₂ then
          if h3 : t₁ = t₂ then
            if h4 : f₁ = f₂ then isTrue (by subst h1; subst h2; subst h3; subst h4; rfl)
            else isFalse (fun h => by injection h with _ _ _ hf; exact h4 hf)
          else isFalse (fun h => by injection h with _ _ ht _; exact h3 ht)
        else isFalse (fun h => by injection h with _ hc _ _; exact h2 hc)
      else isFalse (fun h => by injection h with hs _ _ _; exact h1 hs)
  | .op _ _, .branch _ _ _ _ => isFalse (fun h => by cases h)
  | .branch _ _ _ _, .op _ _ => isFalse (fun h => by cases h)

/-- Bottom-up acyclic realization plan: every edge `.node j _` inside `nodes[i]` has `j < i`. -/
structure Plan {Ty Eff : Type} (S : Signature Ty Eff) where
  nodes : List (PlanNode S)
  entry : PlanTarget
  deriving Repr

/-! ### Axiom-free constructive helpers -/

/-- Remove duplicates from a list while preserving first-occurrence order (axiom-free). -/
def dedupAux {α : Type} [DecidableEq α] : List α → List α → List α
  | _, [] => []
  | seen, x :: xs =>
      if seen.contains x then dedupAux seen xs
      else x :: dedupAux (x :: seen) xs

def dedupList {α : Type} [DecidableEq α] (xs : List α) : List α :=
  dedupAux [] xs

/-- Look up a key in an association list (axiom-free). -/
def assocLookup {α β : Type} [DecidableEq α] (k : α) : List (α × β) → Option β
  | [] => none
  | (k', v) :: rest => if k = k' then some v else assocLookup k rest

/-- Apply edge value-coalescing bindings `(targetRef, sourceRef)` to a `ValRef`. -/
def applyBindings (bindings : List (ValRef × ValRef)) (ref : ValRef) : ValRef :=
  match assocLookup ref bindings with
  | none => ref
  | some ref' => ref'

/-- Input value references consumed by a primitive `.op` node `u` in `r`. -/
def Region.opValArgs {Ty Eff : Type} {S : Signature Ty Eff} (r : Region S) (u : NodeId) :
    List ValRef :=
  match nth? r.nodes u with
  | none => []
  | some nd =>
      match nd with
      | .op _ vs _ => vs
      | .select _ _ _ _ => []
      | .gamma _ _ _ _ => []
      | .theta _ _ _ => []

namespace Plan

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- Live value references required to enter `tgt`, given already-computed `layout` for `j < i`.
Each entry in `layout` is `(bypassRefs, boxInRefs)`. -/
def targetLive (layout : List (List ValRef × List ValRef)) : PlanTarget → List ValRef
  | .exit outs => dedupList outs
  | .node j bindings =>
      let (bp, args) := nthD layout j ([], [])
      dedupList ((bp ++ args).map (applyBindings bindings))

/-- Compute the `(bypassRefs, boxInRefs)` entry for one `PlanNode` given earlier entries `acc`. -/
def liveEntry (r : Region S) (acc : List (List ValRef × List ValRef)) :
    PlanNode S → List ValRef × List ValRef
  | .op u next =>
      let afterLive := targetLive acc next
      let outRefs := r.nodeOutRefs u
      let bp := dedupList (afterLive.filter fun ref => !(outRefs.contains ref))
      (bp, r.opValArgs u)
  | .branch _ cond onTrue onFalse =>
      let bp := dedupList (targetLive acc onTrue ++ targetLive acc onFalse)
      (bp, [cond])

/-- Compute `(bypassRefs_i, boxInRefs_i)` for every node `i` in `plan.nodes` in a single
forward pass (since bottom-up plans only jump to `j < i`). -/
def computeLiveAux (r : Region S) :
    List (PlanNode S) → List (List ValRef × List ValRef) → List (List ValRef × List ValRef)
  | [], acc => acc
  | nd :: rest, acc =>
      computeLiveAux r rest (acc ++ [liveEntry r acc nd])

def computeLive (r : Region S) (plan : Plan S) : List (List ValRef × List ValRef) :=
  computeLiveAux r plan.nodes []

/-- Compile a `PlanTarget` from source context `srcCtx` into a Layer 2 `WireRoute`. -/
def compileTarget (layout : List (List ValRef × List ValRef)) (srcCtx : List ValRef) :
    PlanTarget → WireRoute
  | .exit outs =>
      ⟨.exit 0, outs.map (indexOf srcCtx)⟩
  | .node j bindings =>
      let (bp, args) := nthD layout j ([], [])
      let needed := (bp ++ args).map (applyBindings bindings)
      ⟨.box j 0 0, needed.map (indexOf srcCtx)⟩

/-- Lower each `PlanNode` to its `(BoxSpec S, List (Option WireRoute))` pair. -/
def lowerNodes (r : Region S) (boolTy : Ty) (layout : List (List ValRef × List ValRef)) :
    Nat → List (PlanNode S) → Option (List (BoxSpec S) × List (List (Option WireRoute)))
  | _, [] => some ([], [])
  | idx, nd :: rest =>
      let bp := (nthD layout idx ([], [])).1
      let bpBoundary : Boundary Ty := [r.refTypes bp]
      match nd with
      | .op u next =>
          match nth? r.nodes u with
          | none => none
          | some rnd =>
              match rnd with
              | .op o _ _ =>
                  let bspec : BoxSpec S := ⟨.op o, bpBoundary⟩
                  let afterCtx := bp ++ r.nodeOutRefs u
                  let route := compileTarget layout afterCtx next
                  match lowerNodes r boolTy layout (idx + 1) rest with
                  | none => none
                  | some (bs, aft) => some (bspec :: bs, [some route] :: aft)
              | .select _ _ _ _ => none
              | .gamma _ _ _ _ => none
              | .theta _ _ _ => none
      | .branch _ _ onTrue onFalse =>
          let bspec : BoxSpec S := ⟨.branch boolTy, bpBoundary⟩
          let rTrue := compileTarget layout bp onTrue
          let rFalse := compileTarget layout bp onFalse
          match lowerNodes r boolTy layout (idx + 1) rest with
          | none => none
          | some (bs, aft) => some (bspec :: bs, [some rTrue, some rFalse] :: aft)

/-- Compile any bottom-up symbolic `Plan S` into a concrete Layer 2 `Para_×(Int(Poly_★))`
`WiringDiagram S` with minimal live bypasses `M_i` and exact `∇` tail sharing. -/
def toWiring (r : Region S) (boolTy : Ty) (plan : Plan S) : Option (WiringDiagram S) :=
  match r.outValTypes? with
  | none => none
  | some outTys =>
      let layout := plan.computeLive r
      let initCtx := (List.range r.inVals.length).map ValRef.arg
      let entryRoute := compileTarget layout initCtx plan.entry
      match lowerNodes r boolTy layout 0 plan.nodes with
      | none => none
      | some (boxes, afterBox) =>
          some {
            outerIn  := [r.inVals]
            outerOut := [outTys]
            boxes    := boxes
            entry    := [some entryRoute]
            afterBox := afterBox
          }

/-! ### Universal soundness of `Plan.toWiring` (in `Prop`) -/

section Soundness

theorem mem_dedupAux_iff {α : Type} [DecidableEq α] (seen xs : List α) (x : α) :
    x ∈ dedupAux seen xs ↔ x ∈ xs ∧ x ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupAux]
  | cons y ys ih =>
    unfold dedupAux
    by_cases hseen : seen.contains y = true
    · have hy : y ∈ seen := List.contains_iff_mem.mp hseen
      simp only [hseen, ↓reduceIte, ih, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => subst heq; exact absurd hy h2
        | inr htail => exact ⟨htail, h2⟩
    · have hsf : seen.contains y = false := Bool.eq_false_iff.mpr hseen
      have hynot : y ∉ seen := fun hm => hseen (List.contains_iff_mem.mpr hm)
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl heq => subst heq; exact ⟨Or.inl rfl, hynot⟩
        | inr h => exact ⟨Or.inr h.1, fun hm => h.2 (Or.inr hm)⟩
      · intro ⟨h1, h2⟩
        cases h1 with
        | inl heq => exact Or.inl heq
        | inr htail =>
          by_cases hxy : x = y
          · exact Or.inl hxy
          · exact Or.inr ⟨htail, fun hm => by
              cases hm with
              | inl heq => exact hxy heq
              | inr hms => exact h2 hms⟩

@[simp] theorem mem_dedupList_iff {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    x ∈ dedupList xs ↔ x ∈ xs := by
  simp [dedupList, mem_dedupAux_iff]

theorem assocLookup_mem {α β : Type} [DecidableEq α] {k : α} {v : β} {bs : List (α × β)}
    (h : assocLookup k bs = some v) : (k, v) ∈ bs := by
  induction bs with
  | nil => simp [assocLookup] at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    unfold assocLookup at h
    by_cases hk : k = k'
    · subst hk
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self ..
    · simp only [hk, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem applyBindings_valOf {Val : Ty → Type} {valOf : ValRef → Option (Tagged Val)}
    {bindings : List (ValRef × ValRef)}
    (hbind : ∀ p ∈ bindings, valOf p.1 = valOf p.2) (ref : ValRef) :
    valOf (applyBindings bindings ref) = valOf ref := by
  unfold applyBindings
  cases h : assocLookup ref bindings with
  | none => rfl
  | some ref' => exact (hbind (ref, ref') (assocLookup_mem h)).symm

theorem mapM_applyBindings {Val : Ty → Type} {valOf : ValRef → Option (Tagged Val)}
    {bindings : List (ValRef × ValRef)}
    (hbind : ∀ p ∈ bindings, valOf p.1 = valOf p.2) (refs : List ValRef) :
    (refs.map (applyBindings bindings)).mapM valOf = refs.mapM valOf := by
  induction refs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.mapM_cons, bind, Option.bind,
      applyBindings_valOf hbind a, ih]

theorem computeLiveAux_length (r : Region S) (nds : List (PlanNode S))
    (acc : List (List ValRef × List ValRef)) :
    (computeLiveAux r nds acc).length = acc.length + nds.length := by
  induction nds generalizing acc with
  | nil => simp [computeLiveAux]
  | cons nd rest ih =>
    simp only [computeLiveAux, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem computeLiveAux_prefix (r : Region S) (nds : List (PlanNode S))
    (acc : List (List ValRef × List ValRef)) (j : Nat) (hj : j < acc.length) :
    (computeLiveAux r nds acc)[j]? = acc[j]? := by
  induction nds generalizing acc with
  | nil => rfl
  | cons nd rest ih =>
    simp only [computeLiveAux]
    have hj' : j < (acc ++ [liveEntry r acc nd]).length := by simp; omega
    rw [ih (acc ++ [liveEntry r acc nd]) hj', List.getElem?_append_left hj]

/-- Specification of `computeLiveAux` at index `acc.length + k`. -/
theorem computeLiveAux_getElem? (r : Region S) (nds : List (PlanNode S))
    (acc : List (List ValRef × List ValRef)) (k : Nat) (nd : PlanNode S)
    (hnd : nds[k]? = some nd) :
    ∃ pre,
      pre.length = acc.length + k ∧
      (∀ j, j < pre.length → (computeLiveAux r nds acc)[j]? = pre[j]?) ∧
      (computeLiveAux r nds acc)[acc.length + k]? = some (liveEntry r pre nd) := by
  induction nds generalizing acc k with
  | nil => simp at hnd
  | cons hd rest ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hnd
      subst hnd
      refine ⟨acc, rfl, fun j hj => computeLiveAux_prefix r (hd :: rest) acc j hj, ?_⟩
      simp only [computeLiveAux, Nat.add_zero]
      have hlt : acc.length < (acc ++ [liveEntry r acc hd]).length := by simp
      rw [computeLiveAux_prefix r rest (acc ++ [liveEntry r acc hd]) acc.length hlt,
        List.getElem?_append_right (Nat.le_refl _)]
      simp
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hnd
      rcases ih (acc ++ [liveEntry r acc hd]) k' hnd with ⟨pre, hlen, hpre, hget⟩
      have hlen' : pre.length = acc.length + (k' + 1) := by
        simp only [List.length_append, List.length_singleton] at hlen; omega
      have hidx : (acc ++ [liveEntry r acc hd]).length + k' = acc.length + (k' + 1) := by
        simp only [List.length_append, List.length_singleton]; omega
      refine ⟨pre, hlen', ?_, ?_⟩
      · intro j hj
        simpa only [computeLiveAux] using hpre j hj
      · simpa only [computeLiveAux, hidx] using hget

theorem targetLive_congr {l₁ l₂ : List (List ValRef × List ValRef)} {tgt : PlanTarget}
    (h : match tgt with | .exit _ => True | .node j _ => l₁[j]? = l₂[j]?) :
    targetLive l₁ tgt = targetLive l₂ tgt := by
  cases tgt with
  | exit _ => rfl
  | node j bindings =>
    simp only [targetLive, nthD, nth?_eq_getElem?]
    rw [h]

/-- Target index bound predicate (avoids dependent `match` desugaring in lemmas). -/
def TargetLt (bound : Nat) : PlanTarget → Prop
  | .exit _ => True
  | .node k _ => k < bound

theorem TargetLt.mono {a b : Nat} {tgt : PlanTarget} (h : TargetLt a tgt) (hle : a ≤ b) :
    TargetLt b tgt := by
  cases tgt with
  | exit _ => trivial
  | node k _ => exact Nat.lt_of_lt_of_le h hle

/-- Structural well-formedness of a bottom-up acyclic `Plan`:
every edge `.node j _` inside node `i` satisfies `j < i`, every `.op u` refers to a real
`.op` node in `r`, every live bypass ref is well-typed, and entry live refs are region args. -/
structure WellFormed (r : Region S) (plan : Plan S) : Prop where
  nodes_wf : ∀ (i : PlanId) (nd : PlanNode S), plan.nodes[i]? = some nd →
    match nd with
    | .op u next =>
        (∃ o vs es, r.nodes[u]? = some (.op o vs es)) ∧ TargetLt i next
    | .branch _ _ onTrue onFalse =>
        TargetLt i onTrue ∧ TargetLt i onFalse
  entry_lt : TargetLt plan.nodes.length plan.entry
  entry_live_sub : ∀ ref ∈ targetLive (plan.computeLive r) plan.entry,
    ref ∈ (List.range r.inVals.length).map ValRef.arg
  bypass_typed : ∀ (i : PlanId) (bp args : List ValRef),
    (plan.computeLive r)[i]? = some (bp, args) →
    ∀ ref ∈ bp, (r.valRefType? ref).isSome

theorem targetLive_mem_of_node {layout : List (List ValRef × List ValRef)}
    {j : PlanId} {bindings : List (ValRef × ValRef)} {bp args : List ValRef}
    (hlay : layout[j]? = some (bp, args)) {ref : ValRef}
    (href : ref ∈ (bp ++ args).map (applyBindings bindings)) :
    ref ∈ targetLive layout (.node j bindings) := by
  simp only [targetLive, nthD, nth?_eq_getElem?, hlay, mem_dedupList_iff]
  exact href

theorem targetLive_mem_of_exit {layout : List (List ValRef × List ValRef)}
    {outs : List ValRef} {ref : ValRef} (href : ref ∈ outs) :
    ref ∈ targetLive layout (.exit outs) := by
  simp only [targetLive, mem_dedupList_iff]
  exact href

theorem match_target_congr {l₁ l₂ : List (List ValRef × List ValRef)} {tgt : PlanTarget}
    {bound : Nat}
    (hlt : TargetLt bound tgt)
    (heq : ∀ j, j < bound → l₁[j]? = l₂[j]?) :
    targetLive l₁ tgt = targetLive l₂ tgt := by
  apply targetLive_congr
  cases tgt with
  | exit _ => trivial
  | node j _ => exact heq j hlt

/-- Specification of `computeLive` at node `i` for a bottom-up well-formed `Plan`. -/
theorem computeLive_op {r : Region S} {plan : Plan S} (hpwf : plan.WellFormed r)
    {i : PlanId} {u : NodeId} {next : PlanTarget}
    (hnd : plan.nodes[i]? = some (.op u next)) :
    (plan.computeLive r)[i]? =
      some (dedupList ((targetLive (plan.computeLive r) next).filter
        fun ref => !(r.nodeOutRefs u).contains ref), r.opValArgs u) := by
  rcases computeLiveAux_getElem? r plan.nodes [] i (.op u next) hnd with ⟨pre, hlen, hpre, hget⟩
  have hlt := (hpwf.nodes_wf i (.op u next) hnd).2
  have hlen' : pre.length = i := by simpa using hlen
  have htl : targetLive pre next = targetLive (plan.computeLive r) next :=
    match_target_congr hlt (fun j hj => (hpre j (hlen'.symm ▸ hj)).symm)
  simpa only [computeLive, liveEntry, List.length_nil, Nat.zero_add, htl] using hget

theorem computeLive_branch {r : Region S} {plan : Plan S} (hpwf : plan.WellFormed r)
    {i : PlanId} {sel : NodeId} {cond : ValRef} {onTrue onFalse : PlanTarget}
    (hnd : plan.nodes[i]? = some (.branch sel cond onTrue onFalse)) :
    (plan.computeLive r)[i]? =
      some (dedupList (targetLive (plan.computeLive r) onTrue ++
        targetLive (plan.computeLive r) onFalse), [cond]) := by
  rcases computeLiveAux_getElem? r plan.nodes [] i (.branch sel cond onTrue onFalse) hnd with
    ⟨pre, hlen, hpre, hget⟩
  have ⟨hltT, hltF⟩ := hpwf.nodes_wf i (.branch sel cond onTrue onFalse) hnd
  have hlen' : pre.length = i := by simpa using hlen
  have htlT : targetLive pre onTrue = targetLive (plan.computeLive r) onTrue :=
    match_target_congr hltT (fun j hj => (hpre j (hlen'.symm ▸ hj)).symm)
  have htlF : targetLive pre onFalse = targetLive (plan.computeLive r) onFalse :=
    match_target_congr hltF (fun j hj => (hpre j (hlen'.symm ▸ hj)).symm)
  simpa only [computeLive, liveEntry, List.length_nil, Nat.zero_add, htlT, htlF] using hget

/-- `lowerNodes` always succeeds on a well-formed `Plan`, preserving indices 1-to-1. -/
theorem lowerNodes_some {r : Region S} {boolTy : Ty} {layout : List (List ValRef × List ValRef)}
    (idx : Nat) (nds : List (PlanNode S))
    (hnds : ∀ (k : Nat) (u : NodeId) (next : PlanTarget), nds[k]? = some (PlanNode.op u next) →
      ∃ o vs es, r.nodes[u]? = some (Node.op o vs es)) :
    ∃ bs aft,
      lowerNodes r boolTy layout idx nds = some (bs, aft) ∧
      bs.length = nds.length ∧
      aft.length = nds.length ∧
      (∀ (k : Nat) (u : NodeId) (next : PlanTarget) (o : S.Op) (vs : List ValRef)
        (es : List (Eff × EffRef Eff)),
        nds[k]? = some (PlanNode.op u next) →
        r.nodes[u]? = some (Node.op o vs es) →
        let bp := (nthD layout (idx + k) ([], [])).1
        bs[k]? = some ⟨.op o, [r.refTypes bp]⟩ ∧
        aft[k]? = some [some (compileTarget layout (bp ++ r.nodeOutRefs u) next)]) ∧
      (∀ (k : Nat) (sel : NodeId) (cond : ValRef) (onTrue onFalse : PlanTarget),
        nds[k]? = some (PlanNode.branch sel cond onTrue onFalse) →
        let bp := (nthD layout (idx + k) ([], [])).1
        bs[k]? = some ⟨.branch boolTy, [r.refTypes bp]⟩ ∧
        aft[k]? = some [some (compileTarget layout bp onTrue),
                        some (compileTarget layout bp onFalse)]) := by
  induction nds generalizing idx with
  | nil =>
    refine ⟨[], [], rfl, rfl, rfl, ?_, ?_⟩
    · intro k _ _ _ _ _ hk; simp at hk
    · intro k _ _ _ _ hk; simp at hk
  | cons nd rest ih =>
    have hrest : ∀ (k : Nat) (u : NodeId) (next : PlanTarget), rest[k]? = some (PlanNode.op u next) →
        ∃ o vs es, r.nodes[u]? = some (Node.op o vs es) :=
      fun k u next hk => hnds (k + 1) u next (by simpa using hk)
    rcases ih (idx + 1) hrest with ⟨bs, aft, hrec, hlenB, hlenA, hop, hbr⟩
    cases nd with
    | op u next =>
      rcases hnds 0 u next rfl with ⟨o, vs, es, hru⟩
      let bp := (nthD layout idx ([], [])).1
      refine ⟨⟨.op o, [r.refTypes bp]⟩ :: bs,
              [some (compileTarget layout (bp ++ r.nodeOutRefs u) next)] :: aft,
              ?_, by simp [hlenB], by simp [hlenA], ?_, ?_⟩
      · simp only [lowerNodes, nth?_eq_getElem?, hru, hrec, bp]
      · intro k u' next' o' vs' es' hk hru'
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          injection hk with hu hnx; subst hu; subst hnx
          rw [hru] at hru'
          injection hru' with heq; injection heq with ho _ _
          subst ho
          exact ⟨rfl, rfl⟩
        | succ k' =>
          have hadd : idx + (k' + 1) = (idx + 1) + k' := by omega
          simpa only [List.getElem?_cons_succ, hadd] using
            hop k' u' next' o' vs' es' (by simpa using hk) hru'
      · intro k sel cond onTrue onFalse hk
        cases k with
        | zero => simp at hk
        | succ k' =>
          have hadd : idx + (k' + 1) = (idx + 1) + k' := by omega
          simpa only [List.getElem?_cons_succ, hadd] using
            hbr k' sel cond onTrue onFalse (by simpa using hk)
    | branch sel cond onTrue onFalse =>
      let bp := (nthD layout idx ([], [])).1
      refine ⟨⟨.branch boolTy, [r.refTypes bp]⟩ :: bs,
              [some (compileTarget layout bp onTrue),
               some (compileTarget layout bp onFalse)] :: aft,
              ?_, by simp [hlenB], by simp [hlenA], ?_, ?_⟩
      · simp only [lowerNodes, hrec, bp]
      · intro k u' next' o' vs' es' hk hru'
        cases k with
        | zero => simp at hk
        | succ k' =>
          have hadd : idx + (k' + 1) = (idx + 1) + k' := by omega
          simpa only [List.getElem?_cons_succ, hadd] using
            hop k' u' next' o' vs' es' (by simpa using hk) hru'
      · intro k sel' cond' onTrue' onFalse' hk
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          injection hk with h1 h2 h3 h4; subst h1; subst h2; subst h3; subst h4
          exact ⟨rfl, rfl⟩
        | succ k' =>
          have hadd : idx + (k' + 1) = (idx + 1) + k' := by omega
          simpa only [List.getElem?_cons_succ, hadd] using
            hbr k' sel' cond' onTrue' onFalse' (by simpa using hk)

/-! ### Typing and effect-frontier lemmas for `SelectValuation` -/

/-- Every defined `ValRef` in a `SelectValuation` of a well-formed acyclic region has its declared type. -/
theorem selectValuation_typed {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {asBool : Tagged Val → Option Bool}
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (hargs : TypedVals r.inVals argVals)
    (val : Region.SelectValuation sem asBool r argVals s₀) :
    ∀ ref t v, r.valRefType? ref = some t → val.valOf ref = some v → v.1 = t := by
  rcases hwf.acyclic with ⟨topo, htopo⟩
  have hnode_typed : ∀ (k : Nat) (u : NodeId), topo[k]? = some u →
      ∀ (p : Nat) (t : Ty) (v : Tagged Val),
        r.valRefType? (.res u p) = some t → val.valOf (.res u p) = some v → v.1 = t := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro u hu p t v ht hv
      have harg_or_prev : ∀ (xs : List ValRef) (ts : List Ty) (ys : List (Tagged Val)),
          (∀ ref ∈ xs, match ref with
            | .arg _ => True
            | .res w _ => ∃ j, j < k ∧ topo[j]? = some w) →
          xs.mapM r.valRefType? = some ts →
          xs.mapM val.valOf = some ys →
          TypedVals ts ys := by
        intro xs
        induction xs with
        | nil =>
          intro ts ys _ hts hys
          simp at hts hys; subst hts; subst hys; trivial
        | cons x xs ihx =>
          intro ts ys hdep hts hys
          simp only [List.mapM_cons, bind, Option.bind] at hts hys
          cases htx : r.valRefType? x with
          | none => simp [htx] at hts
          | some tx =>
            simp [htx] at hts
            cases hts' : xs.mapM r.valRefType? with
            | none => simp [hts'] at hts
            | some ts' =>
              simp [hts'] at hts; subst hts
              cases hvx : val.valOf x with
              | none => simp [hvx] at hys
              | some vx =>
                simp [hvx] at hys
                cases hys' : xs.mapM val.valOf with
                | none => simp [hys'] at hys
                | some ys' =>
                  simp [hys'] at hys; subst hys
                  constructor
                  · have hdx := hdep x (List.mem_cons_self ..)
                    cases x with
                    | arg idx =>
                      simp [Region.valRefType?] at htx
                      have hlt : idx < argVals.length := by
                        rw [← Region.typedVals_length hargs]
                        exact (List.getElem?_eq_some_iff.mp htx).1
                      have haeq := val.arg_eq idx hlt
                      rw [hvx] at haeq
                      exact Region.typedVals_getElem? hargs htx haeq.symm
                    | res w q =>
                      rcases hdx with ⟨j, hjlt, hj⟩
                      exact ih j hjlt w hj q tx vx htx hvx
                  · exact ihx ts' ys' (fun r' hr' => hdep r' (List.mem_cons_of_mem x hr')) hts' hys'
      have hu_lt : u < r.nodes.length := (htopo.mem_iff u).mp (List.mem_of_getElem? hu)
      have hgetu : ∃ nd, r.nodes[u]? = some nd :=
        ⟨r.nodes[u]'hu_lt, List.getElem?_eq_getElem hu_lt⟩
      rcases hgetu with ⟨nd, hnd⟩
      have hdep_prev : ∀ ref ∈ nd.valInputs,
          (r.valRefType? ref).isSome →
          match ref with
          | .arg _ => True
          | .res w _ => ∃ j, j < k ∧ topo[j]? = some w := by
        intro ref href htr
        cases ref with
        | arg _ => trivial
        | res w q =>
          have hw_dep : w ∈ nd.deps := by
            simp only [Node.deps, List.mem_append, List.mem_filterMap]
            left; exact ⟨.res w q, href, rfl⟩
          simp only [Region.valRefType?, nth?_eq_getElem?] at htr
          have hw_lt : w < r.nodes.length := by
            cases hnw : r.nodes[w]? with
            | none => simp [hnw] at htr
            | some _ => exact (List.getElem?_eq_some_iff.mp hnw).1
          rcases List.getElem_of_mem ((htopo.mem_iff w).mpr hw_lt) with ⟨j, hjlt, hj⟩
          have hj_opt : topo[j]? = some w := by rw [List.getElem?_eq_getElem hjlt, hj]
          exact ⟨j, htopo.respects_deps k j u w nd hu hj_opt hnd hw_dep, hj_opt⟩
      cases hwf.opOrSelect u nd hnd with
      | inl hop =>
        rcases hop with ⟨o, vs, es, rfl⟩
        have hdef : S.effects o ≠ [] ∨ ∃ q, (val.valOf (.res u q)).isSome :=
          Or.inr ⟨p, by simp [hv]⟩
        rcases val.op_eq u o vs es hnd hdef with ⟨vIn, fpIn, vOut, fpOut, hvIn, _, heval, hvOut, _⟩
        have hwf_u := hwf.op_wf u o vs es hnd
        have hvIn_typed : TypedVals (S.inVals o) vIn := by
          apply harg_or_prev vs (S.inVals o) vIn _ hwf_u.2.2.1 hvIn
          intro ref href
          exact hdep_prev ref href (Region.mapM_mem_isSome hwf_u.2.2.1 href)
        have hvOut_typed : TypedVals (S.outVals o) vOut :=
          hlaw.out_typed o vIn fpIn vOut fpOut hvIn_typed heval
        simp only [Region.valRefType?, nth?_eq_getElem?, hnd] at ht
        have hpv := hvOut p
        rw [hv] at hpv
        exact Region.typedVals_getElem? hvOut_typed ht hpv.symm
      | inr hsel =>
        rcases hsel with ⟨outTys, c, ts, fs, rfl⟩
        rcases val.select_eq u outTys c ts fs hnd ⟨p, by simp [hv]⟩ with ⟨_, b, _, _, hT, hF⟩
        have ⟨_, hts_wf, hfs_wf⟩ := hwf.select_wf u outTys c ts fs hnd
        simp only [Region.valRefType?, nth?_eq_getElem?, hnd] at ht
        cases b with
        | true =>
          rcases hT rfl with ⟨vOut, hvOut_m, hvOut_eq⟩
          have hvOut_typed : TypedVals outTys vOut := by
            apply harg_or_prev ts outTys vOut _ hts_wf hvOut_m
            intro ref href
            exact hdep_prev ref (by simp [Node.valInputs, href]) (Region.mapM_mem_isSome hts_wf href)
          have hpv := hvOut_eq p
          rw [hv] at hpv
          exact Region.typedVals_getElem? hvOut_typed ht hpv.symm
        | false =>
          rcases hF rfl with ⟨vOut, hvOut_m, hvOut_eq⟩
          have hvOut_typed : TypedVals outTys vOut := by
            apply harg_or_prev fs outTys vOut _ hfs_wf hvOut_m
            intro ref href
            exact hdep_prev ref (by simp [Node.valInputs, href]) (Region.mapM_mem_isSome hfs_wf href)
          have hpv := hvOut_eq p
          rw [hv] at hpv
          exact Region.typedVals_getElem? hvOut_typed ht hpv.symm
  intro ref t v ht hv
  cases ref with
  | arg idx =>
    simp [Region.valRefType?] at ht
    have hlt : idx < argVals.length := by
      rw [← Region.typedVals_length hargs]
      exact (List.getElem?_eq_some_iff.mp ht).1
    have haeq := val.arg_eq idx hlt
    rw [hv] at haeq
    exact Region.typedVals_getElem? hargs ht haeq.symm
  | res u p =>
    have hu_lt : u < r.nodes.length := by
      simp only [Region.valRefType?, nth?_eq_getElem?] at ht
      cases hnu : r.nodes[u]? with
      | none => simp [hnu] at ht
      | some _ => exact (List.getElem?_eq_some_iff.mp hnu).1
    rcases List.getElem_of_mem ((htopo.mem_iff u).mpr hu_lt) with ⟨k, hklt, hk⟩
    have hk_opt : topo[k]? = some u := by rw [List.getElem?_eq_getElem hklt, hk]
    exact hnode_typed k u hk_opt p t v ht hv

theorem selectValuation_op_out_len {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {asBool : Tagged Val → Option Bool}
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (hargs : TypedVals r.inVals argVals)
    (val : Region.SelectValuation sem asBool r argVals s₀)
    {u : NodeId} {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
    {vIn vOut : List (Tagged Val)} {fpIn fpOut : Footprint Part}
    (hnd : r.nodes[u]? = some (.op o vs es))
    (hvIn : vs.mapM val.valOf = some vIn)
    (heval : sem.eval o vIn fpIn = some (vOut, fpOut)) :
    (S.outVals o).length = vOut.length := by
  have hwf_u := hwf.op_wf u o vs es hnd
  have hvIn_typed : TypedVals (S.inVals o) vIn := by
    have aux : ∀ (xs : List ValRef) (ts : List Ty) (ys : List (Tagged Val)),
        xs.mapM r.valRefType? = some ts → xs.mapM val.valOf = some ys → TypedVals ts ys := by
      intro xs
      induction xs with
      | nil => intro ts ys hts hys; simp at hts hys; subst hts; subst hys; trivial
      | cons x xs ihx =>
        intro ts ys hts hys
        simp only [List.mapM_cons, bind, Option.bind] at hts hys
        cases htx : r.valRefType? x with
        | none => simp [htx] at hts
        | some tx =>
          simp [htx] at hts
          cases hts' : xs.mapM r.valRefType? with
          | none => simp [hts'] at hts
          | some ts' =>
            simp [hts'] at hts; subst hts
            cases hvx : val.valOf x with
            | none => simp [hvx] at hys
            | some vx =>
              simp [hvx] at hys
              cases hys' : xs.mapM val.valOf with
              | none => simp [hys'] at hys
              | some ys' =>
                simp [hys'] at hys; subst hys
                exact ⟨selectValuation_typed hlaw hwf hargs val x tx vx htx hvx,
                       ihx ts' ys' hts' hys'⟩
    exact aux vs (S.inVals o) vIn hwf_u.2.2.1 hvIn
  exact Region.typedVals_length (hlaw.out_typed o vIn fpIn vOut fpOut hvIn_typed heval)

/-- Effect-frontier invariant for `SelectValuation` (identical to M1's `FrontierState`). -/
structure SelectFrontier {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {r : Region S}
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀)
    (done : List NodeId) (s : State Part) : Prop where
  active : ∀ e, e ∈ r.inEffs →
    ∃ ref₀, Region.TokenFrontier r done e ref₀ ∧
      (∀ ref, Region.TokenFrontier r done e ref → ref = ref₀) ∧
      val.effOf e ref₀ = some (s e)
  outside_unproduced : ∀ e, e ∉ r.inEffs → ∀ ref, ¬ Region.ProducedIn r done e ref
  outside_frame : ∀ e, e ∉ r.inEffs → s e = s₀ e

theorem SelectFrontier.val_of_frontier {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {r : Region S}
    {argVals : List (Tagged Val)} {s₀ s : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀} {done : List NodeId}
    (hf : SelectFrontier val done s) {e : Eff} {ref : EffRef Eff}
    (htf : Region.TokenFrontier r done e ref) :
    e ∈ r.inEffs ∧ val.effOf e ref = some (s e) := by
  have he : e ∈ r.inEffs := by
    by_cases h : e ∈ r.inEffs
    · exact h
    · exact absurd htf.1 (hf.outside_unproduced e h ref)
  rcases hf.active e he with ⟨ref₀, _, huniq, hval⟩
  rw [huniq ref htf]
  exact ⟨he, hval⟩

theorem selectFrontier_nil {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {r : Region S}
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀) :
    SelectFrontier val [] s₀ where
  active e he := by
    refine ⟨.entry e, ⟨⟨rfl, he⟩, ?_⟩, ?_, val.entry_eq e he⟩
    · intro ⟨w, hw, _⟩; cases hw
    · intro ref ⟨hprod, _⟩
      cases ref with
      | entry _ => rcases hprod with ⟨rfl, _⟩; rfl
      | after _ _ => rcases hprod with ⟨_, hv, _⟩; cases hv
  outside_unproduced e hnotin ref hprod := by
    cases ref with
    | entry _ => rcases hprod with ⟨rfl, he⟩; exact hnotin he
    | after _ _ => rcases hprod with ⟨_, hv, _⟩; cases hv
  outside_frame _ _ := rfl

theorem selectFrontier_step_pure {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {asBool : Tagged Val → Option Bool}
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {argVals : List (Tagged Val)} {s₀ s : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀)
    {u : NodeId} {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
    (hnd : r.nodes[u]? = some (.op o vs es))
    (hpure : S.effects o = [])
    (hdef : ∃ p, (val.valOf (.res u p)).isSome) :
    ∃ vIn vOut fpOut,
      vs.mapM val.valOf = some vIn ∧
      sem.eval o vIn [] = some (vOut, fpOut) ∧
      sem.stepGlobal o vIn s = some (vOut, s) ∧
      (∀ p, val.valOf (.res u p) = vOut[p]?) := by
  have hes_nil : es = [] := by
    have hkeys := (hwf.op_wf u o vs es hnd).2.1
    rw [hpure] at hkeys
    cases es with
    | nil => rfl
    | cons _ _ => simp at hkeys
  subst hes_nil
  rcases val.op_eq u o vs [] hnd (Or.inr hdef) with
    ⟨vIn, fpIn, vOut, fpOut, hvIn, hfpIn, heval, hvOut, _⟩
  simp at hfpIn
  subst hfpIn
  have hfpOut_nil : fpOut = [] := by
    cases fpOut with
    | nil => rfl
    | cons p _ =>
      have hmem := hlaw.footprint_sub o vIn [] vOut _ heval p (List.mem_cons_self ..)
      rw [hpure] at hmem
      cases hmem
  subst hfpOut_nil
  refine ⟨vIn, vOut, [], hvIn, heval, ?_, hvOut⟩
  unfold OpSem.stepGlobal
  simp [hpure, readFootprint, heval, applyFootprint]

theorem selectFrontier_step_eff {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {asBool : Tagged Val → Option Bool}
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {argVals : List (Tagged Val)} {s₀ s : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀)
    {done : List NodeId} {u : NodeId} {o : S.Op} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)}
    (hf : SelectFrontier val done s)
    (hu_fresh : u ∉ done)
    (hnd : r.nodes[u]? = some (.op o vs es))
    (heff : S.effects o ≠ [])
    (heff_deps : ∀ e v, (e, EffRef.after v e) ∈ es → v ∈ done)
    (hno_cons : ∀ w ∈ done, ∀ (ow : S.Op) (vsw : List ValRef)
      (esw : List (Eff × EffRef Eff)), r.nodes[w]? = some (.op ow vsw esw) →
      ∀ e, (e, EffRef.after u e) ∉ esw) :
    ∃ vIn fpIn vOut fpOut,
      vs.mapM val.valOf = some vIn ∧
      sem.eval o vIn fpIn = some (vOut, fpOut) ∧
      sem.stepGlobal o vIn s = some (vOut, applyFootprint s fpOut) ∧
      (∀ p, val.valOf (.res u p) = vOut[p]?) ∧
      SelectFrontier val (u :: done) (applyFootprint s fpOut) := by
  rcases hwf.op_wf u o vs es hnd with ⟨_, hes_keys, _, hes_prod⟩
  rcases val.op_eq u o vs es hnd (Or.inl heff) with
    ⟨vIn, fpIn, vOut, fpOut, hvIn, hfpIn, heval, hvOut, hfpOut_val⟩
  have hes_frontier : ∀ p ∈ es, Region.TokenFrontier r done p.1 p.2 := by
    intro ⟨e, ref⟩ hmem
    have hprod_r := hes_prod (e, ref) hmem
    constructor
    · cases ref with
      | entry _ => exact hprod_r
      | after v e' =>
        dsimp only [Region.EffProduced] at hprod_r
        rcases hprod_r with ⟨heq_e, ov, vsv, esv, hnv, hev⟩
        subst e'
        exact ⟨rfl, heff_deps e v hmem, ov, vsv, esv, hnv, hev⟩
    · intro ⟨w, hw, ow, vsw, esw, hnw, hmemw⟩
      have heq := hwf.eff_linear_nodes u w o ow vs vsw es esw e ref hnd hnw hmem hmemw
      exact hu_fresh (heq ▸ hw)
  have hes_val : ∀ p ∈ es, val.effOf p.1 p.2 = some (s p.1) := fun p hp =>
    (hf.val_of_frontier (hes_frontier p hp)).2
  have hfpIn_eq : fpIn = readFootprint s (S.effects o) := by
    have h1 := Region.mapM_eff_eq_readFootprint (effOf := val.effOf) hes_val
    rw [hes_keys] at h1
    rw [h1] at hfpIn
    injection hfpIn with heq
    exact heq.symm
  have hstep : sem.stepGlobal o vIn s = some (vOut, applyFootprint s fpOut) := by
    unfold OpSem.stepGlobal
    rw [← hfpIn_eq, heval]
  have heff_in_region : ∀ e ∈ S.effects o, e ∈ r.inEffs := by
    intro e he
    rw [← hes_keys] at he
    rcases List.mem_map.mp he with ⟨⟨e', ref⟩, hmem, heq⟩
    simp at heq; subst heq
    exact (hf.val_of_frontier (hes_frontier (e', ref) hmem)).1
  have hnodup_fp := hlaw.footprint_nodup o vIn fpIn vOut fpOut heval
  have hsub_fp := hlaw.footprint_sub o vIn fpIn vOut fpOut heval
  have hcomp_fp := hlaw.footprint_complete o vIn fpIn vOut fpOut heval
  refine ⟨vIn, fpIn, vOut, fpOut, hvIn, heval, hstep, hvOut, ?_, ?_, ?_⟩
  · intro e he_in
    by_cases he_op : e ∈ S.effects o
    · have htf_new : Region.TokenFrontier r (u :: done) e (.after u e) := by
        refine ⟨⟨rfl, List.mem_cons_self .., o, vs, es, hnd, he_op⟩, ?_⟩
        intro ⟨w, hw, ow, vsw, esw, hnw, hmemw⟩
        cases List.mem_cons.mp hw with
        | inl hwu =>
          subst w
          rw [hnd] at hnw
          injection hnw with heq; injection heq with ho hvs hes
          subst ho; subst hvs; subst hes
          exact hu_fresh (heff_deps e u hmemw)
        | inr hwdone => exact hno_cons w hwdone ow vsw esw hnw e hmemw
      have hhas_ref : ∃ ref_u, (e, ref_u) ∈ es := by
        have he' : e ∈ es.map Prod.fst := hes_keys ▸ he_op
        rcases List.mem_map.mp he' with ⟨⟨e', ref_u⟩, hmem, heq⟩
        simp at heq; subst heq; exact ⟨ref_u, hmem⟩
      rcases hhas_ref with ⟨ref_u, href_u_mem⟩
      rcases hf.active e he_in with ⟨ref₀, _, huniq₀, _⟩
      have href_u_eq : ref_u = ref₀ := huniq₀ ref_u (hes_frontier (e, ref_u) href_u_mem)
      rcases hcomp_fp e he_op with ⟨v₀, hv₀⟩
      refine ⟨.after u e, htf_new, ?_, ?_⟩
      · intro ref ⟨hprod, hnotcons⟩
        cases ref with
        | after v e' =>
          by_cases hvu : v = u
          · subst hvu; rcases hprod with ⟨rfl, _, _⟩; rfl
          · exfalso
            have hprod_done : Region.ProducedIn r done e (.after v e') := by
              rcases hprod with ⟨rfl, hv, ov, vsv, esv, hnv, hev⟩
              cases List.mem_cons.mp hv with
              | inl heq => exact absurd heq hvu
              | inr hvdone => exact ⟨rfl, hvdone, ov, vsv, esv, hnv, hev⟩
            have hnotcons_done : ¬ Region.ConsumedIn r done e (.after v e') :=
              fun ⟨w, hw, rest⟩ => hnotcons ⟨w, List.mem_cons_of_mem u hw, rest⟩
            have heq0 := huniq₀ (.after v e') ⟨hprod_done, hnotcons_done⟩
            rw [← href_u_eq] at heq0
            exact hnotcons ⟨u, List.mem_cons_self .., o, vs, es, hnd, heq0 ▸ href_u_mem⟩
        | entry e' =>
          exfalso
          have hnotcons_done : ¬ Region.ConsumedIn r done e (.entry e') :=
            fun ⟨w, hw, rest⟩ => hnotcons ⟨w, List.mem_cons_of_mem u hw, rest⟩
          have heq0 := huniq₀ (.entry e') ⟨hprod, hnotcons_done⟩
          rw [← href_u_eq] at heq0
          exact hnotcons ⟨u, List.mem_cons_self .., o, vs, es, hnd, heq0 ▸ href_u_mem⟩
      · rw [applyFootprint_mem s fpOut hnodup_fp hv₀]
        exact hfpOut_val e v₀ hv₀
    · have hnot_fp : ∀ p ∈ fpOut, p.1 ≠ e := fun p hp hpe => he_op (hpe ▸ hsub_fp p hp)
      have hnot_es : ∀ ref, (e, ref) ∉ es := by
        intro ref hmem
        have : e ∈ es.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hmem
        rw [hes_keys] at this; exact he_op this
      rcases hf.active e he_in with ⟨ref₀, htf₀, huniq₀, hval₀⟩
      have hiff : ∀ ref, Region.TokenFrontier r (u :: done) e ref ↔
          Region.TokenFrontier r done e ref := by
        intro ref; constructor
        · intro ⟨hprod, hnotcons⟩
          refine ⟨?_, fun ⟨w, hw, rest⟩ => hnotcons ⟨w, List.mem_cons_of_mem u hw, rest⟩⟩
          cases ref with
          | entry _ => exact hprod
          | after v e' =>
            rcases hprod with ⟨rfl, hv, ov, vsv, esv, hnv, hev⟩
            cases List.mem_cons.mp hv with
            | inl hvu =>
              subst v; rw [hnd] at hnv
              injection hnv with heq; injection heq with ho _ _; subst ho
              exact absurd hev he_op
            | inr hvdone => exact ⟨rfl, hvdone, ov, vsv, esv, hnv, hev⟩
        · intro ⟨hprod, hnotcons⟩
          refine ⟨?_, ?_⟩
          · cases ref with
            | entry _ => exact hprod
            | after v e' => rcases hprod with ⟨rfl, hv, rest⟩; exact ⟨rfl, List.mem_cons_of_mem u hv, rest⟩
          · intro ⟨w, hw, ow, vsw, esw, hnw, hmemw⟩
            cases List.mem_cons.mp hw with
            | inl hwu =>
              subst w; rw [hnd] at hnw
              injection hnw with heq; injection heq with ho hvs hes
              subst ho; subst hvs; subst hes; exact hnot_es ref hmemw
            | inr hwdone => exact hnotcons ⟨w, hwdone, ow, vsw, esw, hnw, hmemw⟩
      refine ⟨ref₀, (hiff ref₀).mpr htf₀, fun ref htf => huniq₀ ref ((hiff ref).mp htf), ?_⟩
      rw [applyFootprint_other s fpOut hnot_fp]; exact hval₀
  · intro e hnotin ref hprod
    cases ref with
    | entry _ => exact hf.outside_unproduced e hnotin (.entry _) hprod
    | after v e' =>
      rcases hprod with ⟨heq_e, hv, ov, vsv, esv, hnv, hev⟩
      cases heq_e
      cases List.mem_cons.mp hv with
      | inl hvu =>
        subst v; rw [hnd] at hnv
        injection hnv with heq; injection heq with ho _ _; subst ho
        exact hnotin (heff_in_region e hev)
      | inr hvdone =>
        exact hf.outside_unproduced e hnotin (.after v e) ⟨rfl, hvdone, ov, vsv, esv, hnv, hev⟩
  · intro e hnotin
    have he_notop : e ∉ S.effects o := fun he => hnotin (heff_in_region e he)
    have hnot_fp : ∀ p ∈ fpOut, p.1 ≠ e := fun p hp hpe => he_notop (hpe ▸ hsub_fp p hp)
    rw [applyFootprint_other s fpOut hnot_fp]
    exact hf.outside_frame e hnotin

theorem selectFrontier_final {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {argVals : List (Tagged Val)} {s₀ s sOut : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀} {done : List NodeId}
    (hf : SelectFrontier val done s)
    (houtEffs : ∀ e ref, (e, ref) ∈ r.outEffs → val.effOf e ref = some (sOut e))
    (houtFrame : ∀ e, e ∉ r.inEffs → sOut e = s₀ e)
    (hdone_all : ∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
      r.nodes[u]? = some (.op o vs es) → S.effects o ≠ [] → u ∈ done) :
    s = sOut := by
  funext e
  by_cases he : e ∈ r.inEffs
  · have he_out : e ∈ r.outEffs.map Prod.fst := hwf.outEffs_keys ▸ he
    rcases List.mem_map.mp he_out with ⟨⟨e', ref⟩, hmem, heq⟩
    simp at heq; subst heq
    have htf : Region.TokenFrontier r done e' ref := by
      constructor
      · have hpr := hwf.outEffs_produced (e', ref) hmem
        cases ref with
        | entry _ => exact hpr
        | after v e'' =>
          dsimp only [Region.EffProduced] at hpr
          rcases hpr with ⟨heq_e, ov, vsv, esv, hnv, hev⟩
          subst e''
          have hne : S.effects ov ≠ [] := fun hnil => by rw [hnil] at hev; cases hev
          exact ⟨rfl, hdone_all v ov vsv esv hnv hne, ov, vsv, esv, hnv, hev⟩
      · intro ⟨w, _, ow, vsw, esw, hnw, hmemw⟩
        exact hwf.eff_linear_exit w ow vsw esw e' ref hnw hmemw hmem
    have h1 := (hf.val_of_frontier htf).2
    have h2 := houtEffs e' ref hmem
    rw [h1] at h2
    injection h2
  · rw [hf.outside_frame e he, houtFrame e he]

/-- Inductive semantic validity certificate for a `PlanTarget` under a declarative `SelectValuation`.
Pure ops may execute 0, 1, or multiple times (handling call-by-need, call-by-name, and speculation);
effectful ops execute linearly once along every path; branch arms only require validity of the
taken branch (faithfully supporting non-strict `select` and partial pure operations!). -/
inductive ValidTarget {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    (r : Region S) (plan : Plan S)
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀)
    (resVals : List (Tagged Val)) :
    List NodeId → PlanTarget → Prop where
  | exit {done : List NodeId} {outs : List ValRef}
      (houts : outs.mapM val.valOf = some resVals)
      (hdone_all : ∀ (u : NodeId) (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
        r.nodes[u]? = some (.op o vs es) → S.effects o ≠ [] → u ∈ done) :
      ValidTarget r plan val resVals done (.exit outs)
  | node_op_pure {done : List NodeId} {j : PlanId} {bindings : List (ValRef × ValRef)}
      {u : NodeId} {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
      {next : PlanTarget}
      (hplan : plan.nodes[j]? = some (.op u next))
      (hrnode : r.nodes[u]? = some (.op o vs es))
      (hpure : S.effects o = [])
      (hbind : ∀ p ∈ bindings, val.valOf p.1 = val.valOf p.2)
      (hbp_def : ∀ ref ∈ (nthD (plan.computeLive r) j ([], [])).1, (val.valOf ref).isSome)
      (hstep_pure : ∃ vIn vOut, vs.mapM val.valOf = some vIn ∧
        sem.eval o vIn [] = some (vOut, []) ∧ ∀ p, val.valOf (.res u p) = vOut[p]?)
      (hnext : ValidTarget r plan val resVals done next) :
      ValidTarget r plan val resVals done (.node j bindings)
  | node_op_eff {done : List NodeId} {j : PlanId} {bindings : List (ValRef × ValRef)}
      {u : NodeId} {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
      {next : PlanTarget}
      (hplan : plan.nodes[j]? = some (.op u next))
      (hrnode : r.nodes[u]? = some (.op o vs es))
      (heff : S.effects o ≠ [])
      (hbind : ∀ p ∈ bindings, val.valOf p.1 = val.valOf p.2)
      (hbp_def : ∀ ref ∈ (nthD (plan.computeLive r) j ([], [])).1, (val.valOf ref).isSome)
      (hu_fresh : u ∉ done)
      (heff_deps : ∀ e v, (e, EffRef.after v e) ∈ es → v ∈ done)
      (hno_cons : ∀ w ∈ done, ∀ (ow : S.Op) (vsw : List ValRef)
        (esw : List (Eff × EffRef Eff)), r.nodes[w]? = some (.op ow vsw esw) →
        ∀ e, (e, EffRef.after u e) ∉ esw)
      (hnext : ValidTarget r plan val resVals (u :: done) next) :
      ValidTarget r plan val resVals done (.node j bindings)
  | node_branch {done : List NodeId} {j : PlanId} {bindings : List (ValRef × ValRef)}
      {sel : NodeId} {cond : ValRef} {onTrue onFalse : PlanTarget}
      {cVal : Tagged Val} {b : Bool}
      (hplan : plan.nodes[j]? = some (.branch sel cond onTrue onFalse))
      (hbind : ∀ p ∈ bindings, val.valOf p.1 = val.valOf p.2)
      (hbp_def : ∀ ref ∈ (nthD (plan.computeLive r) j ([], [])).1, (val.valOf ref).isSome)
      (hcond : val.valOf cond = some cVal)
      (hbool : asBool cVal = some b)
      (hbranch : ValidTarget r plan val resVals done (if b then onTrue else onFalse)) :
      ValidTarget r plan val resVals done (.node j bindings)

/-- Exact step count of a `ValidTarget` derivation (always `≤ plan.nodes.length` for acyclic plans). -/
theorem validTarget_steps_le {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {plan : Plan S}
    {argVals resVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    {done : List NodeId} {tgt : PlanTarget}
    (hvt : ValidTarget r plan val resVals done tgt) :
    match tgt with
    | .exit _ => True
    | .node j _ => j < plan.nodes.length := by
  cases hvt with
  | exit => trivial
  | node_op_pure hplan => exact (List.getElem?_eq_some_iff.mp hplan).1
  | node_op_eff hplan => exact (List.getElem?_eq_some_iff.mp hplan).1
  | node_branch hplan => exact (List.getElem?_eq_some_iff.mp hplan).1

theorem mapM_valOf_range_arg_select {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {r : Region S}
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀) (hlen : r.inVals.length = argVals.length) :
    ((List.range r.inVals.length).map ValRef.arg).mapM val.valOf = some argVals := by
  have aux : ∀ k (hk : k ≤ argVals.length),
      ((List.range k).map ValRef.arg).mapM val.valOf = some (argVals.take k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hk_lt : k < argVals.length := hk
      have harg : val.valOf (.arg k) = argVals[k]? := val.arg_eq k hk_lt
      have hget : argVals[k]? = some (argVals[k]'hk_lt) := List.getElem?_eq_getElem hk_lt
      have hsingle : ([ValRef.arg k]).mapM val.valOf = some [argVals[k]'hk_lt] := by
        simp [harg, hget, pure]
      rw [Region.mapM_append (ih (Nat.le_of_succ_le hk)) hsingle]
      congr 1
      rw [List.take_succ_eq_append_getElem hk_lt]
  rw [hlen, aux argVals.length (Nat.le_refl _), List.take_length]

theorem mapM_valOf_nodeOutRefs_select {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {r : Region S}
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Region.SelectValuation sem asBool r argVals s₀)
    {u : NodeId} {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
    {vOutputs : List (Tagged Val)}
    (hnode : r.nodes[u]? = some (.op o vs es))
    (hlen : (S.outVals o).length = vOutputs.length)
    (hres : ∀ p, val.valOf (.res u p) = vOutputs[p]?) :
    (r.nodeOutRefs u).mapM val.valOf = some vOutputs := by
  unfold Region.nodeOutRefs
  rw [nth?_eq_getElem?, hnode]
  dsimp only
  have aux : ∀ k (hk : k ≤ vOutputs.length),
      ((List.range k).map (ValRef.res u)).mapM val.valOf = some (vOutputs.take k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.map_singleton]
      have hk_lt : k < vOutputs.length := hk
      have hget : vOutputs[k]? = some (vOutputs[k]'hk_lt) := List.getElem?_eq_getElem hk_lt
      have hsingle : ([ValRef.res u k]).mapM val.valOf = some [vOutputs[k]'hk_lt] := by
        simp [hres k, hget, pure]
      rw [Region.mapM_append (ih (Nat.le_of_succ_le hk)) hsingle]
      congr 1
      rw [List.take_succ_eq_append_getElem hk_lt]
  rw [hlen, aux vOutputs.length (Nat.le_refl _), List.take_length]

/-- **Universal Layer 2 Soundness Theorem**:
For ANY well-formed acyclic `Plan S` (speculative, duplicating, call-by-need, or tail-shared `∇`)
and ANY well-formed Layer 1 `.op` + `.select` region `r`, if `plan.entry` satisfies `ValidTarget`
under a declarative `SelectValuation`, then `plan.toWiring r boolTy` succeeds and produces a
concrete Layer 2 `WiringDiagram S` whose operational trajectory execution returns the exact same
`(resVals, sOut)` within `plan.nodes.length + 1` steps! -/
theorem toWiring_sound {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (hlaw : sem.Lawful) (asBool : Tagged Val → Option Bool)
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {plan : Plan S} (hpwf : plan.WellFormed r)
    {argVals resVals : List (Tagged Val)} {s₀ sOut : State Part}
    (hargs : TypedVals r.inVals argVals)
    (val : Region.SelectValuation sem asBool r argVals s₀)
    (houtEffs : ∀ e ref, (e, ref) ∈ r.outEffs → val.effOf e ref = some (sOut e))
    (houtFrame : ∀ e, e ∉ r.inEffs → sOut e = s₀ e)
    (hvalid : ValidTarget r plan val resVals [] plan.entry) :
    ∃ w, plan.toWiring r boolTy = some w ∧
      ∃ log, w.exec sem asBool (plan.nodes.length + 1) 0 argVals s₀ =
        some (0, resVals, sOut, log) := by
  rcases Region.mapM_some_of_forall hwf.outVals_typed with ⟨outTys, houtTys⟩
  let layout := plan.computeLive r
  let initCtx := (List.range r.inVals.length).map ValRef.arg
  have hlower_pre : ∀ (k : Nat) (u : NodeId) (next : PlanTarget),
      plan.nodes[k]? = some (PlanNode.op u next) →
      ∃ o vs es, r.nodes[u]? = some (Node.op o vs es) :=
    fun k u next hk => (hpwf.nodes_wf k (.op u next) hk).1
  rcases lowerNodes_some (r := r) (boolTy := boolTy) (layout := layout) 0 plan.nodes hlower_pre with
    ⟨boxes, afterBox, hlower, hlenB, hlenA, hbox_op, hbox_br⟩
  let w : WiringDiagram S := {
    outerIn  := [r.inVals]
    outerOut := [outTys]
    boxes    := boxes
    entry    := [some (compileTarget layout initCtx plan.entry)]
    afterBox := afterBox
  }
  refine ⟨w, ?_, ?_⟩
  · simp only [toWiring, Region.outValTypes?, houtTys, hlower, layout, initCtx, w]
  · -- Core induction over `ValidTarget`: any valid target runs to `(0, resVals, sOut, _)`
    have hrun : ∀ (done : List NodeId) (tgt : PlanTarget),
        ValidTarget r plan val resVals done tgt →
        ∀ (srcCtx : List ValRef) (srcVals : List (Tagged Val)) (s : State Part)
          (fuel : Nat) (logRev : List Nat),
          srcCtx.mapM val.valOf = some srcVals →
          (∀ ref ∈ targetLive layout tgt, ref ∈ srcCtx) →
          SelectFrontier val done s →
          TargetLt fuel tgt →
          ∃ log,
            (match WiringDiagram.routeVals (compileTarget layout srcCtx tgt) srcVals with
             | none => none
             | some (dest, vals) => w.runFromDest sem asBool fuel dest vals s logRev) =
               some (0, resVals, sOut, log) := by
      intro done tgt hvt
      induction hvt with
      | exit houts hdone_all =>
        intro srcCtx srcVals s fuel logRev hsrc hsub hfront _
        have hsub' : ∀ ref ∈ _, ref ∈ srcCtx := fun ref href => hsub ref (targetLive_mem_of_exit href)
        have hs_eq : s = sOut := selectFrontier_final hwf hfront houtEffs houtFrame hdone_all
        refine ⟨logRev.reverse, ?_⟩
        simp only [compileTarget, WiringDiagram.routeVals]
        rw [Region.pullPorts_indexOf hsrc houts hsub']
        simp only [WiringDiagram.runFromDest, hs_eq]
      | @node_op_pure done j bindings u o vs es next hplan hrnode hpure hbind hbp_def hstep_pure hnext ih =>
        intro srcCtx srcVals s fuel logRev hsrc hsub hfront hfuel
        have hlay := computeLive_op hpwf hplan
        have hbp_args : nthD layout j ([], []) =
            (dedupList ((targetLive layout next).filter fun ref => !(r.nodeOutRefs u).contains ref),
             r.opValArgs u) := by
          simp only [nthD, nth?_eq_getElem?, layout, hlay]
        let bp := (nthD layout j ([], [])).1
        have hbp_eq : bp = dedupList ((targetLive layout next).filter fun ref => !(r.nodeOutRefs u).contains ref) := by
          simp only [bp, hbp_args]
        have hargs_eq : (nthD layout j ([], [])).2 = vs := by
          simp only [hbp_args, Region.opValArgs, nth?_eq_getElem?, hrnode]
        rcases Region.mapM_some_of_forall hbp_def with ⟨bpVals, hbpVals⟩
        rcases hstep_pure with ⟨vIn, vOut, hvIn, heval, hvOut⟩
        have hstepGlobal : sem.stepGlobal o vIn s = some (vOut, s) := by
          unfold OpSem.stepGlobal
          simp [hpure, readFootprint, heval, applyFootprint]
        have hpull_mapM : ((bp ++ vs).map (applyBindings bindings)).mapM val.valOf =
            some (bpVals ++ vIn) := by
          rw [mapM_applyBindings hbind, Region.mapM_append hbpVals hvIn]
        have hpull_sub : ∀ ref ∈ (bp ++ vs).map (applyBindings bindings), ref ∈ srcCtx := by
          intro ref href
          apply hsub ref
          apply targetLive_mem_of_node (by simpa only [layout] using hlay)
          have hrw : r.opValArgs u = vs := by
            simp only [Region.opValArgs, nth?_eq_getElem?, hrnode]
          rw [hrw, ← hbp_eq]
          exact href
        have hbpTyped : ∀ ref ∈ (nthD layout j ([], [])).1, (r.valRefType? ref).isSome := by
          intro ref href
          exact hpwf.bypass_typed j bp (r.opValArgs u) (by rw [hbp_eq]; exact hlay) ref href
        have hbpLen : Boundary.portCount [r.refTypes (nthD layout j ([], [])).1] 0 = bpVals.length := by
          simp only [Boundary.portCount, nth?, Region.refTypes_length hbpTyped,
            Region.mapM_length hbpVals, layout]
        have hvOut_len : (S.outVals o).length = vOut.length :=
          selectValuation_op_out_len hlaw hwf hargs val hrnode hvIn heval
        have houtRefs_m : (r.nodeOutRefs u).mapM val.valOf = some vOut :=
          mapM_valOf_nodeOutRefs_select val hrnode hvOut_len hvOut
        have hafterVals : (bp ++ r.nodeOutRefs u).mapM val.valOf = some (bpVals ++ vOut) :=
          Region.mapM_append hbpVals houtRefs_m
        have hafterSub : ∀ ref ∈ targetLive layout next, ref ∈ bp ++ r.nodeOutRefs u := by
          intro ref href
          by_cases hmem : ref ∈ r.nodeOutRefs u
          · exact List.mem_append_right _ hmem
          · apply List.mem_append_left
            rw [hbp_eq, mem_dedupList_iff, List.mem_filter]
            refine ⟨href, ?_⟩
            simp [hmem]
        rcases hbox_op j u next o vs es hplan hrnode with ⟨hbox_j, haft_j⟩
        cases fuel with
        | zero => simp [TargetLt] at hfuel
        | succ fuel' =>
          have hj_lt_next : TargetLt fuel' next :=
            (hpwf.nodes_wf j (.op u next) hplan).2.mono (Nat.le_of_lt_succ hfuel)
          rcases ih (bp ++ r.nodeOutRefs u) (bpVals ++ vOut) s fuel' (j :: logRev)
            hafterVals hafterSub hfront hj_lt_next with ⟨log, hlog⟩
          refine ⟨log, ?_⟩
          simp only [compileTarget, WiringDiagram.routeVals]
          have hpull : PolyMap.pullPorts
              (((nthD layout j ([], [])).1 ++ (nthD layout j ([], [])).2).map (applyBindings bindings)
                |>.map (indexOf srcCtx)) srcVals = some (bpVals ++ vIn) := by
            rw [hargs_eq]
            exact Region.pullPorts_indexOf hsrc hpull_mapM hpull_sub
          rw [hpull]
          simp only [WiringDiagram.runFromDest, w, nth?_eq_getElem?,
            Nat.zero_add] at hbox_j haft_j ⊢
          rw [hbox_j, haft_j]
          dsimp only
          rw [hbpLen, Region.splitAt_append]
          dsimp only
          rw [hstepGlobal]
          simp only [Boundary.prodCase, BoxKind.outBoundary, Nat.zero_mul, Nat.add_zero,
            List.getElem?_cons_zero]
          simpa only [w, bp] using hlog
      | @node_op_eff done j bindings u o vs es next hplan hrnode heff hbind hbp_def
          hu_fresh heff_deps hno_cons hnext ih =>
        intro srcCtx srcVals s fuel logRev hsrc hsub hfront hfuel
        have hlay := computeLive_op hpwf hplan
        have hbp_args : nthD layout j ([], []) =
            (dedupList ((targetLive layout next).filter fun ref => !(r.nodeOutRefs u).contains ref),
             r.opValArgs u) := by
          simp only [nthD, nth?_eq_getElem?, layout, hlay]
        let bp := (nthD layout j ([], [])).1
        have hbp_eq : bp = dedupList ((targetLive layout next).filter fun ref => !(r.nodeOutRefs u).contains ref) := by
          simp only [bp, hbp_args]
        have hargs_eq : (nthD layout j ([], [])).2 = vs := by
          simp only [hbp_args, Region.opValArgs, nth?_eq_getElem?, hrnode]
        rcases Region.mapM_some_of_forall hbp_def with ⟨bpVals, hbpVals⟩
        rcases selectFrontier_step_eff hlaw hwf val hfront hu_fresh hrnode heff heff_deps hno_cons with
          ⟨vIn, fpIn, vOut, fpOut, hvIn, heval, hstepGlobal, hvOut, hfront'⟩
        have hpull_mapM : ((bp ++ vs).map (applyBindings bindings)).mapM val.valOf =
            some (bpVals ++ vIn) := by
          rw [mapM_applyBindings hbind, Region.mapM_append hbpVals hvIn]
        have hpull_sub : ∀ ref ∈ (bp ++ vs).map (applyBindings bindings), ref ∈ srcCtx := by
          intro ref href
          apply hsub ref
          apply targetLive_mem_of_node (by simpa only [layout] using hlay)
          have hrw : r.opValArgs u = vs := by
            simp only [Region.opValArgs, nth?_eq_getElem?, hrnode]
          rw [hrw, ← hbp_eq]
          exact href
        have hbpTyped : ∀ ref ∈ (nthD layout j ([], [])).1, (r.valRefType? ref).isSome := by
          intro ref href
          exact hpwf.bypass_typed j bp (r.opValArgs u) (by rw [hbp_eq]; exact hlay) ref href
        have hbpLen : Boundary.portCount [r.refTypes (nthD layout j ([], [])).1] 0 = bpVals.length := by
          simp only [Boundary.portCount, nth?, Region.refTypes_length hbpTyped,
            Region.mapM_length hbpVals, layout]
        have hvOut_len : (S.outVals o).length = vOut.length :=
          selectValuation_op_out_len hlaw hwf hargs val hrnode hvIn heval
        have houtRefs_m : (r.nodeOutRefs u).mapM val.valOf = some vOut :=
          mapM_valOf_nodeOutRefs_select val hrnode hvOut_len hvOut
        have hafterVals : (bp ++ r.nodeOutRefs u).mapM val.valOf = some (bpVals ++ vOut) :=
          Region.mapM_append hbpVals houtRefs_m
        have hafterSub : ∀ ref ∈ targetLive layout next, ref ∈ bp ++ r.nodeOutRefs u := by
          intro ref href
          by_cases hmem : ref ∈ r.nodeOutRefs u
          · exact List.mem_append_right _ hmem
          · apply List.mem_append_left
            rw [hbp_eq, mem_dedupList_iff, List.mem_filter]
            refine ⟨href, ?_⟩
            simp [hmem]
        rcases hbox_op j u next o vs es hplan hrnode with ⟨hbox_j, haft_j⟩
        cases fuel with
        | zero => simp [TargetLt] at hfuel
        | succ fuel' =>
          have hj_lt_next : TargetLt fuel' next :=
            (hpwf.nodes_wf j (.op u next) hplan).2.mono (Nat.le_of_lt_succ hfuel)
          rcases ih (bp ++ r.nodeOutRefs u) (bpVals ++ vOut) (applyFootprint s fpOut) fuel'
            (j :: logRev) hafterVals hafterSub hfront' hj_lt_next with ⟨log, hlog⟩
          refine ⟨log, ?_⟩
          simp only [compileTarget, WiringDiagram.routeVals]
          have hpull : PolyMap.pullPorts
              (((nthD layout j ([], [])).1 ++ (nthD layout j ([], [])).2).map (applyBindings bindings)
                |>.map (indexOf srcCtx)) srcVals = some (bpVals ++ vIn) := by
            rw [hargs_eq]
            exact Region.pullPorts_indexOf hsrc hpull_mapM hpull_sub
          rw [hpull]
          simp only [WiringDiagram.runFromDest, w, nth?_eq_getElem?,
            Nat.zero_add] at hbox_j haft_j ⊢
          rw [hbox_j, haft_j]
          dsimp only
          rw [hbpLen, Region.splitAt_append]
          dsimp only
          rw [hstepGlobal]
          simp only [Boundary.prodCase, BoxKind.outBoundary, Nat.zero_mul, Nat.add_zero,
            List.getElem?_cons_zero]
          simpa only [w, bp] using hlog
      | @node_branch done j bindings sel cond onTrue onFalse cVal b hplan hbind hbp_def
          hcond hbool hbranch ih =>
        intro srcCtx srcVals s fuel logRev hsrc hsub hfront hfuel
        have hlay := computeLive_branch hpwf hplan
        have hbp_args : nthD layout j ([], []) =
            (dedupList (targetLive layout onTrue ++ targetLive layout onFalse), [cond]) := by
          simp only [nthD, nth?_eq_getElem?, layout, hlay]
        let bp := (nthD layout j ([], [])).1
        have hbp_eq : bp = dedupList (targetLive layout onTrue ++ targetLive layout onFalse) := by
          simp only [bp, hbp_args]
        have hargs_eq : (nthD layout j ([], [])).2 = [cond] := by
          simp only [hbp_args]
        rcases Region.mapM_some_of_forall hbp_def with ⟨bpVals, hbpVals⟩
        have hcond_m : ([cond]).mapM val.valOf = some [cVal] := by simp [hcond, pure]
        have hpull_mapM : ((bp ++ [cond]).map (applyBindings bindings)).mapM val.valOf =
            some (bpVals ++ [cVal]) := by
          rw [mapM_applyBindings hbind, Region.mapM_append hbpVals hcond_m]
        have hpull_sub : ∀ ref ∈ (bp ++ [cond]).map (applyBindings bindings), ref ∈ srcCtx := by
          intro ref href
          apply hsub ref
          apply targetLive_mem_of_node (by simpa only [layout] using hlay)
          rw [← hbp_eq]
          exact href
        have hbpTyped : ∀ ref ∈ (nthD layout j ([], [])).1, (r.valRefType? ref).isSome := by
          intro ref href
          exact hpwf.bypass_typed j bp [cond] (by rw [hbp_eq]; exact hlay) ref href
        have hbpLen : Boundary.portCount [r.refTypes (nthD layout j ([], [])).1] 0 = bpVals.length := by
          simp only [Boundary.portCount, nth?, Region.refTypes_length hbpTyped,
            Region.mapM_length hbpVals, layout]
        have hsubBranch : ∀ ref ∈ targetLive layout (if b then onTrue else onFalse), ref ∈ bp := by
          intro ref href
          rw [hbp_eq, mem_dedupList_iff, List.mem_append]
          cases b with
          | true => exact Or.inl href
          | false => exact Or.inr href
        rcases hbox_br j sel cond onTrue onFalse hplan with ⟨hbox_j, haft_j⟩
        cases fuel with
        | zero => simp [TargetLt] at hfuel
        | succ fuel' =>
          have hj_lt_br : TargetLt fuel' (if b then onTrue else onFalse) := by
            have ⟨hltT, hltF⟩ := hpwf.nodes_wf j (.branch sel cond onTrue onFalse) hplan
            cases b with
            | true => exact hltT.mono (Nat.le_of_lt_succ hfuel)
            | false => exact hltF.mono (Nat.le_of_lt_succ hfuel)
          rcases ih bp bpVals s fuel' (j :: logRev) hbpVals hsubBranch hfront hj_lt_br with ⟨log, hlog⟩
          refine ⟨log, ?_⟩
          simp only [compileTarget, WiringDiagram.routeVals]
          have hpull : PolyMap.pullPorts
              (((nthD layout j ([], [])).1 ++ (nthD layout j ([], [])).2).map (applyBindings bindings)
                |>.map (indexOf srcCtx)) srcVals = some (bpVals ++ [cVal]) := by
            rw [hargs_eq]
            exact Region.pullPorts_indexOf hsrc hpull_mapM hpull_sub
          rw [hpull]
          simp only [WiringDiagram.runFromDest, w, nth?_eq_getElem?,
            Nat.zero_add] at hbox_j haft_j ⊢
          rw [hbox_j, haft_j]
          dsimp only
          rw [hbpLen, Region.splitAt_append]
          dsimp only
          rw [hbool]
          simp only [Boundary.prodCase, BoxKind.outBoundary, Nat.zero_mul, Nat.zero_add]
          cases b with
          | true =>
            simp only [↓reduceIte, List.getElem?_cons_zero]
            simpa only [↓reduceIte, w, bp] using hlog
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.getElem?_cons_succ, List.getElem?_cons_zero]
            simpa only [Bool.false_eq_true, ↓reduceIte, w, bp] using hlog
    have hinitVals : initCtx.mapM val.valOf = some argVals :=
      mapM_valOf_range_arg_select val (Region.typedVals_length hargs)
    have hfuel0 : TargetLt (plan.nodes.length + 1) plan.entry :=
      hpwf.entry_lt.mono (Nat.le_succ _)
    rcases hrun [] plan.entry hvalid initCtx argVals s₀ (plan.nodes.length + 1) []
      hinitVals hpwf.entry_live_sub (selectFrontier_nil val) hfuel0 with ⟨log, hlog⟩
    refine ⟨log, ?_⟩
    simp only [WiringDiagram.exec, nth?_eq_getElem?, w, List.getElem?_cons_zero]
    cases hrv : WiringDiagram.routeVals (compileTarget layout initCtx plan.entry) argVals with
    | none => simp [hrv] at hlog
    | some _ => simpa [hrv, w] using hlog

end Soundness

end Plan

end Sonatina
