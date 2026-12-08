import Sonatina.Rvsdg
import Sonatina.Wiring

/-!
# Layer 1 → Layer 2 Sequentialization (Straight-Line DAG Scheduling)

Compiles an unordered op-only Layer 1 RVSDG (`Region S`) together with a topological schedule
`sched : List NodeId` into a concrete Layer 2 `Para_×(Int(Poly_★))` wiring diagram
(`WiringDiagram S`), computing minimal live-value bypass polynomials `M_t` at each box.

Proves `toWiring_sound` (in `Prop`): for every well-formed op-only region, every declarative
`Region.Eval` valuation, and every valid topological schedule `sched`, executing the emitted
Layer 2 `WiringDiagram` yields the exact same output values and final global state, with
executed box sequence matching `sched`. Consequently, any two valid schedules—including
schedules that reorder operations on disjoint `Eff` tokens—produce identical results
(`schedules_agree`).
-/

set_option autoImplicit false

namespace Sonatina

/-! ### Constructive list helpers (axiom-free) -/

/-- Find the first index of `x` in `xs`. -/
def indexOf? {α : Type} [DecidableEq α] (x : α) : List α → Option Nat
  | [] => none
  | y :: ys =>
      if x = y then some 0
      else (indexOf? x ys).map Nat.succ

/-- Look up the first index of `x` in `xs`, defaulting to `0`. -/
def indexOf {α : Type} [DecidableEq α] (xs : List α) (x : α) : Nat :=
  match indexOf? x xs with
  | some i => i
  | none => 0

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-! ### Schedule enumeration (constructive, axiom-free) -/

/-- Whether node `u` is unscheduled and all of its value and effect predecessors are in `done`. -/
def isReady (r : Region S) (done : List NodeId) (u : NodeId) : Bool :=
  if done.contains u then false
  else
    match nth? r.nodes u with
    | some nd => nd.deps.all fun v => done.contains v
    | none => false

/-- All currently ready nodes in `r` given already-scheduled nodes `done`. -/
def readyNodes (r : Region S) (done : List NodeId) : List NodeId :=
  (List.range r.nodes.length).filter (isReady r done)

/-- Enumerate all valid topological schedules of `r` with remaining count `rem`. -/
def allSchedulesAux (r : Region S) : Nat → List NodeId → List (List NodeId)
  | 0, done => [done.reverse]
  | k + 1, done =>
      (r.readyNodes done).flatMap fun u => allSchedulesAux r k (u :: done)

/-- All valid topological schedules of `r` (empty if `r` has a cycle). -/
def allSchedules (r : Region S) : List (List NodeId) :=
  r.allSchedulesAux r.nodes.length []

/-! ### Lowering a scheduled Layer 1 region to a Layer 2 `Int(Poly_★)` + `Para_×` wiring diagram -/

/-- Value references used by any node in `tail` or by the region's outputs `r.outVals`. -/
def neededByTail (r : Region S) (tail : List NodeId) : List ValRef :=
  (tail.flatMap fun u =>
    match nth? r.nodes u with
    | some nd => nd.valInputs
    | none => []) ++ r.outVals

/-- Prune `ctx` to the exact subset of live value references needed after the current step. -/
def liveCut (ctx : List ValRef) (needed : List ValRef) : List ValRef :=
  ctx.filter fun ref => needed.contains ref

/-- Output `ValRef`s produced by node `u` (when `u` is an `.op` node). -/
def nodeOutRefs (r : Region S) (u : NodeId) : List ValRef :=
  match nth? r.nodes u with
  | none => []
  | some nd =>
      match nd with
      | .op o _ _ => (List.range (S.outVals o).length).map (ValRef.res u)
      | .select _ _ _ _ => []
      | .gamma _ _ _ _ => []
      | .theta _ _ _ => []

/-- Type of a list of `ValRef`s (dropping any ill-typed entries). -/
def refTypes (r : Region S) (refs : List ValRef) : List Ty :=
  refs.filterMap r.valRefType?

/-- Build the `BoxSpec` and outgoing `WireRoute` for each scheduled node along `sched`,
tracking the active context `ctx` and current box index `idx`. -/
def buildBoxes (r : Region S) :
    Nat → List ValRef → List NodeId → Option (List (BoxSpec S) × List (List (Option WireRoute)))
  | _, _, [] => some ([], [])
  | idx, ctx, u :: tail =>
      match nth? r.nodes u with
      | none => none
      | some nd =>
          match nd with
          | .op o _ _ =>
              let bypassRefs := liveCut ctx (r.neededByTail tail)
              let bypassTy : Boundary Ty := [r.refTypes bypassRefs]
              let bspec : BoxSpec S := ⟨.op o, bypassTy⟩
              let afterCtx := bypassRefs ++ r.nodeOutRefs u
              match tail with
              | [] =>
                  let exitRoute : WireRoute :=
                    ⟨.exit 0, r.outVals.map (indexOf afterCtx)⟩
                  some ([bspec], [[some exitRoute]])
              | uNext :: tailNext =>
                  match nth? r.nodes uNext with
                  | none => none
                  | some ndNext =>
                      match ndNext with
                      | .op _ vsNext _ =>
                          let nextBypassRefs := liveCut afterCtx (r.neededByTail tailNext)
                          let nextRoute : WireRoute :=
                            ⟨.box (idx + 1) 0 0, (nextBypassRefs ++ vsNext).map (indexOf afterCtx)⟩
                          match buildBoxes r (idx + 1) afterCtx (uNext :: tailNext) with
                          | some (restBoxes, restAfter) =>
                              some (bspec :: restBoxes, [some nextRoute] :: restAfter)
                          | none => none
                      | .select _ _ _ _ => none
                      | .gamma _ _ _ _ => none
                      | .theta _ _ _ => none
          | .select _ _ _ _ => none
          | .gamma _ _ _ _ => none
          | .theta _ _ _ => none

/-- Compile an op-only Layer 1 region `r` along schedule `sched` into a Layer 2
`Para_×(Int(Poly_★))` wiring diagram with minimal live-value bypasses. -/
def toWiring (r : Region S) (sched : List NodeId) : Option (WiringDiagram S) :=
  match r.outValTypes? with
  | none => none
  | some outTys =>
      let initCtx := (List.range r.inVals.length).map ValRef.arg
      match sched with
      | [] =>
          let exitRoute : WireRoute := ⟨.exit 0, r.outVals.map (indexOf initCtx)⟩
          some {
            outerIn  := [r.inVals]
            outerOut := [outTys]
            boxes    := []
            entry    := [some exitRoute]
            afterBox := []
          }
      | u₀ :: tail₀ =>
          match nth? r.nodes u₀ with
          | none => none
          | some nd₀ =>
              match nd₀ with
              | .op _ vs₀ _ =>
                  let firstBypassRefs := liveCut initCtx (r.neededByTail tail₀)
                  let entryRoute : WireRoute :=
                    ⟨.box 0 0 0, (firstBypassRefs ++ vs₀).map (indexOf initCtx)⟩
                  match buildBoxes r 0 initCtx (u₀ :: tail₀) with
                  | some (boxes, afterBox) =>
                      some {
                        outerIn  := [r.inVals]
                        outerOut := [outTys]
                        boxes    := boxes
                        entry    := [some entryRoute]
                        afterBox := afterBox
                      }
                  | none => none
              | .select _ _ _ _ => none
              | .gamma _ _ _ _ => none
              | .theta _ _ _ => none

/-! ### Soundness proofs (in `Prop`) -/

section Soundness

theorem indexOf?_of_mem {α : Type} [DecidableEq α] {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ i, indexOf? x xs = some i ∧ xs[i]? = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, by simp [indexOf?], rfl⟩
    · cases List.mem_cons.mp h with
      | inl heq => exact absurd heq hxy
      | inr htail =>
        rcases ih htail with ⟨j, hj, hget⟩
        refine ⟨j + 1, ?_, ?_⟩
        · simp [indexOf?, hxy, hj]
        · simpa using hget

theorem getElem?_indexOf {α : Type} [DecidableEq α] {x : α} {xs : List α} (h : x ∈ xs) :
    xs[indexOf xs x]? = some x := by
  rcases indexOf?_of_mem h with ⟨i, hi, hget⟩
  simp [indexOf, hi, hget]

theorem mapM_getElem? {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {i : Nat} {x : α} (hx : xs[i]? = some x) :
    ys[i]? = f x := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons a as ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp [hfa] at h
      cases hrest : as.mapM f with
      | none => simp [hrest] at h
      | some bs =>
        simp [hrest] at h
        subst h
        cases i with
        | zero =>
          simp at hx
          subst hx
          simpa using hfa.symm
        | succ k =>
          simpa using ih hrest (by simpa using hx)

theorem mapM_length {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp [pure] at h
    subst h
    rfl
  | cons a as ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp [hfa] at h
      cases hrest : as.mapM f with
      | none => simp [hrest] at h
      | some bs =>
        simp [hrest] at h
        subst h
        simp [ih hrest]

theorem mapM_append {α β : Type} {f : α → Option β} {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : xs₁.mapM f = some ys₁) (h₂ : xs₂.mapM f = some ys₂) :
    (xs₁ ++ xs₂).mapM f = some (ys₁ ++ ys₂) := by
  induction xs₁ generalizing ys₁ with
  | nil =>
    simp [pure] at h₁
    subst h₁
    simpa using h₂
  | cons a as ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h₁
    cases hfa : f a with
    | none => simp [hfa] at h₁
    | some b =>
      simp [hfa] at h₁
      cases hrest : as.mapM f with
      | none => simp [hrest] at h₁
      | some bs =>
        simp [hrest] at h₁
        subst h₁
        simp only [List.cons_append, List.mapM_cons, bind, Option.bind, hfa]
        rw [ih hrest]
        rfl

theorem mapM_some_of_forall {α β : Type} {f : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, (f x).isSome) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    have ha := h a (List.mem_cons_self ..)
    cases hfa : f a with
    | none => simp [hfa] at ha
    | some b =>
      rcases ih (fun x hx => h x (List.mem_cons_of_mem a hx)) with ⟨bs, hbs⟩
      exact ⟨b :: bs, by simp [hfa, hbs, pure]⟩

theorem mapM_mem_isSome {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) : (f x).isSome := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a as ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp [hfa] at h
      cases hrest : as.mapM f with
      | none => simp [hrest] at h
      | some bs =>
        cases List.mem_cons.mp hx with
        | inl heq => subst heq; simp [hfa]
        | inr htail => exact ih hrest htail

theorem pullPorts_indexOf {α β : Type} [DecidableEq α] {f : α → Option β}
    {ctx target : List α} {ctxVals targetVals : List β}
    (hctx : ctx.mapM f = some ctxVals)
    (htgt : target.mapM f = some targetVals)
    (hsub : ∀ x ∈ target, x ∈ ctx) :
    PolyMap.pullPorts (target.map (indexOf ctx)) ctxVals = some targetVals := by
  induction target generalizing targetVals with
  | nil =>
    simp [pure] at htgt
    subst htgt
    rfl
  | cons t ts ih =>
    simp only [List.mapM_cons, bind, Option.bind] at htgt
    cases hft : f t with
    | none => simp [hft] at htgt
    | some v =>
      simp [hft] at htgt
      cases hrest : ts.mapM f with
      | none => simp [hrest] at htgt
      | some vs =>
        simp [hrest] at htgt
        subst htgt
        have ht_in : t ∈ ctx := hsub t (List.mem_cons_self ..)
        have hget : ctxVals[indexOf ctx t]? = some v := by
          rw [mapM_getElem? hctx (getElem?_indexOf ht_in), hft]
        have hih := ih hrest (fun x hx => hsub x (List.mem_cons_of_mem t hx))
        simp only [PolyMap.pullPorts, List.map_cons, List.mapM_cons, bind, Option.bind,
          nth?_eq_getElem?, hget]
        simp only [PolyMap.pullPorts, nth?_eq_getElem?] at hih
        rw [hih]
        rfl

theorem splitAt_append {α : Type} (xs ys : List α) :
    WiringDiagram.splitAt xs.length (xs ++ ys) = (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [WiringDiagram.splitAt, ih]

theorem refTypes_length {r : Region S} {refs : List ValRef}
    (htyped : ∀ ref ∈ refs, (r.valRefType? ref).isSome) :
    (r.refTypes refs).length = refs.length := by
  induction refs with
  | nil => rfl
  | cons a as ih =>
    have ha := htyped a (List.mem_cons_self ..)
    have has : ∀ ref ∈ as, (r.valRefType? ref).isSome :=
      fun ref href => htyped ref (List.mem_cons_of_mem a href)
    cases hta : r.valRefType? a with
    | none => simp [hta] at ha
    | some ty =>
      simp only [refTypes, List.filterMap_cons, hta, List.length_cons]
      exact congrArg Nat.succ (ih has)

theorem nodup_getElem_ne {α : Type} {xs : List α} (h : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hlt : i < j) :
    xs[i] ≠ xs[j] := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons a as ih =>
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ k =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        intro heq
        exact h.1 (heq ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [List.getElem_cons_succ]
        exact ih h.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hlt)

theorem mapM_filter_some {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (p : α → Bool) (h : xs.mapM f = some ys) :
    ∃ zs, (xs.filter p).mapM f = some zs := by
  induction xs generalizing ys with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    simp only [List.mapM_cons, bind, Option.bind] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp [hfa] at h
      cases hrest : as.mapM f with
      | none => simp [hrest] at h
      | some bs =>
        rcases ih hrest with ⟨zs, hzs⟩
        by_cases hp : p a = true
        · refine ⟨b :: zs, ?_⟩
          simp [hp, hfa, hzs, pure]
        · refine ⟨zs, ?_⟩
          have hpf : p a = false := Bool.eq_false_iff.mpr hp
          simp [hpf, hzs]

theorem typedVals_length {Val : Ty → Type} {ts : List Ty} {vs : List (Tagged Val)}
    (h : TypedVals ts vs) : ts.length = vs.length := by
  induction ts generalizing vs with
  | nil =>
    cases vs with
    | nil => rfl
    | cons _ _ => cases h
  | cons t ts ih =>
    cases vs with
    | nil => cases h
    | cons v vs => simp [ih h.2]

theorem typedVals_getElem? {Val : Ty → Type} {ts : List Ty} {vs : List (Tagged Val)}
    (h : TypedVals ts vs) {i : Nat} {t : Ty} {v : Tagged Val}
    (ht : ts[i]? = some t) (hv : vs[i]? = some v) : v.1 = t := by
  induction ts generalizing vs i with
  | nil => simp at ht
  | cons a as ih =>
    cases vs with
    | nil => cases h
    | cons b bs =>
      cases i with
      | zero =>
        simp at ht hv
        subst ht; subst hv
        exact h.1
      | succ k =>
        exact ih h.2 (by simpa using ht) (by simpa using hv)

theorem mapM_valOf_range_arg {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Valuation sem r argVals s₀) (hlen : r.inVals.length = argVals.length) :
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
      rw [mapM_append (ih (Nat.le_of_succ_le hk)) hsingle]
      congr 1
      rw [List.take_succ_eq_append_getElem hk_lt]
  rw [hlen, aux argVals.length (Nat.le_refl _), List.take_length]

theorem mapM_valOf_nodeOutRefs {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Valuation sem r argVals s₀) {u : NodeId} {o : S.Op} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)} {vOutputs : List (Tagged Val)}
    (hnode : r.nodes[u]? = some (.op o vs es))
    (hlen : (S.outVals o).length = vOutputs.length)
    (hres : ∀ p, val.valOf (.res u p) = vOutputs[p]?) :
    (r.nodeOutRefs u).mapM val.valOf = some vOutputs := by
  unfold nodeOutRefs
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
      rw [mapM_append (ih (Nat.le_of_succ_le hk)) hsingle]
      congr 1
      rw [List.take_succ_eq_append_getElem hk_lt]
  rw [hlen, aux vOutputs.length (Nat.le_refl _), List.take_length]

/-- Every scheduled node's outputs in `val` have the exact length and types of `S.outVals o`. -/
theorem valuation_out_typed {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {r : Region S} (hwf : r.WellFormedOp)
    {argVals : List (Tagged Val)} {s₀ : State Part}
    (hargs : TypedVals r.inVals argVals)
    (val : Valuation sem r argVals s₀)
    {sched : List NodeId} (hsched : r.ValidSchedule sched) :
    ∀ (k : Nat) (u : NodeId), sched[k]? = some u →
      ∀ (o : S.Op) (vs : List ValRef) (es : List (Eff × EffRef Eff)),
        r.nodes[u]? = some (.op o vs es) →
        ∀ (vOut : List (Tagged Val)), (∀ p, val.valOf (.res u p) = vOut[p]?) →
          TypedVals (S.outVals o) vOut := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro u hu o vs es hnode vOut hvOut_eq
    rcases val.node_eq u o vs es hnode with ⟨vIn, fpIn, vOut', fpOut, hvIn, _, heval, hvOut', _⟩
    have hsame : vOut = vOut' := by
      apply List.ext_getElem?
      intro p
      rw [← hvOut_eq p, hvOut' p]
    subst hsame
    have hwf_u := hwf.node_wf u o vs es hnode
    have hmt := hwf_u.2.2.1
    have hvIn_typed : TypedVals (S.inVals o) vIn := by
      have hpair : ∀ (xs : List ValRef) (ts : List Ty) (ys : List (Tagged Val)),
          (∀ ref ∈ xs, match ref with
            | .arg _ => True
            | .res v _ => ∃ j, j < k ∧ sched[j]? = some v) →
          xs.mapM r.valRefType? = some ts →
          xs.mapM val.valOf = some ys →
          TypedVals ts ys := by
        intro xs
        induction xs with
        | nil =>
          intro ts ys _ hts hys
          simp [pure] at hts hys
          subst hts; subst hys; trivial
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
              simp [hts'] at hts
              subst hts
              cases hvx : val.valOf x with
              | none => simp [hvx] at hys
              | some vx =>
                simp [hvx] at hys
                cases hys' : xs.mapM val.valOf with
                | none => simp [hys'] at hys
                | some ys' =>
                  simp [hys'] at hys
                  subst hys
                  constructor
                  · have hdx := hdep x (List.mem_cons_self ..)
                    cases x with
                    | arg idx =>
                      simp [valRefType?] at htx
                      have hlt : idx < argVals.length := by
                        rw [← typedVals_length hargs]
                        exact (List.getElem?_eq_some_iff.mp htx).1
                      have haeq := val.arg_eq idx hlt
                      rw [hvx] at haeq
                      exact typedVals_getElem? hargs htx haeq.symm
                    | res v q =>
                      rcases hdx with ⟨j, hjlt, hj⟩
                      simp [valRefType?] at htx
                      cases hnv : r.nodes[v]? with
                      | none => simp [hnv] at htx
                      | some ndv =>
                        cases ndv with
                        | op ov vsv esv =>
                          simp [hnv] at htx
                          rcases val.node_eq v ov vsv esv hnv with
                            ⟨_, _, vOutv, _, _, _, _, hvOutv, _⟩
                          have htv := ih j hjlt v hj ov vsv esv hnv vOutv hvOutv
                          have hqv := hvOutv q
                          rw [hvx] at hqv
                          exact typedVals_getElem? htv htx hqv.symm
                        | select _ _ _ _ => rcases hwf.opOnly v _ hnv with ⟨_, _, _, hc⟩; cases hc
                        | gamma _ _ _ _ => simp [hnv] at htx
                        | theta _ _ _ => simp [hnv] at htx
                  · exact ihx ts' ys' (fun r' hr' => hdep r' (List.mem_cons_of_mem x hr')) hts' hys'
      apply hpair vs (S.inVals o) vIn _ hmt hvIn
      intro ref href
      cases ref with
      | arg _ => trivial
      | res v q =>
        have hv_dep : v ∈ (Node.op o vs es).deps := by
          simp only [Node.deps, Node.valInputs, List.mem_append, List.mem_filterMap]
          left
          exact ⟨.res v q, href, rfl⟩
        have href_t : (r.valRefType? (.res v q)).isSome := mapM_mem_isSome hmt href
        simp only [valRefType?, nth?_eq_getElem?] at href_t
        have hv_in : v < r.nodes.length := by
          cases hnv : r.nodes[v]? with
          | none => simp [hnv] at href_t
          | some _ => exact (List.getElem?_eq_some_iff.mp hnv).1
        have hv_mem : v ∈ sched := (hsched.mem_iff v).mpr hv_in
        rcases List.getElem_of_mem hv_mem with ⟨j, hjlt, hj⟩
        have hj_opt : sched[j]? = some v := by rw [List.getElem?_eq_getElem hjlt, hj]
        exact ⟨j, hsched.respects_deps k j u v (.op o vs es) hu hj_opt hnode hv_dep, hj_opt⟩
    exact hlaw.out_typed o vIn fpIn vOut fpOut hvIn_typed heval

/-! ### Effect Frontier Invariant (linear effect chains across arbitrary schedules) -/

/-- `ref` is produced inside `done` (either region entry or after a node in `done`). -/
def ProducedIn (r : Region S) (done : List NodeId) (e : Eff) : EffRef Eff → Prop
  | .entry e' => e' = e ∧ e ∈ r.inEffs
  | .after v e' => e' = e ∧ v ∈ done ∧ ∃ o vs es, r.nodes[v]? = some (.op o vs es) ∧ e ∈ S.effects o

/-- `ref` has been consumed by some node already executed in `done`. -/
def ConsumedIn (r : Region S) (done : List NodeId) (e : Eff) (ref : EffRef Eff) : Prop :=
  ∃ w ∈ done, ∃ o vs es, r.nodes[w]? = some (.op o vs es) ∧ (e, ref) ∈ es

/-- An effect reference `ref` is on the active frontier after executing `done` iff it was
produced in `done` and not yet consumed in `done`. -/
def TokenFrontier (r : Region S) (done : List NodeId) (e : Eff) (ref : EffRef Eff) : Prop :=
  ProducedIn r done e ref ∧ ¬ ConsumedIn r done e ref

/-- Complete effect-frontier invariant after executing `done`:
1. Every entry token `e ∈ r.inEffs` has a **unique** active frontier reference `cur e h`, and
   `val.effOf e (cur e h) = some (s e)`.
2. Every token `e ∉ r.inEffs` has never been produced in `done`, and `s e = s₀ e`. -/
structure FrontierState {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Valuation sem r argVals s₀) (done : List NodeId) (s : State Part) : Prop where
  active : ∀ e, e ∈ r.inEffs →
    ∃ ref₀, TokenFrontier r done e ref₀ ∧
      (∀ ref, TokenFrontier r done e ref → ref = ref₀) ∧
      val.effOf e ref₀ = some (s e)
  outside_unproduced : ∀ e, e ∉ r.inEffs → ∀ ref, ¬ ProducedIn r done e ref
  outside_frame : ∀ e, e ∉ r.inEffs → s e = s₀ e

theorem FrontierState.val_of_frontier {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {r : Region S} {argVals : List (Tagged Val)} {s₀ s : State Part}
    {val : Valuation sem r argVals s₀} {done : List NodeId}
    (hf : FrontierState val done s) {e : Eff} {ref : EffRef Eff}
    (htf : TokenFrontier r done e ref) :
    e ∈ r.inEffs ∧ val.effOf e ref = some (s e) := by
  have he : e ∈ r.inEffs := by
    by_cases h : e ∈ r.inEffs
    · exact h
    · exact absurd htf.1 (hf.outside_unproduced e h ref)
  rcases hf.active e he with ⟨ref₀, _, huniq, hval⟩
  rw [huniq ref htf]
  exact ⟨he, hval⟩

theorem frontierState_nil {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {r : Region S} {argVals : List (Tagged Val)} {s₀ : State Part}
    (val : Valuation sem r argVals s₀) :
    FrontierState val [] s₀ where
  active e he := by
    refine ⟨.entry e, ⟨⟨rfl, he⟩, ?_⟩, ?_, val.entry_eq e he⟩
    · intro ⟨w, hw, _⟩; cases hw
    · intro ref ⟨hprod, _⟩
      cases ref with
      | entry e' => rcases hprod with ⟨rfl, _⟩; rfl
      | after v e' => rcases hprod with ⟨_, hv, _⟩; cases hv
  outside_unproduced e hnotin ref hprod := by
    cases ref with
    | entry e' => rcases hprod with ⟨rfl, he⟩; exact hnotin he
    | after v e' => rcases hprod with ⟨_, hv, _⟩; cases hv
  outside_frame _ _ := rfl

theorem mapM_eff_eq_readFootprint {Part : Eff → Type} [DecidableEq Eff]
    {effOf : (e : Eff) → EffRef Eff → Option (Part e)}
    {es : List (Eff × EffRef Eff)} {s : State Part}
    (hmatch : ∀ p ∈ es, effOf p.1 p.2 = some (s p.1)) :
    es.mapM (fun p => (effOf p.1 p.2).map fun v => (⟨p.1, v⟩ : (e : Eff) × Part e)) =
      some (readFootprint s (es.map Prod.fst)) := by
  induction es with
  | nil => rfl
  | cons p ps ih =>
    have hp := hmatch p (List.mem_cons_self ..)
    have hps := ih (fun q hq => hmatch q (List.mem_cons_of_mem p hq))
    simp only [List.mapM_cons, bind, Option.bind, hp, Option.map_some, List.map_cons,
      readFootprint]
    rw [hps]
    rfl

/-- Stepping one ready node `u` executes identically in global state and preserves `FrontierState`. -/
theorem frontierState_step {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {r : Region S} (hwf : r.WellFormedOp)
    {argVals : List (Tagged Val)} {s₀ s : State Part}
    (val : Valuation sem r argVals s₀)
    {done : List NodeId} {u : NodeId} {o : S.Op} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)}
    (hf : FrontierState val done s)
    (hu_fresh : u ∉ done)
    (hnode : r.nodes[u]? = some (.op o vs es))
    (hdeps : ∀ v ∈ (Node.op o vs es).deps, v ∈ done)
    (hno_consumer_done : ∀ w ∈ done, ∀ (ow : S.Op) (vsw : List ValRef)
      (esw : List (Eff × EffRef Eff)), r.nodes[w]? = some (.op ow vsw esw) →
      ∀ e, (e, EffRef.after u e) ∉ esw) :
    ∃ vIn vOut fpOut,
      vs.mapM val.valOf = some vIn ∧
      sem.stepGlobal o vIn s = some (vOut, applyFootprint s fpOut) ∧
      (∀ p, val.valOf (.res u p) = vOut[p]?) ∧
      FrontierState val (u :: done) (applyFootprint s fpOut) := by
  have hwf_u := hwf.node_wf u o vs es hnode
  rcases hwf_u with ⟨_, hes_keys, _, hes_prod⟩
  rcases val.node_eq u o vs es hnode with ⟨vIn, fpIn, vOut, fpOut, hvIn, hfpIn, heval, hvOut, hfpOut_val⟩
  -- Every (e, ref) ∈ es lies on TokenFrontier r done e ref
  have hes_frontier : ∀ p ∈ es, TokenFrontier r done p.1 p.2 := by
    intro ⟨e, ref⟩ hmem
    have hprod_r := hes_prod (e, ref) hmem
    constructor
    · cases ref with
      | entry e' => exact hprod_r
      | after v e' =>
        dsimp only [EffProduced] at hprod_r
        rcases hprod_r with ⟨heq_e, ov, vsv, esv, hnv, hev⟩
        subst e'
        have hv_dep : v ∈ (Node.op o vs es).deps := by
          simp only [Node.deps, Node.effInputs, List.mem_append, List.mem_filterMap]
          right
          exact ⟨(e, .after v e), hmem, rfl⟩
        exact ⟨rfl, hdeps v hv_dep, ov, vsv, esv, hnv, hev⟩
    · intro ⟨w, hw, ow, vsw, esw, hnw, hmemw⟩
      have heq := hwf.eff_linear_nodes u w o ow vs vsw es esw e ref hnode hnw hmem hmemw
      exact hu_fresh (heq ▸ hw)
  -- Therefore val.effOf agrees with s on every p ∈ es
  have hes_val : ∀ p ∈ es, val.effOf p.1 p.2 = some (s p.1) := fun p hp =>
    (hf.val_of_frontier (hes_frontier p hp)).2
  -- So fpIn = readFootprint s (S.effects o)
  have hfpIn_eq : fpIn = readFootprint s (S.effects o) := by
    have h1 := mapM_eff_eq_readFootprint (effOf := val.effOf) hes_val
    rw [hes_keys] at h1
    rw [h1] at hfpIn
    injection hfpIn with heq
    exact heq.symm
  have hstep : sem.stepGlobal o vIn s = some (vOut, applyFootprint s fpOut) := by
    unfold OpSem.stepGlobal
    rw [← hfpIn_eq, heval]
  -- Every e ∈ S.effects o is in r.inEffs (since (e, ref) ∈ es is on the frontier)
  have heff_in_region : ∀ e ∈ S.effects o, e ∈ r.inEffs := by
    intro e he
    rw [← hes_keys] at he
    rcases List.mem_map.mp he with ⟨⟨e', ref⟩, hmem, heq⟩
    simp at heq
    subst heq
    exact (hf.val_of_frontier (hes_frontier (e', ref) hmem)).1
  have hnodup_fp : (fpOut.map Sigma.fst).Nodup := hlaw.footprint_nodup o vIn fpIn vOut fpOut heval
  have hsub_fp : ∀ p ∈ fpOut, p.1 ∈ S.effects o := hlaw.footprint_sub o vIn fpIn vOut fpOut heval
  have hcomp_fp : ∀ e ∈ S.effects o, ∃ v, ⟨e, v⟩ ∈ fpOut :=
    hlaw.footprint_complete o vIn fpIn vOut fpOut heval
  refine ⟨vIn, vOut, fpOut, hvIn, hstep, hvOut, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he_in
    by_cases he_op : e ∈ S.effects o
    · -- Token `e` is updated by `u`: new unique frontier is `.after u e`
      have htf_new : TokenFrontier r (u :: done) e (.after u e) := by
        refine ⟨⟨rfl, List.mem_cons_self .., o, vs, es, hnode, he_op⟩, ?_⟩
        intro ⟨w, hw, ow, vsw, esw, hnw, hmemw⟩
        cases List.mem_cons.mp hw with
        | inl hwu =>
          subst w
          rw [hnode] at hnw
          injection hnw with heq
          injection heq with ho hvs hes
          subst ho; subst hvs; subst hes
          have hu_dep : u ∈ (Node.op o vs es).deps := by
            simp only [Node.deps, Node.effInputs, List.mem_append, List.mem_filterMap]
            right
            exact ⟨(e, .after u e), hmemw, rfl⟩
          exact hu_fresh (hdeps u hu_dep)
        | inr hwdone => exact hno_consumer_done w hwdone ow vsw esw hnw e hmemw
      -- Grab the ref_u consumed by u for token e
      have hhas_ref : ∃ ref_u, (e, ref_u) ∈ es := by
        have he' : e ∈ es.map Prod.fst := hes_keys ▸ he_op
        rcases List.mem_map.mp he' with ⟨⟨e', ref_u⟩, hmem, heq⟩
        simp at heq
        subst heq
        exact ⟨ref_u, hmem⟩
      rcases hhas_ref with ⟨ref_u, href_u_mem⟩
      rcases hf.active e he_in with ⟨ref₀, _, huniq₀, _⟩
      have href_u_eq : ref_u = ref₀ := huniq₀ ref_u (hes_frontier (e, ref_u) href_u_mem)
      rcases hcomp_fp e he_op with ⟨v₀, hv₀⟩
      refine ⟨.after u e, htf_new, ?_, ?_⟩
      · intro ref ⟨hprod, hnotcons⟩
        cases ref with
        | after v e' =>
          by_cases hvu : v = u
          · subst hvu
            rcases hprod with ⟨rfl, _, _⟩
            rfl
          · exfalso
            have hprod_done : ProducedIn r done e (.after v e') := by
              rcases hprod with ⟨rfl, hv, ov, vsv, esv, hnv, hev⟩
              cases List.mem_cons.mp hv with
              | inl heq => exact absurd heq hvu
              | inr hvdone => exact ⟨rfl, hvdone, ov, vsv, esv, hnv, hev⟩
            have hnotcons_done : ¬ ConsumedIn r done e (.after v e') := by
              intro ⟨w, hw, ow, vsw, esw, hnw, hmemw⟩
              exact hnotcons ⟨w, List.mem_cons_of_mem u hw, ow, vsw, esw, hnw, hmemw⟩
            have heq0 : EffRef.after v e' = ref₀ := huniq₀ (.after v e') ⟨hprod_done, hnotcons_done⟩
            rw [← href_u_eq] at heq0
            exact hnotcons ⟨u, List.mem_cons_self .., o, vs, es, hnode, heq0 ▸ href_u_mem⟩
        | entry e' =>
          exfalso
          have hnotcons_done : ¬ ConsumedIn r done e (.entry e') := by
            intro ⟨w, hw, ow, vsw, esw, hnw, hmemw⟩
            exact hnotcons ⟨w, List.mem_cons_of_mem u hw, ow, vsw, esw, hnw, hmemw⟩
          have heq0 : EffRef.entry e' = ref₀ := huniq₀ (.entry e') ⟨hprod, hnotcons_done⟩
          rw [← href_u_eq] at heq0
          exact hnotcons ⟨u, List.mem_cons_self .., o, vs, es, hnode, heq0 ▸ href_u_mem⟩
      · rw [applyFootprint_mem s fpOut hnodup_fp hv₀]
        exact hfpOut_val e v₀ hv₀
    · -- Token `e` is NOT in `S.effects o`: frontier and state are framed unchanged!
      have hnot_fp : ∀ p ∈ fpOut, p.1 ≠ e := fun p hp hpe => he_op (hpe ▸ hsub_fp p hp)
      have hnot_es : ∀ ref, (e, ref) ∉ es := by
        intro ref hmem
        have : e ∈ es.map Prod.fst := List.mem_map_of_mem (f := Prod.fst) hmem
        rw [hes_keys] at this
        exact he_op this
      rcases hf.active e he_in with ⟨ref₀, htf₀, huniq₀, hval₀⟩
      have hiff : ∀ ref, TokenFrontier r (u :: done) e ref ↔ TokenFrontier r done e ref := by
        intro ref
        constructor
        · intro ⟨hprod, hnotcons⟩
          refine ⟨?_, fun ⟨w, hw, rest⟩ => hnotcons ⟨w, List.mem_cons_of_mem u hw, rest⟩⟩
          cases ref with
          | entry _ => exact hprod
          | after v e' =>
            rcases hprod with ⟨rfl, hv, ov, vsv, esv, hnv, hev⟩
            cases List.mem_cons.mp hv with
            | inl hvu =>
              subst hvu
              rw [hnode] at hnv
              injection hnv with heq
              injection heq with ho _ _
              subst ho
              exact absurd hev he_op
            | inr hvdone => exact ⟨rfl, hvdone, ov, vsv, esv, hnv, hev⟩
        · intro ⟨hprod, hnotcons⟩
          refine ⟨?_, ?_⟩
          · cases ref with
            | entry _ => exact hprod
            | after v e' =>
              rcases hprod with ⟨rfl, hv, rest⟩
              exact ⟨rfl, List.mem_cons_of_mem u hv, rest⟩
          · intro ⟨w, hw, ow, vsw, esw, hnw, hmemw⟩
            cases List.mem_cons.mp hw with
            | inl hwu =>
              subst hwu
              rw [hnode] at hnw
              injection hnw with heq
              injection heq with ho hvs hes
              subst ho; subst hvs; subst hes
              exact hnot_es ref hmemw
            | inr hwdone => exact hnotcons ⟨w, hwdone, ow, vsw, esw, hnw, hmemw⟩
      refine ⟨ref₀, (hiff ref₀).mpr htf₀, fun ref htf => huniq₀ ref ((hiff ref).mp htf), ?_⟩
      rw [applyFootprint_other s fpOut hnot_fp]
      exact hval₀
  · intro e hnotin ref hprod
    cases ref with
    | entry e' => exact hf.outside_unproduced e hnotin (.entry e') hprod
    | after v e' =>
      rcases hprod with ⟨heq_e, hv, ov, vsv, esv, hnv, hev⟩
      cases heq_e
      cases List.mem_cons.mp hv with
      | inl hvu =>
        subst v
        rw [hnode] at hnv
        injection hnv with heq
        injection heq with ho _ _
        subst ho
        exact hnotin (heff_in_region e hev)
      | inr hvdone =>
        exact hf.outside_unproduced e hnotin (.after v e) ⟨rfl, hvdone, ov, vsv, esv, hnv, hev⟩
  · intro e hnotin
    have he_notop : e ∉ S.effects o := fun he => hnotin (heff_in_region e he)
    have hnot_fp : ∀ p ∈ fpOut, p.1 ≠ e := fun p hp hpe => he_notop (hpe ▸ hsub_fp p hp)
    rw [applyFootprint_other s fpOut hnot_fp]
    exact hf.outside_frame e hnotin

/-! ### Helper lemmas connecting `buildBoxes` to `WiringDiagram.runFromDest` -/

theorem buildBoxes_some {r : Region S} (hwf : r.WellFormedOp) :
    ∀ (idx : Nat) (ctx : List ValRef) (rem : List NodeId),
      (∀ u ∈ rem, u < r.nodes.length) →
      ∃ bs aft, buildBoxes r idx ctx rem = some (bs, aft) ∧
        bs.length = rem.length ∧ aft.length = rem.length := by
  intro idx ctx rem
  induction rem generalizing idx ctx with
  | nil => intro _; exact ⟨[], [], rfl, rfl, rfl⟩
  | cons u tail ih =>
    intro hmem
    have hu_lt : u < r.nodes.length := hmem u (List.mem_cons_self ..)
    have hget : ∃ nd, r.nodes[u]? = some nd :=
      ⟨r.nodes[u]'hu_lt, List.getElem?_eq_getElem hu_lt⟩
    rcases hget with ⟨nd, hnd⟩
    rcases hwf.opOnly u nd hnd with ⟨o, vs, es, rfl⟩
    cases tail with
    | nil =>
      refine ⟨[⟨.op o, [r.refTypes (liveCut ctx (r.neededByTail []))]⟩],
              [[some ⟨.exit 0, r.outVals.map (indexOf (liveCut ctx (r.neededByTail []) ++ r.nodeOutRefs u))⟩]],
              ?_, rfl, rfl⟩
      simp [buildBoxes, hnd]
    | cons uNext tailNext =>
      have huNext_lt : uNext < r.nodes.length :=
        hmem uNext (List.mem_cons_of_mem u (List.mem_cons_self ..))
      have hgetNext : ∃ nd', r.nodes[uNext]? = some nd' :=
        ⟨r.nodes[uNext]'huNext_lt, List.getElem?_eq_getElem huNext_lt⟩
      rcases hgetNext with ⟨nd', hnd'⟩
      rcases hwf.opOnly uNext nd' hnd' with ⟨o', vs', es', rfl⟩
      let afterCtx := liveCut ctx (r.neededByTail (uNext :: tailNext)) ++ r.nodeOutRefs u
      rcases ih (idx + 1) afterCtx (fun v hv => hmem v (List.mem_cons_of_mem u hv)) with
        ⟨restBs, restAft, hrec, hlen1, hlen2⟩
      refine ⟨⟨.op o, [r.refTypes (liveCut ctx (r.neededByTail (uNext :: tailNext)))]⟩ :: restBs,
              [some ⟨.box (idx + 1) 0 0,
                (liveCut afterCtx (r.neededByTail tailNext) ++ vs').map (indexOf afterCtx)⟩] :: restAft,
              ?_, by simp [hlen1], by simp [hlen2]⟩
      simp [buildBoxes, hnd, hnd', afterCtx, hrec]

theorem neededByTail_subset_cons {r : Region S} (u : NodeId) (tail : List NodeId)
    {ref : ValRef} (h : ref ∈ r.neededByTail tail) :
    ref ∈ r.neededByTail (u :: tail) := by
  simp only [neededByTail, List.flatMap_cons, List.mem_append] at h ⊢
  cases h with
  | inl h1 => left; right; exact h1
  | inr h2 => right; exact h2

theorem neededByTail_head {r : Region S} {u : NodeId} {nd : Node S} {tail : List NodeId}
    (hnd : r.nodes[u]? = some nd) {ref : ValRef} (h : ref ∈ nd.valInputs) :
    ref ∈ r.neededByTail (u :: tail) := by
  simp only [neededByTail, List.flatMap_cons, nth?_eq_getElem?, hnd, List.mem_append]
  left; left; exact h

theorem neededByTail_out {r : Region S} (tail : List NodeId) {ref : ValRef} (h : ref ∈ r.outVals) :
    ref ∈ r.neededByTail tail := by
  simp only [neededByTail, List.mem_append]
  right; exact h

theorem mem_liveCut {ctx needed : List ValRef} {ref : ValRef}
    (hctx : ref ∈ ctx) (hneed : ref ∈ needed) :
    ref ∈ liveCut ctx needed := by
  simp [liveCut, List.mem_filter, hctx, hneed]

/-- Main soundness theorem (M1): for ANY well-formed op-only Layer 1 region `r`, ANY lawful
small-footprint operation semantics `sem`, ANY declarative evaluation `r.Eval sem argVals s₀
resVals sOut`, and ANY valid topological schedule `sched`, compiling `r` along `sched` produces
a Layer 2 `Para_×(Int(Poly_★))` wiring diagram whose operational trajectory execution returns the
exact same `(resVals, sOut)` after visiting boxes `0 .. sched.length - 1`. -/
theorem toWiring_sound {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (hlaw : sem.Lawful) (asBool : Tagged Val → Option Bool)
    {r : Region S} (hwf : r.WellFormedOp)
    {argVals resVals : List (Tagged Val)} {s₀ sOut : State Part}
    (hargs : TypedVals r.inVals argVals)
    (heval : r.Eval sem argVals s₀ resVals sOut)
    {sched : List NodeId} (hsched : r.ValidSchedule sched) :
    ∃ w, r.toWiring sched = some w ∧
      w.exec sem asBool (sched.length + 1) 0 argVals s₀ =
        some (0, resVals, sOut, List.range sched.length) := by
  rcases heval with ⟨val, houtVals, houtEffs, houtFrame⟩
  rcases mapM_some_of_forall hwf.outVals_typed with ⟨outTys, houtTys⟩
  have hmem_sched : ∀ u ∈ sched, u < r.nodes.length := fun u hu => (hsched.mem_iff u).mp hu
  let initCtx := (List.range r.inVals.length).map ValRef.arg
  have hinitVals : initCtx.mapM val.valOf = some argVals :=
    mapM_valOf_range_arg val (typedVals_length hargs)
  have hinitTyped : ∀ ref ∈ initCtx, (r.valRefType? ref).isSome := by
    intro ref href
    rcases List.mem_map.mp href with ⟨i, hi, rfl⟩
    have hilt : i < r.inVals.length := List.mem_range.mp hi
    simp [valRefType?, List.getElem?_eq_getElem hilt]
  -- Empty schedule vs non-empty schedule
  cases hsched_eq : sched with
  | nil =>
    have hno_nodes : r.nodes.length = 0 := by
      cases hn : r.nodes.length with
      | zero => rfl
      | succ m =>
        have h0 : 0 ∈ sched := (hsched.mem_iff 0).mpr (by rw [hn]; exact Nat.zero_lt_succ m)
        rw [hsched_eq] at h0
        cases h0
    have hout_sub : ∀ ref ∈ r.outVals, ref ∈ initCtx := by
      intro ref href
      have ht := hwf.outVals_typed ref href
      cases ref with
      | arg i =>
        simp [valRefType?] at ht
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr ht, rfl⟩
      | res u p =>
        simp [valRefType?] at ht
        cases hnu : r.nodes[u]? with
        | none => simp [hnu] at ht
        | some _ =>
          have hlt := (List.getElem?_eq_some_iff.mp hnu).1
          omega
    have hsOut_eq : s₀ = sOut := by
      funext e
      by_cases he : e ∈ r.inEffs
      · have he_out : e ∈ r.outEffs.map Prod.fst := hwf.outEffs_keys ▸ he
        rcases List.mem_map.mp he_out with ⟨⟨e', ref⟩, hmem, heq⟩
        simp at heq
        subst heq
        have hprod := hwf.outEffs_produced (e', ref) hmem
        cases ref with
        | entry e'' =>
          dsimp only [EffProduced] at hprod
          rcases hprod with ⟨heq_e, _⟩
          subst e''
          have h1 := val.entry_eq e' he
          have h2 := houtEffs e' (.entry e') hmem
          rw [h1] at h2
          injection h2
        | after u e'' =>
          rcases hprod with ⟨_, _, _, _, hnu, _⟩
          have hlt := (List.getElem?_eq_some_iff.mp hnu).1
          omega
      · exact (houtFrame e he).symm
    refine ⟨{
      outerIn := [r.inVals]
      outerOut := [outTys]
      boxes := []
      entry := [some ⟨.exit 0, r.outVals.map (indexOf initCtx)⟩]
      afterBox := []
    }, ?_, ?_⟩
    · simp [toWiring, Region.outValTypes?, houtTys, initCtx]
    · subst hsOut_eq
      simp only [WiringDiagram.exec, nth?_eq_getElem?, List.getElem?_cons_zero,
        WiringDiagram.routeVals]
      rw [pullPorts_indexOf hinitVals houtVals hout_sub]
      rfl
  | cons u₀ tail₀ =>
    have hu₀_lt : u₀ < r.nodes.length := hmem_sched u₀ (hsched_eq ▸ List.mem_cons_self ..)
    rcases (⟨r.nodes[u₀]'hu₀_lt, List.getElem?_eq_getElem hu₀_lt⟩ : ∃ nd, r.nodes[u₀]? = some nd) with
      ⟨nd₀, hnd₀⟩
    rcases hwf.opOnly u₀ nd₀ hnd₀ with ⟨o₀, vs₀, es₀, rfl⟩
    rcases buildBoxes_some hwf 0 initCtx (u₀ :: tail₀) (by rw [← hsched_eq]; exact hmem_sched) with
      ⟨boxes, afterBox, hbuild, hlenB, hlenA⟩
    let firstBypassRefs := liveCut initCtx (r.neededByTail tail₀)
    let w : WiringDiagram S := {
      outerIn  := [r.inVals]
      outerOut := [outTys]
      boxes    := boxes
      entry    := [some ⟨.box 0 0 0, (firstBypassRefs ++ vs₀).map (indexOf initCtx)⟩]
      afterBox := afterBox
    }
    refine ⟨w, ?_, ?_⟩
    · simp [toWiring, Region.outValTypes?, houtTys, hnd₀, initCtx, firstBypassRefs, hbuild, w]
    · -- General suffix invariant for `runFromDest` along `rem = sched.drop idx`
      have hrun_suffix :
          ∀ (rem : List NodeId) (idx : Nat) (ctx : List ValRef)
            (curVals : List (Tagged Val)) (s : State Part) (logRev : List Nat)
            (subBoxes : List (BoxSpec S)) (subAfter : List (List (Option WireRoute)))
            (u : NodeId) (tail : List NodeId) (o : S.Op) (vs : List ValRef)
            (es : List (Eff × EffRef Eff)),
          rem = u :: tail →
          idx + rem.length = sched.length →
          sched.drop idx = rem →
          buildBoxes r idx ctx rem = some (subBoxes, subAfter) →
          (∀ j, j < subBoxes.length → w.boxes[idx + j]? = subBoxes[j]?) →
          (∀ j, j < subAfter.length → w.afterBox[idx + j]? = subAfter[j]?) →
          r.nodes[u]? = some (.op o vs es) →
          (∀ ref ∈ ctx, (r.valRefType? ref).isSome) →
          (∀ ref ∈ r.neededByTail rem,
            (match ref with
             | .arg _ => True
             | .res v _ => v ∈ sched.take idx) → ref ∈ ctx) →
          ctx.mapM val.valOf = some curVals →
          FrontierState val (sched.take idx) s →
          ∀ (bypassRefs : List ValRef) (bypassVals argVs : List (Tagged Val)),
            bypassRefs = liveCut ctx (r.neededByTail tail) →
            bypassRefs.mapM val.valOf = some bypassVals →
            vs.mapM val.valOf = some argVs →
            logRev.reverse = List.range idx →
            w.runFromDest sem asBool (rem.length + 1) (.box idx 0 0)
              (bypassVals ++ argVs) s logRev =
              some (0, resVals, sOut, List.range sched.length) := by
        intro rem
        induction rem with
        | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
        | cons u' tail' ih =>
          intro idx ctx curVals s logRev subBoxes subAfter u tail o vs es
            hrem hidxLen hdrop hbb hwb hwa hnode hctxTyped hctxCover hctxVals hfront
            bypassRefs bypassVals argVs hbpRef hbpVals hargVs hlogRev
          injection hrem with hu_eq htail_eq
          subst u'; subst tail'
          -- Position `idx` in `sched` is `u`
          have hidx_lt : idx < sched.length := by simp at hidxLen; omega
          have hsched_idx : sched[idx]? = some u := by
            have := congrArg List.head? hdrop
            simp [List.getElem?_eq_getElem hidx_lt] at this
            simpa [List.getElem?_eq_getElem hidx_lt] using this
          -- `u` is fresh wrt `sched.take idx`
          have hu_fresh : u ∉ sched.take idx := by
            intro hmem
            rcases List.getElem_of_mem hmem with ⟨j, hjlt, hj⟩
            have hj_lt_idx : j < idx := by
              rw [List.length_take] at hjlt
              exact Nat.lt_of_lt_of_le hjlt (Nat.min_le_left _ _)
            have hj_lt_sched : j < sched.length := Nat.lt_trans hj_lt_idx hidx_lt
            have hget_j : sched[j]'hj_lt_sched = u := by
              simpa [List.getElem_take] using hj
            have hget_idx : sched[idx]'hidx_lt = u := by
              have h1 := hsched_idx
              rw [List.getElem?_eq_getElem hidx_lt] at h1
              injection h1
            exact nodup_getElem_ne hsched.nodup hj_lt_sched hidx_lt hj_lt_idx
              (hget_j.trans hget_idx.symm)
          -- Every dep `v` of `u` is in `sched.take idx`
          have hdeps_done : ∀ v ∈ (Node.op o vs es).deps, v ∈ sched.take idx := by
            intro v hv_dep
            have hv_lt : v < r.nodes.length := by
              simp only [Node.deps, Node.valInputs, Node.effInputs, List.mem_append, List.mem_filterMap] at hv_dep
              cases hv_dep with
              | inl h =>
                rcases h with ⟨ref, href, hprod⟩
                cases ref with
                | arg _ => simp [ValRef.producer?] at hprod
                | res w q =>
                  simp [ValRef.producer?] at hprod
                  subst hprod
                  have ht := mapM_mem_isSome (hwf.node_wf u o vs es hnode).2.2.1 href
                  simp only [valRefType?, nth?_eq_getElem?] at ht
                  cases hnw : r.nodes[w]? with
                  | none => simp [hnw] at ht
                  | some _ => exact (List.getElem?_eq_some_iff.mp hnw).1
              | inr h =>
                rcases h with ⟨⟨e, ref⟩, href, hprod⟩
                cases ref with
                | entry _ => simp [EffRef.producer?] at hprod
                | after w e' =>
                  simp [EffRef.producer?] at hprod
                  subst hprod
                  have hp := (hwf.node_wf u o vs es hnode).2.2.2 (e, .after w e') href
                  rcases hp with ⟨_, _, _, _, hnw, _⟩
                  exact (List.getElem?_eq_some_iff.mp hnw).1
            have hv_mem : v ∈ sched := (hsched.mem_iff v).mpr hv_lt
            rcases List.getElem_of_mem hv_mem with ⟨j, hjlt, hj⟩
            have hj_opt : sched[j]? = some v := by rw [List.getElem?_eq_getElem hjlt, hj]
            have hj_lt_idx : j < idx :=
              hsched.respects_deps idx j u v (.op o vs es) hsched_idx hj_opt hnode hv_dep
            have hj_lt_take : j < (sched.take idx).length := by
              rw [List.length_take]
              exact Nat.lt_min.mpr ⟨hj_lt_idx, hjlt⟩
            have : (sched.take idx)[j]'hj_lt_take = v := by simpa [List.getElem_take] using hj
            exact this ▸ List.getElem_mem hj_lt_take
          -- No node in `sched.take idx` consumes `.after u e`
          have hno_cons : ∀ w ∈ sched.take idx, ∀ (ow : S.Op) (vsw : List ValRef)
              (esw : List (Eff × EffRef Eff)), r.nodes[w]? = some (.op ow vsw esw) →
              ∀ e, (e, EffRef.after u e) ∉ esw := by
            intro w hw ow vsw esw hnw e hmemw
            rcases List.getElem_of_mem hw with ⟨j, hjlt, hj⟩
            have hj_lt_idx : j < idx := by
              rw [List.length_take] at hjlt
              exact Nat.lt_of_lt_of_le hjlt (Nat.min_le_left _ _)
            have hj_lt_sched : j < sched.length := Nat.lt_trans hj_lt_idx hidx_lt
            have hj_opt : sched[j]? = some w := by
              rw [List.getElem?_eq_getElem hj_lt_sched]
              simpa [List.getElem_take] using congrArg some hj
            have hu_dep_w : u ∈ (Node.op ow vsw esw).deps := by
              simp only [Node.deps, Node.effInputs, List.mem_append, List.mem_filterMap]
              right
              exact ⟨(e, .after u e), hmemw, rfl⟩
            have hidx_lt_j := hsched.respects_deps j idx w u (.op ow vsw esw) hj_opt hsched_idx hnw hu_dep_w
            omega
          -- Step the frontier!
          rcases frontierState_step hlaw hwf val hfront hu_fresh hnode hdeps_done hno_cons with
            ⟨vIn', vOut, fpOut, hvIn', hstepGlobal, hvOut, hfront'⟩
          rw [hargVs] at hvIn'
          injection hvIn' with hvIn_eq
          subst hvIn_eq
          -- Length of bypassVals equals portCount of bypassTy at case 0
          have hbpTyped : ∀ ref ∈ bypassRefs, (r.valRefType? ref).isSome := by
            intro ref href
            rw [hbpRef] at href
            exact hctxTyped ref (List.mem_filter.mp href).1
          have hbpLen : Boundary.portCount [r.refTypes bypassRefs] 0 = bypassVals.length := by
            simp [Boundary.portCount, refTypes_length hbpTyped, mapM_length hbpVals]
          -- Output vals typed -> length of S.outVals o = vOut.length
          have hvOut_typed : TypedVals (S.outVals o) vOut :=
            valuation_out_typed hlaw hwf hargs val hsched idx u hsched_idx o vs es hnode vOut hvOut
          have houtRefs_mapM : (r.nodeOutRefs u).mapM val.valOf = some vOut :=
            mapM_valOf_nodeOutRefs val hnode (typedVals_length hvOut_typed) hvOut
          let afterCtx := bypassRefs ++ r.nodeOutRefs u
          have hafterVals : afterCtx.mapM val.valOf = some (bypassVals ++ vOut) :=
            mapM_append hbpVals houtRefs_mapM
          have hafterTyped : ∀ ref ∈ afterCtx, (r.valRefType? ref).isSome := by
            intro ref href
            cases List.mem_append.mp href with
            | inl h1 => exact hbpTyped ref h1
            | inr h2 =>
              unfold nodeOutRefs at h2
              rw [nth?_eq_getElem?, hnode] at h2
              rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
              have hplt : p < (S.outVals o).length := List.mem_range.mp hp
              simp [valRefType?, hnode, List.getElem?_eq_getElem hplt]
          have htake_succ : sched.take (idx + 1) = sched.take idx ++ [u] := by
            rw [List.take_succ_eq_append_getElem hidx_lt]
            have h1 := hsched_idx
            rw [List.getElem?_eq_getElem hidx_lt] at h1
            injection h1 with h1
            rw [h1]
          -- Convert FrontierState from `u :: sched.take idx` to `sched.take (idx + 1)`
          have hfront_next : FrontierState val (sched.take (idx + 1)) (applyFootprint s fpOut) := by
            have hmem_iff : ∀ v, v ∈ sched.take (idx + 1) ↔ v ∈ u :: sched.take idx := by
              intro v
              rw [htake_succ, List.mem_append, List.mem_singleton, List.mem_cons]
              exact Or.comm
            have hprod_iff : ∀ e ref, ProducedIn r (sched.take (idx + 1)) e ref ↔
                ProducedIn r (u :: sched.take idx) e ref := by
              intro e ref
              cases ref with
              | entry _ => rfl
              | after v _ => simp [ProducedIn, hmem_iff v]
            have hcons_iff : ∀ e ref, ConsumedIn r (sched.take (idx + 1)) e ref ↔
                ConsumedIn r (u :: sched.take idx) e ref := by
              intro e ref
              simp [ConsumedIn, hmem_iff]
            have htf_iff : ∀ e ref, TokenFrontier r (sched.take (idx + 1)) e ref ↔
                TokenFrontier r (u :: sched.take idx) e ref := by
              intro e ref
              simp [TokenFrontier, hprod_iff, hcons_iff]
            refine ⟨?_, ?_, hfront'.outside_frame⟩
            · intro e he
              rcases hfront'.active e he with ⟨ref₀, htf₀, huniq₀, hval₀⟩
              exact ⟨ref₀, (htf_iff e ref₀).mpr htf₀, fun ref h => huniq₀ ref ((htf_iff e ref).mp h), hval₀⟩
            · intro e hnotin ref hprod
              exact hfront'.outside_unproduced e hnotin ref ((hprod_iff e ref).mp hprod)
          -- `afterCtx` covers every `ref ∈ neededByTail tail` whose producer is in `sched.take (idx + 1)`
          have hafterCover : ∀ ref ∈ r.neededByTail tail,
              (match ref with
               | .arg _ => True
               | .res v _ => v ∈ sched.take (idx + 1)) → ref ∈ afterCtx := by
            intro ref href hprod
            cases ref with
            | arg i =>
              apply List.mem_append_left
              rw [hbpRef]
              exact mem_liveCut (hctxCover (.arg i) (neededByTail_subset_cons u tail href) trivial) href
            | res v p =>
              by_cases hvu : v = u
              · subst v
                apply List.mem_append_right
                -- Need p < (S.outVals o).length from well-formedness of ref in neededByTail tail
                have hp_lt : p < (S.outVals o).length := by
                  simp only [neededByTail, nth?_eq_getElem?, List.mem_append, List.mem_flatMap] at href
                  have htyped_ref : (r.valRefType? (.res u p)).isSome := by
                    cases href with
                    | inl h =>
                      rcases h with ⟨w, hw, hmemw⟩
                      have hw_lt : w < r.nodes.length := by
                        have hw_sched : w ∈ sched := by
                          rw [← List.take_append_drop idx sched, hdrop]
                          exact List.mem_append_right _ (List.mem_cons_of_mem u hw)
                        exact (hsched.mem_iff w).mp hw_sched
                      cases hnw : r.nodes[w]? with
                      | none => simp [hnw] at hmemw
                      | some ndw =>
                        rcases hwf.opOnly w ndw hnw with ⟨ow, vsw, esw, rfl⟩
                        simp [hnw, Node.valInputs] at hmemw
                        exact mapM_mem_isSome (hwf.node_wf w ow vsw esw hnw).2.2.1 hmemw
                    | inr h => exact hwf.outVals_typed _ h
                  simp only [valRefType?, nth?_eq_getElem?, hnode] at htyped_ref
                  cases hgp : (S.outVals o)[p]? with
                  | none => simp [hgp] at htyped_ref
                  | some _ => exact (List.getElem?_eq_some_iff.mp hgp).1
                unfold nodeOutRefs
                rw [nth?_eq_getElem?, hnode]
                exact List.mem_map.mpr ⟨p, List.mem_range.mpr hp_lt, rfl⟩
              · have hv_prev : v ∈ sched.take idx := by
                  dsimp only at hprod
                  rw [htake_succ, List.mem_append, List.mem_singleton] at hprod
                  cases hprod with
                  | inl h => exact h
                  | inr h => exact absurd h hvu
                apply List.mem_append_left
                rw [hbpRef]
                exact mem_liveCut (hctxCover (.res v p) (neededByTail_subset_cons u tail href) hv_prev) href
          -- Now split on `tail` (last box vs next box)
          cases tail with
          | nil =>
            -- Last step: exit directly to `.exit 0`!
            simp only [buildBoxes, nth?_eq_getElem?, hnode] at hbb
            injection hbb with hbb_eq
            have hsubB : subBoxes = [⟨.op o, [r.refTypes bypassRefs]⟩] := by
              rw [hbpRef]; exact (congrArg Prod.fst hbb_eq).symm
            have hsubA : subAfter = [[some ⟨.exit 0, r.outVals.map (indexOf afterCtx)⟩]] := by
              simp only [afterCtx, hbpRef]; exact (congrArg Prod.snd hbb_eq).symm
            have hbox_at : w.boxes[idx]? = some ⟨.op o, [r.refTypes bypassRefs]⟩ := by
              have := hwb 0 (by rw [hsubB]; exact Nat.zero_lt_one)
              simpa [hsubB] using this
            have haft_at : w.afterBox[idx]? =
                some [some ⟨.exit 0, r.outVals.map (indexOf afterCtx)⟩] := by
              have := hwa 0 (by rw [hsubA]; exact Nat.zero_lt_one)
              simpa [hsubA] using this
            have hout_sub : ∀ ref ∈ r.outVals, ref ∈ afterCtx := by
              intro ref href
              apply hafterCover ref (neededByTail_out [] href)
              cases ref with
              | arg _ => trivial
              | res v p =>
                have ht := hwf.outVals_typed (.res v p) href
                simp only [valRefType?, nth?_eq_getElem?] at ht
                have hv_lt : v < r.nodes.length := by
                  cases hnv : r.nodes[v]? with
                  | none => simp [hnv] at ht
                  | some _ => exact (List.getElem?_eq_some_iff.mp hnv).1
                have hv_mem : v ∈ sched := (hsched.mem_iff v).mpr hv_lt
                have hlen_take : idx + 1 = sched.length := by simpa using hidxLen
                rw [hlen_take, List.take_length]
                exact hv_mem
            -- Final state equals `sOut` by `hfront_next` + `eff_linear_exit`
            have hsFinal_eq : applyFootprint s fpOut = sOut := by
              have hlen_take : idx + 1 = sched.length := by simpa using hidxLen
              rw [hlen_take, List.take_length] at hfront_next
              funext e
              by_cases he : e ∈ r.inEffs
              · have he_out : e ∈ r.outEffs.map Prod.fst := hwf.outEffs_keys ▸ he
                rcases List.mem_map.mp he_out with ⟨⟨e', ref⟩, hmem, heq⟩
                simp at heq
                subst heq
                have htf_out : TokenFrontier r sched e' ref := by
                  constructor
                  · have hpr := hwf.outEffs_produced (e', ref) hmem
                    cases ref with
                    | entry _ => exact hpr
                    | after v e'' =>
                      rcases hpr with ⟨rfl, ov, vsv, esv, hnv, hev⟩
                      have hv_lt := (List.getElem?_eq_some_iff.mp hnv).1
                      exact ⟨rfl, (hsched.mem_iff v).mpr hv_lt, ov, vsv, esv, hnv, hev⟩
                  · intro ⟨w', _, ow', vsw', esw', hnw', hmemw'⟩
                    exact hwf.eff_linear_exit w' ow' vsw' esw' e' ref hnw' hmemw' hmem
                have h1 := (hfront_next.val_of_frontier htf_out).2
                have h2 := houtEffs e' ref hmem
                rw [h1] at h2
                injection h2
              · rw [hfront_next.outside_frame e he, houtFrame e he]
            have hlog_final : (idx :: logRev).reverse = List.range sched.length := by
              have hlen_take : idx + 1 = sched.length := by simpa using hidxLen
              rw [List.reverse_cons, hlogRev, ← List.range_succ]
              exact congrArg List.range hlen_take
            simp only [List.length_singleton, WiringDiagram.runFromDest, nth?_eq_getElem?,
              hbox_at, haft_at, hbpLen, splitAt_append, hstepGlobal, Boundary.prodCase,
              BoxKind.outBoundary, List.length_singleton, Nat.mul_one, Nat.add_zero,
              List.getElem?_cons_zero, WiringDiagram.routeVals]
            rw [pullPorts_indexOf hafterVals houtVals hout_sub]
            simp only [WiringDiagram.runFromDest, hsFinal_eq, hlog_final]
          | cons uNext tailNext =>
            -- Non-final step: route to box `idx + 1` and invoke `ih`!
            have huNext_lt : uNext < r.nodes.length := by
              have hmem : uNext ∈ sched := by
                rw [← List.take_append_drop idx sched, hdrop]
                exact List.mem_append_right _ (List.mem_cons_of_mem u (List.mem_cons_self ..))
              exact (hsched.mem_iff uNext).mp hmem
            rcases (⟨r.nodes[uNext]'huNext_lt, List.getElem?_eq_getElem huNext_lt⟩ :
              ∃ nd, r.nodes[uNext]? = some nd) with ⟨ndNext, hndNext⟩
            rcases hwf.opOnly uNext ndNext hndNext with ⟨oNext, vsNext, esNext, rfl⟩
            let nextBypassRefs := liveCut afterCtx (r.neededByTail tailNext)
            rw [buildBoxes] at hbb
            simp only [nth?_eq_getElem?, hnode, hndNext] at hbb
            have hafter_eq : liveCut ctx (r.neededByTail (uNext :: tailNext)) ++ r.nodeOutRefs u =
                afterCtx := by
              simp only [afterCtx, hbpRef]
            rw [hafter_eq, ← hbpRef] at hbb
            cases hrec : buildBoxes r (idx + 1) afterCtx (uNext :: tailNext) with
            | none =>
              rw [hrec] at hbb
              cases hbb
            | some pair =>
              rcases pair with ⟨restBoxes, restAfter⟩
              rw [hrec] at hbb
              injection hbb with hbb_eq
              have hsubB : (⟨.op o, [r.refTypes bypassRefs]⟩ :: restBoxes) = subBoxes :=
                congrArg Prod.fst hbb_eq
              have hsubA :
                  ([some ⟨.box (idx + 1) 0 0,
                    (nextBypassRefs ++ vsNext).map (indexOf afterCtx)⟩] :: restAfter) = subAfter :=
                congrArg Prod.snd hbb_eq
              have hbox_at : w.boxes[idx]? = some ⟨.op o, [r.refTypes bypassRefs]⟩ := by
                have := hwb 0 (by rw [← hsubB]; exact Nat.zero_lt_succ _)
                simpa [← hsubB] using this
              have haft_at : w.afterBox[idx]? =
                  some [some ⟨.box (idx + 1) 0 0, (nextBypassRefs ++ vsNext).map (indexOf afterCtx)⟩] := by
                have := hwa 0 (by rw [← hsubA]; exact Nat.zero_lt_succ _)
                simpa [← hsubA] using this
              rcases mapM_filter_some (fun ref => (r.neededByTail tailNext).contains ref) hafterVals with
                ⟨nextBypassVals, hnextBpVals⟩
              rcases val.node_eq uNext oNext vsNext esNext hndNext with
                ⟨nextArgVs, _, _, _, hnextArgVs, _, _, _, _⟩
              have hdrop_next : sched.drop (idx + 1) = uNext :: tailNext := by
                have := congrArg List.tail hdrop
                simpa [List.tail_drop] using this
              have hnext_sub : ∀ ref ∈ nextBypassRefs ++ vsNext, ref ∈ afterCtx := by
                intro ref href
                cases List.mem_append.mp href with
                | inl h1 => exact (List.mem_filter.mp h1).1
                | inr h2 =>
                  apply hafterCover ref (neededByTail_head hndNext h2)
                  cases ref with
                  | arg _ => trivial
                  | res v q =>
                    have hidx1_lt : idx + 1 < sched.length := by simp at hidxLen; omega
                    have hsched_next : sched[idx + 1]? = some uNext := by
                      have := congrArg List.head? hdrop_next
                      simp [List.getElem?_eq_getElem hidx1_lt] at this
                      simpa [List.getElem?_eq_getElem hidx1_lt] using this
                    have hv_dep : v ∈ (Node.op oNext vsNext esNext).deps := by
                      simp only [Node.deps, Node.valInputs, List.mem_append, List.mem_filterMap]
                      left; exact ⟨.res v q, h2, rfl⟩
                    have ht := mapM_mem_isSome (hwf.node_wf uNext oNext vsNext esNext hndNext).2.2.1 h2
                    simp only [valRefType?, nth?_eq_getElem?] at ht
                    have hv_lt : v < r.nodes.length := by
                      cases hnv : r.nodes[v]? with
                      | none => simp [hnv] at ht
                      | some _ => exact (List.getElem?_eq_some_iff.mp hnv).1
                    rcases List.getElem_of_mem ((hsched.mem_iff v).mpr hv_lt) with ⟨j, hjlt, hj⟩
                    have hj_opt : sched[j]? = some v := by rw [List.getElem?_eq_getElem hjlt, hj]
                    have hj_lt := hsched.respects_deps (idx + 1) j uNext v (.op oNext vsNext esNext)
                      hsched_next hj_opt hndNext hv_dep
                    have hj_take : j < (sched.take (idx + 1)).length := by
                      rw [List.length_take]; exact Nat.lt_min.mpr ⟨hj_lt, hjlt⟩
                    have : (sched.take (idx + 1))[j]'hj_take = v := by simpa [List.getElem_take] using hj
                    exact this ▸ List.getElem_mem hj_take
              have hnext_mapM : (nextBypassRefs ++ vsNext).mapM val.valOf =
                  some (nextBypassVals ++ nextArgVs) :=
                mapM_append hnextBpVals hnextArgVs
              have hwb_rest : ∀ j, j < restBoxes.length → w.boxes[(idx + 1) + j]? = restBoxes[j]? := by
                intro j hj
                have := hwb (j + 1) (by rw [← hsubB]; exact Nat.succ_lt_succ hj)
                have hadd : idx + (j + 1) = (idx + 1) + j := by omega
                rw [hadd] at this
                simpa [← hsubB] using this
              have hwa_rest : ∀ j, j < restAfter.length → w.afterBox[(idx + 1) + j]? = restAfter[j]? := by
                intro j hj
                have := hwa (j + 1) (by rw [← hsubA]; exact Nat.succ_lt_succ hj)
                have hadd : idx + (j + 1) = (idx + 1) + j := by omega
                rw [hadd] at this
                simpa [← hsubA] using this
              have hlog_next : (idx :: logRev).reverse = List.range (idx + 1) := by
                rw [List.reverse_cons, hlogRev, ← List.range_succ]
              simp only [List.length_cons, WiringDiagram.runFromDest, nth?_eq_getElem?,
                hbox_at, haft_at, hbpLen, splitAt_append, hstepGlobal, Boundary.prodCase,
                BoxKind.outBoundary, Nat.zero_mul, Nat.add_zero, List.getElem?_cons_zero,
                WiringDiagram.routeVals]
              rw [pullPorts_indexOf hafterVals hnext_mapM hnext_sub]
              dsimp only
              exact ih (idx + 1) afterCtx (bypassVals ++ vOut) (applyFootprint s fpOut) (idx :: logRev)
                restBoxes restAfter uNext tailNext oNext vsNext esNext
                rfl (by simp at hidxLen ⊢; omega) hdrop_next hrec hwb_rest hwa_rest
                hndNext hafterTyped hafterCover hafterVals hfront_next
                nextBypassRefs nextBypassVals nextArgVs rfl hnextBpVals hnextArgVs hlog_next
      -- Instantiate the suffix invariant at `idx = 0`!
      rcases mapM_filter_some (fun ref => (r.neededByTail tail₀).contains ref) hinitVals with
        ⟨firstBpVals, hfirstBpVals⟩
      rcases val.node_eq u₀ o₀ vs₀ es₀ hnd₀ with ⟨firstArgVs, _, _, _, hfirstArgVs, _, _, _, _⟩
      have hfirst_sub : ∀ ref ∈ firstBypassRefs ++ vs₀, ref ∈ initCtx := by
        intro ref href
        cases List.mem_append.mp href with
        | inl h1 => exact (List.mem_filter.mp h1).1
        | inr h2 =>
          cases ref with
          | arg i =>
            have ht := mapM_mem_isSome (hwf.node_wf u₀ o₀ vs₀ es₀ hnd₀).2.2.1 h2
            simp only [valRefType?, nth?_eq_getElem?] at ht
            have hilt : i < r.inVals.length := by
              cases hgi : r.inVals[i]? with
              | none => simp [hgi] at ht
              | some _ => exact (List.getElem?_eq_some_iff.mp hgi).1
            exact List.mem_map.mpr ⟨i, List.mem_range.mpr hilt, rfl⟩
          | res v q =>
            exfalso
            have hv_dep : v ∈ (Node.op o₀ vs₀ es₀).deps := by
              simp only [Node.deps, Node.valInputs, List.mem_append, List.mem_filterMap]
              left; exact ⟨.res v q, h2, rfl⟩
            have ht := mapM_mem_isSome (hwf.node_wf u₀ o₀ vs₀ es₀ hnd₀).2.2.1 h2
            simp only [valRefType?, nth?_eq_getElem?] at ht
            have hv_lt : v < r.nodes.length := by
              cases hnv : r.nodes[v]? with
              | none => simp [hnv] at ht
              | some _ => exact (List.getElem?_eq_some_iff.mp hnv).1
            rcases List.getElem_of_mem ((hsched.mem_iff v).mpr hv_lt) with ⟨j, hjlt, hj⟩
            have hj_opt : sched[j]? = some v := by rw [List.getElem?_eq_getElem hjlt, hj]
            have h0 : sched[0]? = some u₀ := by simp [hsched_eq]
            have := hsched.respects_deps 0 j u₀ v (.op o₀ vs₀ es₀) h0 hj_opt hnd₀ hv_dep
            omega
      have hinitCover : ∀ ref ∈ r.neededByTail (u₀ :: tail₀),
          (match ref with | .arg _ => True | .res v _ => v ∈ sched.take 0) → ref ∈ initCtx := by
        intro ref href hprod
        cases ref with
        | arg i =>
          have ht : (r.valRefType? (.arg i)).isSome := by
            simp only [neededByTail, nth?_eq_getElem?, List.mem_append, List.mem_flatMap] at href
            cases href with
            | inl h =>
              rcases h with ⟨w, hw, hmemw⟩
              cases hnw : r.nodes[w]? with
              | none => simp [hnw] at hmemw
              | some ndw =>
                rcases hwf.opOnly w ndw hnw with ⟨ow, vsw, esw, rfl⟩
                simp [hnw, Node.valInputs] at hmemw
                exact mapM_mem_isSome (hwf.node_wf w ow vsw esw hnw).2.2.1 hmemw
            | inr h => exact hwf.outVals_typed _ h
          simp only [valRefType?, nth?_eq_getElem?] at ht
          have hilt : i < r.inVals.length := by
            cases hgi : r.inVals[i]? with
            | none => simp [hgi] at ht
            | some _ => exact (List.getElem?_eq_some_iff.mp hgi).1
          exact List.mem_map.mpr ⟨i, List.mem_range.mpr hilt, rfl⟩
        | res v _ => simp at hprod
      change firstBypassRefs.mapM val.valOf = some firstBpVals at hfirstBpVals
      simp only [WiringDiagram.exec, nth?_eq_getElem?, w, List.getElem?_cons_zero,
        WiringDiagram.routeVals]
      rw [pullPorts_indexOf hinitVals (mapM_append hfirstBpVals hfirstArgVs) hfirst_sub]
      dsimp only
      have hres := hrun_suffix (u₀ :: tail₀) 0 initCtx argVals s₀ [] boxes afterBox u₀ tail₀ o₀ vs₀ es₀
        rfl (by simp [hsched_eq]) (by simp [hsched_eq]) hbuild
        (fun j _ => by simp [w]) (fun j _ => by simp [w])
        hnd₀ hinitTyped hinitCover hinitVals (frontierState_nil val)
        firstBypassRefs firstBpVals firstArgVs rfl hfirstBpVals hfirstArgVs rfl
      simpa [hsched_eq, w] using hres

/-- Corollary: any two valid schedules of a well-formed op-only Layer 1 region compile to
Layer 2 `Int(Poly_★)` wiring diagrams that produce identical output values and identical final
global states (including when independent operations or disjoint `Eff` tokens are reordered). -/
theorem schedules_agree {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (hlaw : sem.Lawful) (asBool : Tagged Val → Option Bool)
    {r : Region S} (hwf : r.WellFormedOp)
    {argVals resVals : List (Tagged Val)} {s₀ sOut : State Part}
    (hargs : TypedVals r.inVals argVals)
    (heval : r.Eval sem argVals s₀ resVals sOut)
    {sched₁ sched₂ : List NodeId}
    (h1 : r.ValidSchedule sched₁) (h2 : r.ValidSchedule sched₂) :
    ∃ w₁ w₂,
      r.toWiring sched₁ = some w₁ ∧
      r.toWiring sched₂ = some w₂ ∧
      w₁.exec sem asBool (sched₁.length + 1) 0 argVals s₀ =
        some (0, resVals, sOut, List.range sched₁.length) ∧
      w₂.exec sem asBool (sched₂.length + 1) 0 argVals s₀ =
        some (0, resVals, sOut, List.range sched₂.length) := by
  rcases toWiring_sound sem hlaw asBool hwf hargs heval h1 with ⟨w₁, hw₁, he₁⟩
  rcases toWiring_sound sem hlaw asBool hwf hargs heval h2 with ⟨w₂, hw₂, he₂⟩
  exact ⟨w₁, w₂, hw₁, hw₂, he₁, he₂⟩

end Soundness

end Region

end Sonatina
