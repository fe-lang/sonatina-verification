import Prelude
import Sonatina.Lowering
import Sonatina.ControlRun
import Sonatina.OperationMachine

/-!
# Constructive Layer 1 region runs and Layer 1 → Layer 2 simulation

`Type`-valued sequential run semantics of Layer 1 RVSDG regions, its forward simulation under
`Region.lowerRegion` into Layer 2 `WiringDiagram.DiagRun`, an executable witness-producing
interpreter (`Region.runnerAtT`), and bridges to both the `Prop` sequential relation
(`Region.runAtT_to_runSeqAt`, `Region.runT_to_runSeq`) and `Free` computations over
`Signature.container` (`Region.runAt1ToFree`).

- `Region.RunEnd`: `Halt ⊕ (List (Tagged Val) × State Part)`.
- `Region.ThetaRunT`: `Prelude.Loop (Region.ThetaRound asBool Body)` (loop runs as unrolling
  counts with no step index).
- `Region.NodeRunT`, `Region.NodesRunT`, `Region.RegionRunT`, `Region.RunAtT`, `Region.RunT`:
  depth-indexed constructive sequential runs of regions with `op`, `select`, `gamma`, and `theta`.
- `Region.lowerRegionRun`: axiom-free forward simulation from `Region.RunT` to
  `WiringDiagram.DiagRun`.

Every `Type`-valued declaration in this module is axiom-free.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container Sonatina.ListNat Sonatina.WiringDiagram
open scoped Prelude

/-! ### Constructive `Ctx` / `Env` helpers -/

section CtxHelpers

variable {Ty : Type} {Val : Ty → Type}

private def ctxPullOpt {ctx : Ctx Ty} {env : Region.Env Val} {kv cv : List (Tagged Val)}
    (hctx : mapMOpt env ctx.refs ≡ some cv) :
    (targets : List ValRef) → {ps : List Nat} → {tv : List (Tagged Val)} →
      mapMOpt (ctx.port kv.length) targets ≡ some ps →
      mapMOpt env targets ≡ some tv →
      mapMOpt (nth? (kv ++ cv)) ps ≡ some tv
  | [], _, _, hps, htv =>
      Identity.transport (fun ps' => mapMOpt (nth? (kv ++ cv)) ps' ≡ some _)
        (Identity.someInject hps) (Identity.cong some (Identity.someInject htv))
  | t :: ts, _, tv, hps, htv =>
      let ⟨p, _, hpt, hps', hpeq⟩ := optConsSome hps
      let ⟨y, _, hft, htv', hteq⟩ := optConsSome htv
      let idxStep : (oi : Option Nat) → indexOf? t ctx.refs ≡ oi →
          (match oi with | none => none | some i => some (kv.length + i)) ≡ some p →
          nth? (kv ++ cv) p ≡ some y
        | none, _, h0 => (Identity.noneNotSome h0).elim
        | some i, hi, h0 =>
            let hpEq : kv.length + i ≡ p := Identity.someInject h0
            Identity.transport (fun q => nth? (kv ++ cv) q ≡ some y) hpEq
              ((nthAppendRight kv cv i).trans
                ((mapMOptNth ctx.refs hctx i (indexOfNth ctx.refs hi)).trans hft))
      let hcell := idxStep (indexOf? t ctx.refs) Identity.refl hpt
      let ih := ctxPullOpt hctx ts hps' htv'
      Identity.transport (fun ps0 => mapMOpt (nth? (kv ++ cv)) ps0 ≡ some tv) hpeq
        ((Identity.cong₂ optCons hcell ih).trans (Identity.cong some hteq))

/-- Pulling values along `ctx.ports` reads the values bound in `env`. -/
def Ctx.pullConstructive {ctx : Ctx Ty} {env : Region.Env Val} {kv cv : List (Tagged Val)}
    {targets : List ValRef} {ps : List Nat} {tv : List (Tagged Val)}
    (hctx : mapMOpt env ctx.refs ≡ some cv) (hps : ctx.ports kv.length targets ≡ some ps)
    (htv : mapMOpt env targets ≡ some tv) :
    PolyMap.pullPorts ps (kv ++ cv) ≡ some tv :=
  (mapMEqMapMOpt _ _).trans (ctxPullOpt hctx targets ((mapMEqMapMOpt _ _).symm.trans hps) htv)

private theorem ctx_mem_refs_of_tyOf {ctx : Ctx Ty} {ref : ValRef} {ty : Ty} :
    ctx.tyOf ref = some ty → ref ∈ ctx.refs :=
  match ctx with
  | [] => fun h => nomatch h
  | (ref', _) :: _ => fun h => by
    unfold Ctx.tyOf at h
    by_cases heq : ref = ref'
    · subst heq; exact List.Mem.head _
    · rw [if_neg heq] at h; exact List.Mem.tail _ (ctx_mem_refs_of_tyOf h)

private theorem ctx_mem_liveFrom {ctx : Ctx Ty} {u : NodeId} {needed seen : List ValRef}
    {p : ValRef × Ty} :
    p ∈ ctx.liveFrom u seen needed → p.1 ∈ ctx.refs ∧ Ctx.isResOf u p.1 = false :=
  match needed with
  | [] => fun h => nomatch h
  | ref :: _ => fun hp => by
    unfold Ctx.liveFrom at hp
    cases hskip : (seen.contains ref || Ctx.isResOf u ref) with
    | true =>
      rw [hskip, if_pos rfl] at hp
      exact ctx_mem_liveFrom hp
    | false =>
      rw [hskip, if_neg (fun h => nomatch h)] at hp
      cases hty : ctx.tyOf ref with
      | none =>
        rw [hty] at hp
        exact ctx_mem_liveFrom hp
      | some ty =>
        rw [hty] at hp
        cases hp with
        | head =>
          refine ⟨ctx_mem_refs_of_tyOf hty, ?_⟩
          cases hres : Ctx.isResOf u ref with
          | false => rfl
          | true =>
            rw [hres] at hskip
            cases hb : seen.contains ref <;> rw [hb] at hskip <;> cases hskip
        | tail _ hm => exact ctx_mem_liveFrom hm

private theorem mem_map_elim {α β : Type} {f : α → β} {b : β} :
    ∀ {xs : List α}, b ∈ xs.map f → ∃ a, a ∈ xs ∧ f a = b
  | [], h => nomatch h
  | x :: _, h => by
    cases h with
    | head => exact ⟨x, List.Mem.head _, rfl⟩
    | tail _ hm =>
      match mem_map_elim hm with
      | ⟨a, ha, heq⟩ => exact ⟨a, List.Mem.tail _ ha, heq⟩

private def mapMOptLiveAt {ctx : Ctx Ty} {env : Region.Env Val} {cv : List (Tagged Val)}
    (hctx : mapMOpt env ctx.refs ≡ some cv) (u : NodeId) (needed : List ValRef) :
    (lv : List (Tagged Val)) × (mapMOpt env (ctx.liveAt u needed).refs ≡ some lv) :=
  mapMOptOfForall (ctx.liveAt u needed).refs fun _ hx =>
    mapMOptMemSome hctx (by
      match mem_map_elim hx with
      | ⟨p, hp, hpeq⟩ => rw [← hpeq]; exact (ctx_mem_liveFrom hp).1)

private def envBindOfNotRes (env : Region.Env Val) (u : NodeId) (outs : List (Tagged Val)) :
    (ref : ValRef) → Ctx.isResOf u ref = false → env.bind u outs ref ≡ env ref
  | .arg _, _ => Identity.refl
  | .res u' _, h =>
      iteFalse (inferInstance : Decidable (u' = u)) (fun heq => by
        subst heq
        have h1 : (u' == u') = false := h
        have h2 : (u' == u') = true := decide_eq_true rfl
        rw [h2] at h1; cases h1)

private def mapMOptLiveAtBind {ctx : Ctx Ty} {env : Region.Env Val} {u : NodeId} {needed : List ValRef}
    {lv : List (Tagged Val)} (outs : List (Tagged Val))
    (h : mapMOpt env (ctx.liveAt u needed).refs ≡ some lv) :
    mapMOpt (env.bind u outs) (ctx.liveAt u needed).refs ≡ some lv :=
  (mapMOptCongr (ctx.liveAt u needed).refs fun x hx =>
    envBindOfNotRes env u outs x (by
      match mem_map_elim hx with
      | ⟨p, hp, hpeq⟩ => rw [← hpeq]; exact (ctx_mem_liveFrom hp).2)).trans h

private def mapMOptResFrom {env : Region.Env Val} {u : NodeId} :
    (tys : List Ty) → (pre outs : List (Tagged Val)) → outs.length ≡ tys.length →
      mapMOpt (env.bind u (pre ++ outs)) (Ctx.resFrom u pre.length tys).refs ≡ some outs
  | [], _, [], _ => Identity.refl
  | [], _, _ :: _, h => nomatch h.toEq
  | _ :: _, _, [], h => nomatch h.toEq
  | _ :: tys, pre, x :: outs, h =>
      let hcell : env.bind u (pre ++ x :: outs) (.res u pre.length) ≡ some x :=
        (iteTrue (inferInstance : Decidable (u = u)) rfl).trans
          (nthAppendRight pre (x :: outs) 0)
      let ih := mapMOptResFrom tys (pre ++ [x]) outs (Identity.ofEq (Nat.succ.inj h.toEq))
      let ih' : mapMOpt (env.bind u (pre ++ x :: outs)) (Ctx.resFrom u (pre.length + 1) tys).refs ≡ some outs :=
        Identity.transport
          (fun l => mapMOpt (env.bind u l) (Ctx.resFrom u (pre.length + 1) tys).refs ≡ some outs)
          (appendSingleAppend x outs pre)
          (Identity.transport
            (fun n => mapMOpt (env.bind u ((pre ++ [x]) ++ outs)) (Ctx.resFrom u n tys).refs ≡ some outs)
            (lengthAppendSingle x pre) ih)
      Identity.cong₂ optCons hcell ih'

private def mapMOptOfOuts (env : Region.Env Val) (u : NodeId) {tys : List Ty} {outs : List (Tagged Val)}
    (h : outs.length ≡ tys.length) :
    mapMOpt (env.bind u outs) (Ctx.ofOuts u tys).refs ≡ some outs :=
  mapMOptResFrom tys [] outs h

private def mapMOptArgsFrom :
    (tys : List Ty) → (pre args : List (Tagged Val)) → args.length ≡ tys.length →
      mapMOpt (Region.Env.ofArgs (pre ++ args)) (Ctx.argsFrom pre.length tys).refs ≡ some args
  | [], _, [], _ => Identity.refl
  | [], _, _ :: _, h => nomatch h.toEq
  | _ :: _, _, [], h => nomatch h.toEq
  | _ :: tys, pre, x :: args, h =>
      let hcell : Region.Env.ofArgs (pre ++ x :: args) (.arg pre.length) ≡ some x :=
        nthAppendRight pre (x :: args) 0
      let ih := mapMOptArgsFrom tys (pre ++ [x]) args (Identity.ofEq (Nat.succ.inj h.toEq))
      let ih' : mapMOpt (Region.Env.ofArgs (pre ++ x :: args)) (Ctx.argsFrom (pre.length + 1) tys).refs ≡ some args :=
        Identity.transport
          (fun l => mapMOpt (Region.Env.ofArgs l) (Ctx.argsFrom (pre.length + 1) tys).refs ≡ some args)
          (appendSingleAppend x args pre)
          (Identity.transport
            (fun n => mapMOpt (Region.Env.ofArgs ((pre ++ [x]) ++ args)) (Ctx.argsFrom n tys).refs ≡ some args)
            (lengthAppendSingle x pre) ih)
      Identity.cong₂ optCons hcell ih'

private def mapMOptOfArgs {tys : List Ty} {args : List (Tagged Val)} (h : args.length ≡ tys.length) :
    mapMOpt (Region.Env.ofArgs args) (Ctx.ofArgs tys).refs ≡ some args :=
  mapMOptArgsFrom tys [] args h

private def lengthCarried {K : List Ty} {ctx : Ctx Ty} {env : Region.Env Val}
    {kv cv : List (Tagged Val)} (hk : kv.length ≡ K.length)
    (hctx : mapMOpt env ctx.refs ≡ some cv) :
    (kv ++ cv).length ≡ (K ++ ctx.tys).length :=
  ((lengthAppend kv cv).trans
    (Identity.cong₂ (· + ·) hk
      ((mapMOptLength ctx.refs hctx).trans
        (identityOfNatEq _ _ ((length_map_eq Prod.fst ctx).trans (length_map_eq Prod.snd ctx).symm))))).trans
    (lengthAppend K ctx.tys).symm

end CtxHelpers

/-! ### `Type`-valued Layer 1 run semantics (`Prelude.Loop` for `θ`) -/

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
  [DecidableEq Eff]

/-- Result of a sequential Layer 1 region run: a halt or output values with the final state. -/
abbrev RunEnd (Val : Ty → Type) (Part : Eff → Type) : Type :=
  Halt ⊕ (List (Tagged Val) × State Part)

/-- Embed a single-exit region outcome into a Layer 2 diagram outcome at exit `0`. -/
def RunEnd.toDiagram : RunEnd Val Part → WiringDiagram.End Val Part
  | .inl h => .inl h
  | .inr (vs, s) => .inr (0, vs, s)

/-- Prepend carried values to a region outcome. -/
def RunEnd.carried (kv : List (Tagged Val)) : RunEnd Val Part → RunEnd Val Part
  | .inl h => .inl h
  | .inr (vs, s) => .inr (kv ++ vs, s)

/-- Prepending no carried values leaves a region outcome unchanged. -/
def RunEnd.carriedNil : (e : RunEnd Val Part) → RunEnd.carried [] e ≡ e
  | .inl _ => Identity.refl
  | .inr _ => Identity.refl

/-- Convert a `RunEnd` to a three-way `Outcome`. -/
def RunEnd.toOutcome : RunEnd Val Part → Outcome (List (Tagged Val) × State Part)
  | .inl .stop => .stop
  | .inl .fault => .fault
  | .inr p => .ok p

/-- One round of a `theta` loop body, feeding `Prelude.Loop`. -/
inductive ThetaRound (asBool : Tagged Val → Option Bool)
    (Body : List (Tagged Val) → State Part → RunEnd Val Part → Type) :
    List (Tagged Val) × State Part →
    RunEnd Val Part ⊕ (List (Tagged Val) × State Part) → Type where
  | stop {v : List (Tagged Val)} {s : State Part} :
      Body v s (.inl .stop) →
      ThetaRound asBool Body (v, s) (.inl (.inl .stop))
  | done {v v' : List (Tagged Val)} {c : Tagged Val} {s s' : State Part} :
      Body v s (.inr (c :: v', s')) → asBool c ≡ some false →
      ThetaRound asBool Body (v, s) (.inl (.inr (v', s')))
  | again {v v' : List (Tagged Val)} {c : Tagged Val} {s s' : State Part} :
      Body v s (.inr (c :: v', s')) → asBool c ≡ some true →
      ThetaRound asBool Body (v, s) (.inr (v', s'))

/-- A `Type`-valued run of a `theta` loop via `Prelude.Loop`. -/
abbrev ThetaRunT (asBool : Tagged Val → Option Bool)
    (Body : List (Tagged Val) → State Part → RunEnd Val Part → Type)
    (v : List (Tagged Val)) (s : State Part) (e : RunEnd Val Part) : Type :=
  Prelude.Loop (ThetaRound asBool Body) (v, s) e

/-- A `Type`-valued run of one RVSDG node. -/
inductive NodeRunT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (sub : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type)
    (env : Env Val) :
    Node S → State Part → RunEnd Val Part → Type where
  | opOk {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
      {args outs : List (Tagged Val)} {s s' : State Part} :
      mapMOpt env vs ≡ some args →
      sem.stepOutcome o args s ≡ .ok (outs, s') →
      NodeRunT sem asBool sub env (.op o vs es) s (.inr (outs, s'))
  | opStop {o : S.Op} {vs : List ValRef} {es : List (Eff × EffRef Eff)}
      {args : List (Tagged Val)} {s : State Part} :
      mapMOpt env vs ≡ some args →
      sem.stepOutcome o args s ≡ .stop →
      NodeRunT sem asBool sub env (.op o vs es) s (.inl .stop)
  | select {outTys : List Ty} {c : ValRef} {ts fs : List ValRef} {flag : Tagged Val}
      {b : Bool} {outs : List (Tagged Val)} {s : State Part} :
      env c ≡ some flag → asBool flag ≡ some b →
      mapMOpt env (if b then ts else fs) ≡ some outs →
      NodeRunT sem asBool sub env (.select outTys c ts fs) s (.inr (outs, s))
  | gamma {c : ValRef} {vs : List ValRef} {es : List (Eff × EffRef Eff)} {brs : List (Region S)}
      {flag : Tagged Val} {b : Bool} {br : Region S} {args : List (Tagged Val)}
      {s : State Part} {e : RunEnd Val Part} :
      env c ≡ some flag → asBool flag ≡ some b → nth? brs (if b then 0 else 1) ≡ some br →
      mapMOpt env vs ≡ some args → sub br args s e →
      NodeRunT sem asBool sub env (.gamma c vs es brs) s e
  | theta {vs : List ValRef} {es : List (Eff × EffRef Eff)} {body : Region S}
      {args : List (Tagged Val)} {s : State Part} {e : RunEnd Val Part} :
      mapMOpt env vs ≡ some args → ThetaRunT asBool (sub body) args s e →
      NodeRunT sem asBool sub env (.theta vs es body) s e

/-- A `Type`-valued run of a scheduled list of nodes in order. -/
inductive NodesRunT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (sub : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type)
    (r : Region S) :
    List NodeId → Env Val → State Part → Halt ⊕ (Env Val × State Part) → Type where
  | nil {env : Env Val} {s : State Part} :
      NodesRunT sem asBool sub r [] env s (.inr (env, s))
  | cons {u : NodeId} {us : List NodeId} {n : Node S} {env : Env Val}
      {outs : List (Tagged Val)} {s s₁ : State Part} {e : Halt ⊕ (Env Val × State Part)} :
      nth? r.nodes u ≡ some n →
      NodeRunT sem asBool sub env n s (.inr (outs, s₁)) →
      NodesRunT sem asBool sub r us (env.bind u outs) s₁ e →
      NodesRunT sem asBool sub r (u :: us) env s e
  | stop {u : NodeId} {us : List NodeId} {n : Node S} {env : Env Val} {s : State Part} :
      nth? r.nodes u ≡ some n →
      NodeRunT sem asBool sub env n s (.inl .stop) →
      NodesRunT sem asBool sub r (u :: us) env s (.inl .stop)

/-- A `Type`-valued run of a region along schedule policy `pick`. -/
inductive RegionRunT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (sub : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type)
    (pick : Region S → List NodeId) (r : Region S) (args : List (Tagged Val)) (s : State Part) :
    RunEnd Val Part → Type where
  | ok {env : Env Val} {outs : List (Tagged Val)} {s' : State Part} :
      NodesRunT sem asBool sub r (pick r) (Env.ofArgs args) s (.inr (env, s')) →
      mapMOpt env r.outVals ≡ some outs →
      RegionRunT sem asBool sub pick r args s (.inr (outs, s'))
  | stop :
      NodesRunT sem asBool sub r (pick r) (Env.ofArgs args) s (.inl .stop) →
      RegionRunT sem asBool sub pick r args s (.inl .stop)

/-- A `Type`-valued sequential run of a region with sub-regions to depth `d`. -/
def RunAtT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (pick : Region S → List NodeId) :
    Nat → Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type
  | 0, _, _, _, _ => Empty
  | d + 1, r, args, s, e => RegionRunT sem asBool (RunAtT sem asBool pick d) pick r args s e

/-- A `Type`-valued sequential run of a region at some nesting depth. -/
abbrev RunT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (pick : Region S → List NodeId) (r : Region S) (args : List (Tagged Val))
    (s : State Part) (e : RunEnd Val Part) : Type :=
  (d : Nat) × RunAtT sem asBool pick d r args s e

/-- Output arity of a `RunAtT` witness. -/
def outLenRunAt {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {pick : Region S → List NodeId} :
    (d : Nat) → (r : Region S) → {args outs : List (Tagged Val)} → {s s' : State Part} →
    RunAtT sem asBool pick d r args s (.inr (outs, s')) → outs.length ≡ r.outVals.length
  | 0, _, _, _, _, _, h => h.elim
  | _ + 1, r, _, _, _, _, .ok _ hout => mapMOptLength r.outVals hout

/-! ### `Type`-valued Layer 1 → Layer 2 simulation (`lowerRegionRun`) -/

section LowerSim

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

private def pullWireEqSome {K : List Ty} {ctx : Ctx Ty} {targets : List ValRef} {w : WiringDiagram S}
    (h : pullWire (S := S) K ctx targets ≡ some w) :
    (ps : List Nat) × (tys : List Ty) × (ctx.ports K.length targets ≡ some ps) ×
      (w ≡ WiringDiagram.wire (K ++ ctx.tys) (K ++ tys) (List.range K.length ++ ps)) :=
  let step1 : (op : Option (List Nat)) → ctx.ports K.length targets ≡ op →
      (match op with
        | none => none
        | some ps => match ctx.tysOf targets with
          | none => none
          | some tys => some (WiringDiagram.wire (S := S) (K ++ ctx.tys) (K ++ tys) (List.range K.length ++ ps))) ≡ some w →
      (ps : List Nat) × (tys : List Ty) × (ctx.ports K.length targets ≡ some ps) ×
        (w ≡ WiringDiagram.wire (K ++ ctx.tys) (K ++ tys) (List.range K.length ++ ps))
    | none, _, h => (Identity.noneNotSome h).elim
    | some ps, hps, h =>
        let step2 : (ot : Option (List Ty)) → ctx.tysOf targets ≡ ot →
            (match ot with
              | none => none
              | some tys => some (WiringDiagram.wire (S := S) (K ++ ctx.tys) (K ++ tys) (List.range K.length ++ ps))) ≡ some w →
            (ps : List Nat) × (tys : List Ty) × (ctx.ports K.length targets ≡ some ps) ×
              (w ≡ WiringDiagram.wire (K ++ ctx.tys) (K ++ tys) (List.range K.length ++ ps))
          | none, _, h0 => (Identity.noneNotSome h0).elim
          | some tys, _, h0 => ⟨ps, tys, hps, (Identity.someInject h0).symm⟩
        step2 (ctx.tysOf targets) Identity.refl h
  step1 (ctx.ports K.length targets) Identity.refl h

omit [DecidableEq Eff] in
private theorem pullWireAligned {K : List Ty} {ctx : Ctx Ty} {targets : List ValRef} {w : WiringDiagram S}
    (h : pullWire (S := S) K ctx targets ≡ some w) : w.Aligned := by
  have ⟨_, _, _, hw⟩ := pullWireEqSome h
  cases hw.toEq
  exact rfl

private def pullWireRun {K : List Ty} {ctx : Ctx Ty} {targets : List ValRef} {w : WiringDiagram S}
    (h : pullWire (S := S) K ctx targets ≡ some w)
    {env : Env Val} {kv cv tv : List (Tagged Val)}
    (hk : kv.length ≡ K.length) (hctx : mapMOpt env ctx.refs ≡ some cv)
    (htv : mapMOpt env targets ≡ some tv) (s : State Part) :
    DiagRun sem asBool w (kv ++ cv) s (.inr (0, kv ++ tv, s)) :=
  let ⟨ps, tys, hps, hw⟩ := pullWireEqSome h
  let hps' : ctx.ports kv.length targets ≡ some ps :=
    Identity.transport (fun n => ctx.ports n targets ≡ some ps) hk.symm hps
  let hpull : PolyMap.pullPorts (List.range K.length ++ ps) (kv ++ cv) ≡ some (kv ++ tv) :=
    pullPortsAppend
      (Identity.transport (fun n => PolyMap.pullPorts (List.range n) (kv ++ cv) ≡ some kv) hk
        (pullPortsPrefix kv cv))
      (Ctx.pullConstructive hctx hps' htv)
  Identity.transport (fun d => DiagRun sem asBool d (kv ++ cv) s (.inr (0, kv ++ tv, s))) hw.symm
    (wireRun (K ++ ctx.tys) (K ++ tys) s hpull)

private def flagLastRun {k n : Nat} {carried state : List Ty} {boolTy : Ty}
    {kv v' : List (Tagged Val)} {c : Tagged Val} (hk : kv.length ≡ k) (hn : v'.length ≡ n)
    (s : State Part) :
    DiagRun sem asBool (flagLast (S := S) k n carried state boolTy) (kv ++ c :: v') s
      (.inr (0, kv ++ v' ++ [c], s)) :=
  let h1 : PolyMap.pullPorts (List.range k) (kv ++ c :: v') ≡ some kv :=
    Identity.transport (fun m => PolyMap.pullPorts (List.range m) (kv ++ c :: v') ≡ some kv) hk
      (pullPortsPrefix kv (c :: v'))
  let hshift := pullPortsShift (kv ++ [c])
    (Identity.transport (fun m => PolyMap.pullPorts (List.range m) v' ≡ some v') hn (pullPortsRange v'))
  let h2 : PolyMap.pullPorts ((List.range n).map (k + 1 + ·)) (kv ++ c :: v') ≡ some v' :=
    Identity.transport
      (fun l => PolyMap.pullPorts ((List.range n).map (k + 1 + ·)) l ≡ some v')
      (appendSingleAppend c v' kv)
      (Identity.transport
        (fun m => PolyMap.pullPorts ((List.range n).map (m + ·)) ((kv ++ [c]) ++ v') ≡ some v')
        ((lengthAppendSingle c kv).trans (Identity.cong (· + 1) hk))
        hshift)
  let h3 : PolyMap.pullPorts [k] (kv ++ c :: v') ≡ some [c] :=
    (mapMEqMapMOpt (nth? (kv ++ c :: v')) [k]).trans
      (Identity.cong (fun o => optCons o (some []))
        ((Identity.cong (nth? (kv ++ c :: v')) hk.symm).trans (nthAppendRight kv (c :: v') 0)))
  wireRun _ _ s (pullPortsAppend (pullPortsAppend h1 h2) h3)

private def outArityStepOutcome (harity : sem.OutArity) {o : S.Op} {args outs : List (Tagged Val)}
    {s s' : State Part} (h : sem.stepOutcome o args s ≡ .ok (outs, s')) :
    outs.length ≡ (S.outVals o).length :=
  let step : (ev : Option (List (Tagged Val) × Footprint Part)) →
      sem.eval o args (readFootprint s (S.effects o)) = ev →
      (match
        (match ev with
          | some r => .ok r
          | none =>
            match sem.stopsOn o args (readFootprint s (S.effects o)) with
            | true => .stop
            | false => .fault : Outcome (List (Tagged Val) × Footprint Part)) with
        | .ok (outs', fp') => .ok (outs', applyFootprint s fp')
        | .stop => .stop
        | .fault => .fault : Outcome (List (Tagged Val) × State Part)) = .ok (outs, s') →
      outs.length = (S.outVals o).length
    | some (outs', fp'), hev, hok =>
        match hok with
        | rfl => harity o args (readFootprint s (S.effects o)) outs' fp' hev
    | none, _, hok =>
        match sem.stopsOn o args (readFootprint s (S.effects o)), hok with
        | true, hok => nomatch hok
        | false, hok => nomatch hok
  identityOfNatEq outs.length (S.outVals o).length
    (step (sem.eval o args (readFootprint s (S.effects o))) rfl h.toEq)

/-- Constructive lowering specification for a sub-region lowering map `sub`. -/
def LowerSpecT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (R : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type)
    (sub : List Ty → Region S → Option (WiringDiagram S)) : Type :=
  (K : List Ty) → (r : Region S) → (w : WiringDiagram S) → sub K r ≡ some w →
    (_ : w.Aligned) ×'
      ((kv args : List (Tagged Val)) → (s : State Part) → (e : RunEnd Val Part) →
        kv.length ≡ K.length → args.length ≡ r.inVals.length → R r args s e →
        DiagRun sem asBool w (kv ++ args) s (RunEnd.toDiagram (RunEnd.carried kv e)))

/-- Constructive output-arity witness for a region run family `R`. -/
def OutLenT (R : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type) : Type :=
  (r : Region S) → {args outs : List (Tagged Val)} → {s s' : State Part} →
    R r args s (.inr (outs, s')) → outs.length ≡ r.outVals.length

private def thetaRunToIter {R : List (Tagged Val) → State Part → RunEnd Val Part → Type}
    {g : WiringDiagram S} {n : Nat} {kv : List (Tagged Val)}
    (hok : (v v' : List (Tagged Val)) → (c : Tagged Val) → (b : Bool) → (s s' : State Part) →
      v.length ≡ n → R v s (.inr (c :: v', s')) → asBool c ≡ some b →
      (v'.length ≡ n) × DiagRun sem asBool g (kv ++ v) s (.inr (if b then 0 else 1, kv ++ v', s')))
    (hstop : (v : List (Tagged Val)) → (s : State Part) → v.length ≡ n → R v s (.inl .stop) →
      DiagRun sem asBool g (kv ++ v) s (.inl .stop))
    {v : List (Tagged Val)} {s : State Part} {e : RunEnd Val Part}
    (hrun : ThetaRunT asBool R v s e) (hv : v.length ≡ n) :
    ((outs : List (Tagged Val)) → (s' : State Part) → e ≡ .inr (outs, s') → outs.length ≡ n) ×
      Prelude.Loop (IterRound sem asBool g) (kv ++ v, s) (RunEnd.toDiagram (RunEnd.carried kv e)) :=
  Loop.elim
    (R := fun (p : List (Tagged Val) × State Part) (e : RunEnd Val Part) =>
      p.1.length ≡ n →
      ((outs : List (Tagged Val)) → (s' : State Part) → e ≡ .inr (outs, s') → outs.length ≡ n) ×
        Prelude.Loop (IterRound sem asBool g) (kv ++ p.1, p.2) (RunEnd.toDiagram (RunEnd.carried kv e)))
    (fun _ _ round hv =>
      match round with
      | .stop hb =>
          ⟨fun _ _ eq => (Identity.inlNotInr eq).elim, .exit (.stop (hstop _ _ hv hb))⟩
      | .done hb hc =>
          let ⟨hlen, hg⟩ := hok _ _ _ false _ _ hv hb hc
          ⟨fun _ _ eq =>
              Identity.transport (fun l => l.length ≡ n) (Identity.cong Prod.fst (Identity.inrInject eq)) hlen,
            .exit (.done (k := 0) hg)⟩)
    (fun _ _ _ round ih hv =>
      match round with
      | .again hb hc =>
          let ⟨hlen, hg⟩ := hok _ _ _ true _ _ hv hb hc
          let ⟨hlen', hiter⟩ := ih hlen
          ⟨hlen', .next (.again hg) hiter⟩)
    hrun hv

private def lowerOpDecomp {sub : List Ty → Region S → Option (WiringDiagram S)} {cfg : LowerCfg S}
    {K : List Ty} {ctx live : Ctx Ty} {o : S.Op} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)} {w : WiringDiagram S} {outTys : List Ty}
    (h : lowerNode sub cfg K ctx live (.op o vs es) ≡ some (w, outTys)) :
    (w₀ : WiringDiagram S) ×' (_ : vs.length = (S.inVals o).length) ×'
      (pullWire K ctx (live.refs ++ vs) ≡ some w₀) ×'
      (WiringDiagram.seq w₀ (WiringDiagram.opBox o (K ++ live.tys)) ≡ some w) ×'
      (S.outVals o ≡ outTys) :=
  let ⟨hvs, h1⟩ := thenOfSome (inferInstance : Decidable (vs.length = (S.inVals o).length)) h
  let step1 : (ow₀ : Option (WiringDiagram S)) → pullWire K ctx (live.refs ++ vs) ≡ ow₀ →
      (match ow₀ with
        | none => none
        | some w₀ => match WiringDiagram.seq w₀ (WiringDiagram.opBox o (K ++ live.tys)) with
          | none => none
          | some w' => some (w', S.outVals o)) ≡ some (w, outTys) →
      (w₀ : WiringDiagram S) ×' (_ : vs.length = (S.inVals o).length) ×'
        (pullWire K ctx (live.refs ++ vs) ≡ some w₀) ×'
        (WiringDiagram.seq w₀ (WiringDiagram.opBox o (K ++ live.tys)) ≡ some w) ×'
        (S.outVals o ≡ outTys)
    | none, _, h => (Identity.noneNotSome h).elim
    | some w₀, hw₀, h =>
        let step2 : (os : Option (WiringDiagram S)) →
            WiringDiagram.seq w₀ (WiringDiagram.opBox o (K ++ live.tys)) ≡ os →
            (match os with
              | none => none
              | some w' => some (w', S.outVals o)) ≡ some (w, outTys) →
            (w₀ : WiringDiagram S) ×' (_ : vs.length = (S.inVals o).length) ×'
              (pullWire K ctx (live.refs ++ vs) ≡ some w₀) ×'
              (WiringDiagram.seq w₀ (WiringDiagram.opBox o (K ++ live.tys)) ≡ some w) ×'
              (S.outVals o ≡ outTys)
          | none, _, h0 => (Identity.noneNotSome h0).elim
          | some _, hseq, h0 =>
              let hpair := Identity.someInject h0
              ⟨w₀, hvs, hw₀,
                hseq.trans (Identity.cong some (Identity.cong Prod.fst hpair)),
                Identity.cong Prod.snd hpair⟩
        step2 (WiringDiagram.seq w₀ (WiringDiagram.opBox o (K ++ live.tys))) Identity.refl h
  step1 (pullWire K ctx (live.refs ++ vs)) Identity.refl h1

private def lowerSelectDecomp {sub : List Ty → Region S → Option (WiringDiagram S)} {cfg : LowerCfg S}
    {K : List Ty} {ctx live : Ctx Ty} {outTys' : List Ty} {c : ValRef}
    {ts fs : List ValRef} {w : WiringDiagram S} {outTys : List Ty}
    (h : lowerNode sub cfg K ctx live (.select outTys' c ts fs) ≡ some (w, outTys)) :
    (w₀ wT wF wc : WiringDiagram S) ×'
      (_ : ts.length = outTys'.length ∧ fs.length = outTys'.length) ×'
      (pullWire K ctx (ctx.refs ++ [c]) ≡ some w₀) ×'
      (pullWire K ctx (live.refs ++ ts) ≡ some wT) ×'
      (pullWire K ctx (live.refs ++ fs) ≡ some wF) ×'
      (WiringDiagram.cond cfg.boolTy (K ++ ctx.tys) (K ++ live.tys ++ outTys') wT wF ≡ some wc) ×'
      (WiringDiagram.seq w₀ wc ≡ some w) ×'
      (outTys' ≡ outTys) :=
  let Res := (w₀ wT wF wc : WiringDiagram S) ×'
      (_ : ts.length = outTys'.length ∧ fs.length = outTys'.length) ×'
      (pullWire K ctx (ctx.refs ++ [c]) ≡ some w₀) ×'
      (pullWire K ctx (live.refs ++ ts) ≡ some wT) ×'
      (pullWire K ctx (live.refs ++ fs) ≡ some wF) ×'
      (WiringDiagram.cond cfg.boolTy (K ++ ctx.tys) (K ++ live.tys ++ outTys') wT wF ≡ some wc) ×'
      (WiringDiagram.seq w₀ wc ≡ some w) ×'
      (outTys' ≡ outTys)
  let ⟨hlens, h1⟩ := thenOfSome (inferInstance : Decidable (ts.length = outTys'.length ∧ fs.length = outTys'.length)) h
  let step1 : (ow₀ : Option (WiringDiagram S)) → pullWire K ctx (ctx.refs ++ [c]) ≡ ow₀ →
      (match ow₀ with
        | none => none
        | some w₀ => match pullWire K ctx (live.refs ++ ts) with
          | none => none
          | some wT => match pullWire K ctx (live.refs ++ fs) with
            | none => none
            | some wF => match WiringDiagram.cond cfg.boolTy (K ++ ctx.tys) (K ++ live.tys ++ outTys') wT wF with
              | none => none
              | some wc => match WiringDiagram.seq w₀ wc with
                | none => none
                | some w' => some (w', outTys')) ≡ some (w, outTys) → Res
    | none, _, h => (Identity.noneNotSome h).elim
    | some w₀, hw₀, h =>
      let step2 : (owT : Option (WiringDiagram S)) → pullWire K ctx (live.refs ++ ts) ≡ owT →
          (match owT with
            | none => none
            | some wT => match pullWire K ctx (live.refs ++ fs) with
              | none => none
              | some wF => match WiringDiagram.cond cfg.boolTy (K ++ ctx.tys) (K ++ live.tys ++ outTys') wT wF with
                | none => none
                | some wc => match WiringDiagram.seq w₀ wc with
                  | none => none
                  | some w' => some (w', outTys')) ≡ some (w, outTys) → Res
        | none, _, h => (Identity.noneNotSome h).elim
        | some wT, hwT, h =>
          let step3 : (owF : Option (WiringDiagram S)) → pullWire K ctx (live.refs ++ fs) ≡ owF →
              (match owF with
                | none => none
                | some wF => match WiringDiagram.cond cfg.boolTy (K ++ ctx.tys) (K ++ live.tys ++ outTys') wT wF with
                  | none => none
                  | some wc => match WiringDiagram.seq w₀ wc with
                    | none => none
                    | some w' => some (w', outTys')) ≡ some (w, outTys) → Res
            | none, _, h => (Identity.noneNotSome h).elim
            | some wF, hwF, h =>
              let step4 : (owc : Option (WiringDiagram S)) →
                  WiringDiagram.cond cfg.boolTy (K ++ ctx.tys) (K ++ live.tys ++ outTys') wT wF ≡ owc →
                  (match owc with
                    | none => none
                    | some wc => match WiringDiagram.seq w₀ wc with
                      | none => none
                      | some w' => some (w', outTys')) ≡ some (w, outTys) → Res
                | none, _, h => (Identity.noneNotSome h).elim
                | some wc, hc, h =>
                  let step5 : (os : Option (WiringDiagram S)) → WiringDiagram.seq w₀ wc ≡ os →
                      (match os with
                        | none => none
                        | some w' => some (w', outTys')) ≡ some (w, outTys) → Res
                    | none, _, h => (Identity.noneNotSome h).elim
                    | some _, hseq, h =>
                        let hpair := Identity.someInject h
                        ⟨w₀, wT, wF, wc, hlens, hw₀, hwT, hwF, hc,
                          hseq.trans (Identity.cong some (Identity.cong Prod.fst hpair)),
                          Identity.cong Prod.snd hpair⟩
                  step5 (WiringDiagram.seq w₀ wc) Identity.refl h
              step4 (WiringDiagram.cond cfg.boolTy (K ++ ctx.tys) (K ++ live.tys ++ outTys') wT wF) Identity.refl h
          step3 (pullWire K ctx (live.refs ++ fs)) Identity.refl h
      step2 (pullWire K ctx (live.refs ++ ts)) Identity.refl h
  step1 (pullWire K ctx (ctx.refs ++ [c])) Identity.refl h1

private def lowerGammaDecomp {sub : List Ty → Region S → Option (WiringDiagram S)} {cfg : LowerCfg S}
    {K : List Ty} {ctx live : Ctx Ty} {c : ValRef} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)} {brs : List (Region S)}
    {w : WiringDiagram S} {outTys : List Ty}
    (h : lowerNode sub cfg K ctx live (.gamma c vs es brs) ≡ some (w, outTys)) :
    (brT brF : Region S) ×' (w₀ wT wF wc : WiringDiagram S) ×'
      (_ : vs.length = brT.inVals.length ∧ vs.length = brF.inVals.length ∧ brF.outVals.length = brT.outVals.length) ×'
      (_ : ((nthD wT.outerOut 0 []).drop (K.length + live.length)).length = brT.outVals.length) ×'
      (nth? brs 0 ≡ some brT) ×' (nth? brs 1 ≡ some brF) ×'
      (pullWire K ctx (live.refs ++ vs ++ [c]) ≡ some w₀) ×'
      (sub (K ++ live.tys) brT ≡ some wT) ×' (sub (K ++ live.tys) brF ≡ some wF) ×'
      (WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals)
        (K ++ live.tys ++ (nthD wT.outerOut 0 []).drop (K.length + live.length)) wT wF ≡ some wc) ×'
      (WiringDiagram.seq w₀ wc ≡ some w) ×'
      ((nthD wT.outerOut 0 []).drop (K.length + live.length) ≡ outTys) :=
  let Res := (brT brF : Region S) ×' (w₀ wT wF wc : WiringDiagram S) ×'
      (_ : vs.length = brT.inVals.length ∧ vs.length = brF.inVals.length ∧ brF.outVals.length = brT.outVals.length) ×'
      (_ : ((nthD wT.outerOut 0 []).drop (K.length + live.length)).length = brT.outVals.length) ×'
      (nth? brs 0 ≡ some brT) ×' (nth? brs 1 ≡ some brF) ×'
      (pullWire K ctx (live.refs ++ vs ++ [c]) ≡ some w₀) ×'
      (sub (K ++ live.tys) brT ≡ some wT) ×' (sub (K ++ live.tys) brF ≡ some wF) ×'
      (WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals)
        (K ++ live.tys ++ (nthD wT.outerOut 0 []).drop (K.length + live.length)) wT wF ≡ some wc) ×'
      (WiringDiagram.seq w₀ wc ≡ some w) ×'
      ((nthD wT.outerOut 0 []).drop (K.length + live.length) ≡ outTys)
  let step1 : (obT : Option (Region S)) → nth? brs 0 ≡ obT →
      (match obT with
        | none => none
        | some brT => match nth? brs 1 with
          | none => none
          | some brF =>
              if vs.length = brT.inVals.length ∧ vs.length = brF.inVals.length ∧ brF.outVals.length = brT.outVals.length then
                match pullWire K ctx (live.refs ++ vs ++ [c]) with
                | none => none
                | some w₀ => match sub (K ++ live.tys) brT with
                  | none => none
                  | some wT => match sub (K ++ live.tys) brF with
                    | none => none
                    | some wF =>
                        let ot := (nthD wT.outerOut 0 []).drop (K.length + live.length)
                        if ot.length = brT.outVals.length then
                          match WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals) (K ++ live.tys ++ ot) wT wF with
                          | none => none
                          | some wc => match WiringDiagram.seq w₀ wc with
                            | none => none
                            | some w' => some (w', ot)
                        else none
              else none) ≡ some (w, outTys) → Res
    | none, _, h => (Identity.noneNotSome h).elim
    | some brT, hbT, h =>
      let step2 : (obF : Option (Region S)) → nth? brs 1 ≡ obF →
          (match obF with
            | none => none
            | some brF =>
                if vs.length = brT.inVals.length ∧ vs.length = brF.inVals.length ∧ brF.outVals.length = brT.outVals.length then
                  match pullWire K ctx (live.refs ++ vs ++ [c]) with
                  | none => none
                  | some w₀ => match sub (K ++ live.tys) brT with
                    | none => none
                    | some wT => match sub (K ++ live.tys) brF with
                      | none => none
                      | some wF =>
                          let ot := (nthD wT.outerOut 0 []).drop (K.length + live.length)
                          if ot.length = brT.outVals.length then
                            match WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals) (K ++ live.tys ++ ot) wT wF with
                            | none => none
                            | some wc => match WiringDiagram.seq w₀ wc with
                              | none => none
                              | some w' => some (w', ot)
                          else none
                else none) ≡ some (w, outTys) → Res
        | none, _, h => (Identity.noneNotSome h).elim
        | some brF, hbF, h =>
          let ⟨hlens, h1⟩ := thenOfSome
            (inferInstance : Decidable (vs.length = brT.inVals.length ∧ vs.length = brF.inVals.length ∧ brF.outVals.length = brT.outVals.length)) h
          let step3 : (ow₀ : Option (WiringDiagram S)) → pullWire K ctx (live.refs ++ vs ++ [c]) ≡ ow₀ →
              (match ow₀ with
                | none => none
                | some w₀ => match sub (K ++ live.tys) brT with
                  | none => none
                  | some wT => match sub (K ++ live.tys) brF with
                    | none => none
                    | some wF =>
                        let ot := (nthD wT.outerOut 0 []).drop (K.length + live.length)
                        if ot.length = brT.outVals.length then
                          match WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals) (K ++ live.tys ++ ot) wT wF with
                          | none => none
                          | some wc => match WiringDiagram.seq w₀ wc with
                            | none => none
                            | some w' => some (w', ot)
                        else none) ≡ some (w, outTys) → Res
            | none, _, h => (Identity.noneNotSome h).elim
            | some w₀, hw₀, h =>
              let step4 : (owT : Option (WiringDiagram S)) → sub (K ++ live.tys) brT ≡ owT →
                  (match owT with
                    | none => none
                    | some wT => match sub (K ++ live.tys) brF with
                      | none => none
                      | some wF =>
                          let ot := (nthD wT.outerOut 0 []).drop (K.length + live.length)
                          if ot.length = brT.outVals.length then
                            match WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals) (K ++ live.tys ++ ot) wT wF with
                            | none => none
                            | some wc => match WiringDiagram.seq w₀ wc with
                              | none => none
                              | some w' => some (w', ot)
                          else none) ≡ some (w, outTys) → Res
                | none, _, h => (Identity.noneNotSome h).elim
                | some wT, hwT, h =>
                  let step5 : (owF : Option (WiringDiagram S)) → sub (K ++ live.tys) brF ≡ owF →
                      (match owF with
                        | none => none
                        | some wF =>
                            let ot := (nthD wT.outerOut 0 []).drop (K.length + live.length)
                            if ot.length = brT.outVals.length then
                              match WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals) (K ++ live.tys ++ ot) wT wF with
                              | none => none
                              | some wc => match WiringDiagram.seq w₀ wc with
                                | none => none
                                | some w' => some (w', ot)
                            else none) ≡ some (w, outTys) → Res
                    | none, _, h => (Identity.noneNotSome h).elim
                    | some wF, hwF, h =>
                      let ⟨hout, h2⟩ := thenOfSome
                        (inferInstance : Decidable (((nthD wT.outerOut 0 []).drop (K.length + live.length)).length = brT.outVals.length)) h
                      let ot := (nthD wT.outerOut 0 []).drop (K.length + live.length)
                      let step6 : (owc : Option (WiringDiagram S)) →
                          WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals) (K ++ live.tys ++ ot) wT wF ≡ owc →
                          (match owc with
                            | none => none
                            | some wc => match WiringDiagram.seq w₀ wc with
                              | none => none
                              | some w' => some (w', ot)) ≡ some (w, outTys) → Res
                        | none, _, h => (Identity.noneNotSome h).elim
                        | some wc, hc, h =>
                          let step7 : (os : Option (WiringDiagram S)) → WiringDiagram.seq w₀ wc ≡ os →
                              (match os with
                                | none => none
                                | some w' => some (w', ot)) ≡ some (w, outTys) → Res
                            | none, _, h => (Identity.noneNotSome h).elim
                            | some _, hseq, h =>
                                let hpair := Identity.someInject h
                                ⟨brT, brF, w₀, wT, wF, wc, hlens, hout, hbT, hbF, hw₀, hwT, hwF, hc,
                                  hseq.trans (Identity.cong some (Identity.cong Prod.fst hpair)),
                                  Identity.cong Prod.snd hpair⟩
                          step7 (WiringDiagram.seq w₀ wc) Identity.refl h
                      step6 (WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals) (K ++ live.tys ++ ot) wT wF) Identity.refl h2
                  step5 (sub (K ++ live.tys) brF) Identity.refl h
              step4 (sub (K ++ live.tys) brT) Identity.refl h
          step3 (pullWire K ctx (live.refs ++ vs ++ [c])) Identity.refl h1
      step2 (nth? brs 1) Identity.refl h
  step1 (nth? brs 0) Identity.refl h

private def lowerThetaDecomp {sub : List Ty → Region S → Option (WiringDiagram S)} {cfg : LowerCfg S}
    {K : List Ty} {ctx live : Ctx Ty} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)} {body : Region S}
    {w : WiringDiagram S} {outTys : List Ty}
    (h : lowerNode sub cfg K ctx live (.theta vs es body) ≡ some (w, outTys)) :
    (w₀ wB wBr g l : WiringDiagram S) ×'
      (_ : vs.length = body.inVals.length ∧ body.outVals.length = body.inVals.length + 1) ×'
      (pullWire K ctx (live.refs ++ vs) ≡ some w₀) ×'
      (sub (K ++ live.tys) body ≡ some wB) ×'
      (WiringDiagram.seq wB (flagLast (K.length + live.length) body.inVals.length (K ++ live.tys) body.inVals cfg.boolTy) ≡ some wBr) ×'
      (WiringDiagram.seq wBr (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals)) ≡ some g) ×'
      (WiringDiagram.iterate g ≡ some l) ×'
      (WiringDiagram.seq w₀ l ≡ some w) ×'
      (body.inVals ≡ outTys) :=
  let Res := (w₀ wB wBr g l : WiringDiagram S) ×'
      (_ : vs.length = body.inVals.length ∧ body.outVals.length = body.inVals.length + 1) ×'
      (pullWire K ctx (live.refs ++ vs) ≡ some w₀) ×'
      (sub (K ++ live.tys) body ≡ some wB) ×'
      (WiringDiagram.seq wB (flagLast (K.length + live.length) body.inVals.length (K ++ live.tys) body.inVals cfg.boolTy) ≡ some wBr) ×'
      (WiringDiagram.seq wBr (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals)) ≡ some g) ×'
      (WiringDiagram.iterate g ≡ some l) ×'
      (WiringDiagram.seq w₀ l ≡ some w) ×'
      (body.inVals ≡ outTys)
  let ⟨hlens, h1⟩ := thenOfSome
    (inferInstance : Decidable (vs.length = body.inVals.length ∧ body.outVals.length = body.inVals.length + 1)) h
  let step1 : (ow₀ : Option (WiringDiagram S)) → pullWire K ctx (live.refs ++ vs) ≡ ow₀ →
      (match ow₀ with
        | none => none
        | some w₀ => match sub (K ++ live.tys) body with
          | none => none
          | some wB => match WiringDiagram.seq wB (flagLast (K.length + live.length) body.inVals.length (K ++ live.tys) body.inVals cfg.boolTy) with
            | none => none
            | some wBr => match WiringDiagram.seq wBr (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals)) with
              | none => none
              | some g => match WiringDiagram.iterate g with
                | none => none
                | some l => match WiringDiagram.seq w₀ l with
                  | none => none
                  | some w' => some (w', body.inVals)) ≡ some (w, outTys) → Res
    | none, _, h => (Identity.noneNotSome h).elim
    | some w₀, hw₀, h =>
      let step2 : (owB : Option (WiringDiagram S)) → sub (K ++ live.tys) body ≡ owB →
          (match owB with
            | none => none
            | some wB => match WiringDiagram.seq wB (flagLast (K.length + live.length) body.inVals.length (K ++ live.tys) body.inVals cfg.boolTy) with
              | none => none
              | some wBr => match WiringDiagram.seq wBr (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals)) with
                | none => none
                | some g => match WiringDiagram.iterate g with
                  | none => none
                  | some l => match WiringDiagram.seq w₀ l with
                    | none => none
                    | some w' => some (w', body.inVals)) ≡ some (w, outTys) → Res
        | none, _, h => (Identity.noneNotSome h).elim
        | some wB, hwB, h =>
          let step3 : (owBr : Option (WiringDiagram S)) →
              WiringDiagram.seq wB (flagLast (K.length + live.length) body.inVals.length (K ++ live.tys) body.inVals cfg.boolTy) ≡ owBr →
              (match owBr with
                | none => none
                | some wBr => match WiringDiagram.seq wBr (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals)) with
                  | none => none
                  | some g => match WiringDiagram.iterate g with
                    | none => none
                    | some l => match WiringDiagram.seq w₀ l with
                      | none => none
                      | some w' => some (w', body.inVals)) ≡ some (w, outTys) → Res
            | none, _, h => (Identity.noneNotSome h).elim
            | some wBr, hwBr, h =>
              let step4 : (og : Option (WiringDiagram S)) →
                  WiringDiagram.seq wBr (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals)) ≡ og →
                  (match og with
                    | none => none
                    | some g => match WiringDiagram.iterate g with
                      | none => none
                      | some l => match WiringDiagram.seq w₀ l with
                        | none => none
                        | some w' => some (w', body.inVals)) ≡ some (w, outTys) → Res
                | none, _, h => (Identity.noneNotSome h).elim
                | some g, hg, h =>
                  let step5 : (ol : Option (WiringDiagram S)) → WiringDiagram.iterate g ≡ ol →
                      (match ol with
                        | none => none
                        | some l => match WiringDiagram.seq w₀ l with
                          | none => none
                          | some w' => some (w', body.inVals)) ≡ some (w, outTys) → Res
                    | none, _, h => (Identity.noneNotSome h).elim
                    | some l, hl, h =>
                      let step6 : (os : Option (WiringDiagram S)) → WiringDiagram.seq w₀ l ≡ os →
                          (match os with
                            | none => none
                            | some w' => some (w', body.inVals)) ≡ some (w, outTys) → Res
                        | none, _, h => (Identity.noneNotSome h).elim
                        | some _, hseq, h =>
                            let hpair := Identity.someInject h
                            ⟨w₀, wB, wBr, g, l, hlens, hw₀, hwB, hwBr, hg, hl,
                              hseq.trans (Identity.cong some (Identity.cong Prod.fst hpair)),
                              Identity.cong Prod.snd hpair⟩
                      step6 (WiringDiagram.seq w₀ l) Identity.refl h
                  step5 (WiringDiagram.iterate g) Identity.refl h
              step4 (WiringDiagram.seq wBr (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals))) Identity.refl h
          step3 (WiringDiagram.seq wB (flagLast (K.length + live.length) body.inVals.length (K ++ live.tys) body.inVals cfg.boolTy)) Identity.refl h
      step2 (sub (K ++ live.tys) body) Identity.refl h
  step1 (pullWire K ctx (live.refs ++ vs)) Identity.refl h1

/-- `Type`-valued forward simulation of `Region.lowerNode`. -/
def lowerNodeRun {R : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type}
    {sub : List Ty → Region S → Option (WiringDiagram S)}
    (hsub : LowerSpecT sem asBool R sub) (hlen : OutLenT R) (harity : sem.OutArity)
    {cfg : LowerCfg S} {K : List Ty} {ctx live : Ctx Ty} {n : Node S}
    {w : WiringDiagram S} {outTys : List Ty}
    (h : lowerNode sub cfg K ctx live n ≡ some (w, outTys)) :
    (_ : w.Aligned) ×'
      ((env : Env Val) → {kv cv lv : List (Tagged Val)} → {s : State Part} →
        {e : RunEnd Val Part} →
        kv.length ≡ K.length → mapMOpt env ctx.refs ≡ some cv →
        mapMOpt env live.refs ≡ some lv → NodeRunT sem asBool R env n s e →
        ((outs : List (Tagged Val)) → (s' : State Part) → e ≡ .inr (outs, s') → outs.length ≡ outTys.length) ×
          DiagRun sem asBool w (kv ++ cv) s
            (RunEnd.toDiagram (RunEnd.carried kv (RunEnd.carried lv e)))) :=
  match n, h with
  | .op o vs _, h =>
      let ⟨w₀, hvs, hw₀, hseq, hoEq⟩ := lowerOpDecomp h
      have ha₀ : w₀.Aligned := pullWireAligned hw₀
      have haW : w.Aligned := seqAligned hseq ha₀ (opBoxAligned _ _)
      ⟨haW, fun _ {kv cv lv s _} hk hctx hlv hrun =>
        let hpass := lengthCarried hk hlv
        match hrun with
        | .opOk hargs hstep =>
            let houts := outArityStepOutcome harity hstep
            let h₀ := pullWireRun (sem := sem) (asBool := asBool) hw₀ hk hctx (mapMOptAppend live.refs vs hlv hargs) s
            let h₁ := opBoxRunOk (sem := sem) (asBool := asBool) o (K ++ live.tys) hpass
              ((mapMOptLength vs hargs).trans (identityOfNatEq _ _ hvs)) houts hstep
            let hseqRun := seqRunPass hseq ha₀
              (Identity.transport (fun l => DiagRun sem asBool w₀ (kv ++ cv) s (.inr (0, l, s)))
                (Identity.ofEq (list_append_assoc kv lv _)).symm h₀)
              h₁
            ⟨fun _ _ eq =>
                (Identity.cong List.length (Identity.cong Prod.fst (Identity.inrInject eq))).symm.trans
                  (houts.trans (Identity.cong List.length hoEq)),
              Identity.transport (fun l => DiagRun sem asBool w (kv ++ cv) s (.inr (0, l, _)))
                (Identity.ofEq (list_append_assoc kv lv _)) hseqRun⟩
        | .opStop hargs hstep =>
            let h₀ := pullWireRun (sem := sem) (asBool := asBool) hw₀ hk hctx (mapMOptAppend live.refs vs hlv hargs) s
            let h₁ := opBoxRunStop (sem := sem) (asBool := asBool) o (K ++ live.tys) hpass
              ((mapMOptLength vs hargs).trans (identityOfNatEq _ _ hvs)) hstep
            let hseqRun := seqRunPass hseq ha₀
              (Identity.transport (fun l => DiagRun sem asBool w₀ (kv ++ cv) s (.inr (0, l, s)))
                (Identity.ofEq (list_append_assoc kv lv _)).symm h₀)
              h₁
            ⟨fun _ _ eq => (Identity.inlNotInr eq).elim, hseqRun⟩⟩
  | .select outTys' c ts fs, h =>
      let ⟨w₀, wT, wF, _, hlens, hw₀, hwT, hwF, hc, hseq, hoEq⟩ := lowerSelectDecomp h
      have ha₀ := pullWireAligned hw₀
      have haT := pullWireAligned hwT
      have haF := pullWireAligned hwF
      have haW : w.Aligned := seqAligned hseq ha₀ (condAligned hc haT haF)
      ⟨haW, fun env {kv cv lv s _} hk hctx hlv hrun =>
        match hrun with
        | .select (b := b) (outs := outs) hflag hb houts =>
            let hlenOuts : outs.length ≡ outTys'.length :=
              (mapMOptLength (if b then ts else fs) houts).trans
                (match b with
                | true => identityOfNatEq _ _ hlens.1
                | false => identityOfNatEq _ _ hlens.2)
            let hflag1 : mapMOpt env [c] ≡ some [_] :=
              Identity.cong (fun o => optCons o (some [])) hflag
            let h₀ := pullWireRun (sem := sem) (asBool := asBool) hw₀ hk hctx
              (mapMOptAppend ctx.refs [c] hctx hflag1) s
            let harm : DiagRun sem asBool (if b then wT else wF) (kv ++ cv) s
                (withExit0 (.inr (kv ++ (lv ++ outs), s))) :=
              match b, houts with
              | true, houts =>
                  pullWireRun hwT hk hctx (mapMOptAppend live.refs ts hlv houts) s
              | false, houts =>
                  pullWireRun hwF hk hctx (mapMOptAppend live.refs fs hlv houts) s
            let h₁ := condRun hc haT (lengthCarried hk hctx) hb harm
            let hseqRun := seqRunPass hseq ha₀
              (Identity.transport (fun l => DiagRun sem asBool w₀ (kv ++ cv) s (.inr (0, l, s)))
                (Identity.ofEq (list_append_assoc kv cv [_])).symm h₀)
              h₁
            ⟨fun _ _ eq =>
                (Identity.cong List.length (Identity.cong Prod.fst (Identity.inrInject eq))).symm.trans
                  (hlenOuts.trans (Identity.cong List.length hoEq)),
              hseqRun⟩⟩
  | .gamma c vs _ _, h =>
      let ⟨brT, brF, w₀, wT, wF, _, hlens, hout, hbT, hbF, hw₀, hwT, hwF, hc, hseq, hoEq⟩ :=
        lowerGammaDecomp h
      let ⟨haT, hspecT⟩ := hsub (K ++ live.tys) brT wT hwT
      let ⟨haF, hspecF⟩ := hsub (K ++ live.tys) brF wF hwF
      have ha₀ := pullWireAligned hw₀
      have haW : w.Aligned := seqAligned hseq ha₀ (condAligned hc haT haF)
      ⟨haW, fun env {kv cv lv s e} hk hctx hlv hrun =>
        let hpass := lengthCarried hk hlv
        match hrun with
        | .gamma (b := b) (br := br) (args := args) hflag hb hbr hargs hsubrun =>
            let hargsLen := mapMOptLength vs hargs
            let hflag1 : mapMOpt env [c] ≡ some [_] :=
              Identity.cong (fun o => optCons o (some [])) hflag
            let h₀ := pullWireRun (sem := sem) (asBool := asBool) hw₀ hk hctx
              (mapMOptAppend (live.refs ++ vs) [c] (mapMOptAppend live.refs vs hlv hargs) hflag1) s
            let hbrEq : br ≡ (if b then brT else brF) :=
              match b, hbr with
              | true, hbr => Identity.someInject (hbr.symm.trans hbT)
              | false, hbr => Identity.someInject (hbr.symm.trans hbF)
            let hsubrun' : R (if b then brT else brF) args s e :=
              Identity.transport (fun r' => R r' args s e) hbrEq hsubrun
            let harm : DiagRun sem asBool (if b then wT else wF) ((kv ++ lv) ++ args) s
                (withExit0 (RunEnd.carried (kv ++ lv) e)) :=
              match b, hsubrun' with
              | true, hr => hspecT (kv ++ lv) args s e hpass (hargsLen.trans (identityOfNatEq _ _ hlens.1)) hr
              | false, hr => hspecF (kv ++ lv) args s e hpass (hargsLen.trans (identityOfNatEq _ _ hlens.2.1)) hr
            let hpass' : ((kv ++ lv) ++ args).length ≡ (K ++ live.tys ++ brT.inVals).length :=
              ((lengthAppend (kv ++ lv) args).trans
                (Identity.cong₂ (· + ·) hpass (hargsLen.trans (identityOfNatEq _ _ hlens.1)))).trans
                (lengthAppend (K ++ live.tys) brT.inVals).symm
            let h₁ := condRun hc haT hpass' hb harm
            let hAssocIn : kv ++ (lv ++ args ++ [_]) ≡ ((kv ++ lv) ++ args) ++ [_] :=
              (Identity.ofEq (list_append_assoc kv (lv ++ args) [_])).symm.trans
                (Identity.cong (· ++ [_]) (Identity.ofEq (list_append_assoc kv lv args)).symm)
            let hseqRun := seqRunPass hseq ha₀
              (Identity.transport (fun l => DiagRun sem asBool w₀ (kv ++ cv) s (.inr (0, l, s))) hAssocIn h₀)
              h₁
            let hAssocEnd : withExit0 (RunEnd.carried (kv ++ lv) e) ≡
                RunEnd.toDiagram (RunEnd.carried kv (RunEnd.carried lv e)) :=
              match e with
              | .inl _ => Identity.refl
              | .inr (outs, s') =>
                  Identity.cong (fun l => (Sum.inr (0, l, s') : WiringDiagram.End Val Part))
                    (Identity.ofEq (list_append_assoc kv lv outs))
            ⟨fun _ _ eq =>
                let hr' := Identity.transport (fun e' => R (if b then brT else brF) args s e') eq hsubrun'
                let hl1 := hlen (if b then brT else brF) hr'
                let hl2 : (if b then brT else brF).outVals.length ≡ brT.outVals.length :=
                  match b with
                  | true => Identity.refl
                  | false => identityOfNatEq _ _ hlens.2.2
                hl1.trans (hl2.trans ((identityOfNatEq _ _ hout).symm.trans (Identity.cong List.length hoEq))),
              Identity.transport (fun e' => DiagRun sem asBool w (kv ++ cv) s e') hAssocEnd hseqRun⟩⟩
  | .theta vs _ body, h =>
      let ⟨w₀, wB, _, g, _, hlens, hw₀, hwB, hwBr, hg, hl, hseq, hoEq⟩ := lowerThetaDecomp h
      let ⟨haB, hspecB⟩ := hsub (K ++ live.tys) body wB hwB
      have ha₀ := pullWireAligned hw₀
      have haBr := seqAligned hwBr haB (wireAligned _ _ _)
      have hag := seqAligned hg haBr (branchAligned _ _)
      have hal := iterateAligned hl hag
      have haW : w.Aligned := seqAligned hseq ha₀ hal
      ⟨haW, fun _ {kv cv lv s e} hk hctx hlv hrun =>
        let hpass := lengthCarried hk hlv
        let hklen : (kv ++ lv).length ≡ K.length + live.length :=
          hpass.trans ((lengthAppend K live.tys).trans
            (Identity.cong (K.length + ·) (identityOfNatEq _ _ (length_map_eq Prod.snd live))))
        match hrun with
        | .theta hargs hloop =>
            let hv := (mapMOptLength vs hargs).trans (identityOfNatEq _ _ hlens.1)
            let ⟨hlenOut, hiter⟩ := thetaRunToIter (sem := sem) (asBool := asBool) (g := g)
              (n := body.inVals.length) (kv := kv ++ lv)
              (fun v v' c _ s₁ s₂ hvn hbody hb =>
                let hv' : v'.length ≡ body.inVals.length :=
                  identityOfNatEq _ _ (Nat.succ.inj ((hlen body hbody).toEq.trans hlens.2))
                let hB := hspecB (kv ++ lv) v s₁ (.inr (c :: v', s₂)) hpass hvn hbody
                let hrot := flagLastRun (sem := sem) (asBool := asBool)
                  (carried := K ++ live.tys) (state := body.inVals) (boolTy := cfg.boolTy)
                  (c := c) hklen hv' s₂
                let hBr := seqRunPass hwBr haB hB hrot
                let hpass' : ((kv ++ lv) ++ v').length ≡ (K ++ live.tys ++ body.inVals).length :=
                  ((lengthAppend (kv ++ lv) v').trans (Identity.cong₂ (· + ·) hpass hv')).trans
                    (lengthAppend (K ++ live.tys) body.inVals).symm
                let hbranch := branchRun (sem := sem) (asBool := asBool)
                  cfg.boolTy (K ++ live.tys ++ body.inVals) s₂ hpass' hb
                ⟨hv', seqRunPass hg haBr hBr hbranch⟩)
              (fun v s₁ hvn hbody =>
                let hB := hspecB (kv ++ lv) v s₁ (.inl .stop) hpass hvn hbody
                seqRunStop hg haBr (seqRunStop hwBr haB hB))
              hloop hv
            let hloopRun := iterateRun hl hiter
            let h₀ := pullWireRun (sem := sem) (asBool := asBool) hw₀ hk hctx
              (mapMOptAppend live.refs vs hlv hargs) s
            let hseqRun := seqRunPass hseq ha₀
              (Identity.transport (fun l => DiagRun sem asBool w₀ (kv ++ cv) s (.inr (0, l, s)))
                (Identity.ofEq (list_append_assoc kv lv _)).symm h₀)
              hloopRun
            let hAssocEnd : RunEnd.toDiagram (RunEnd.carried (kv ++ lv) e) ≡
                RunEnd.toDiagram (RunEnd.carried kv (RunEnd.carried lv e)) :=
              match e with
              | .inl _ => Identity.refl
              | .inr (outs, s') =>
                  Identity.cong (fun l => (Sum.inr (0, l, s') : WiringDiagram.End Val Part))
                    (Identity.ofEq (list_append_assoc kv lv outs))
            ⟨fun outs s' eq => (hlenOut outs s' eq).trans (Identity.cong List.length hoEq),
              Identity.transport (fun e' => DiagRun sem asBool w (kv ++ cv) s e') hAssocEnd hseqRun⟩⟩

private def lowerNodesConsDecomp {sub : List Ty → Region S → Option (WiringDiagram S)} {cfg : LowerCfg S}
    {K : List Ty} {r : Region S} {final : List ValRef} {ctx : Ctx Ty}
    {u : NodeId} {us : List NodeId} {w : WiringDiagram S}
    (h : lowerNodes sub cfg K r final ctx (u :: us) ≡ some w) :
    (nd : Node S) ×' (w₁ w₂ : WiringDiagram S) ×' (outTys : List Ty) ×'
      (nth? r.nodes u ≡ some nd) ×'
      (lowerNode sub cfg K ctx (ctx.liveAt u (r.neededAfter us final)) nd ≡ some (w₁, outTys)) ×'
      (lowerNodes sub cfg K r final (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys) us ≡ some w₂) ×'
      (WiringDiagram.seq w₁ w₂ ≡ some w) :=
  let Res := (nd : Node S) ×' (w₁ w₂ : WiringDiagram S) ×' (outTys : List Ty) ×'
      (nth? r.nodes u ≡ some nd) ×'
      (lowerNode sub cfg K ctx (ctx.liveAt u (r.neededAfter us final)) nd ≡ some (w₁, outTys)) ×'
      (lowerNodes sub cfg K r final (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys) us ≡ some w₂) ×'
      (WiringDiagram.seq w₁ w₂ ≡ some w)
  let step1 : (ond : Option (Node S)) → nth? r.nodes u ≡ ond →
      (match ond with
        | none => none
        | some nd => match lowerNode sub cfg K ctx (ctx.liveAt u (r.neededAfter us final)) nd with
          | none => none
          | some (w₁, outTys) =>
              match lowerNodes sub cfg K r final
                  (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys) us with
              | none => none
              | some w₂ => WiringDiagram.seq w₁ w₂) ≡ some w → Res
    | none, _, h => (Identity.noneNotSome h).elim
    | some nd, hnd, h =>
      let step2 : (on₁ : Option (WiringDiagram S × List Ty)) →
          lowerNode sub cfg K ctx (ctx.liveAt u (r.neededAfter us final)) nd ≡ on₁ →
          (match on₁ with
            | none => none
            | some (w₁, outTys) =>
                match lowerNodes sub cfg K r final
                    (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys) us with
                | none => none
                | some w₂ => WiringDiagram.seq w₁ w₂) ≡ some w → Res
        | none, _, h => (Identity.noneNotSome h).elim
        | some (w₁, outTys), hw₁, h =>
          let step3 : (on₂ : Option (WiringDiagram S)) →
              lowerNodes sub cfg K r final
                (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys) us ≡ on₂ →
              (match on₂ with
                | none => none
                | some w₂ => WiringDiagram.seq w₁ w₂) ≡ some w → Res
            | none, _, h => (Identity.noneNotSome h).elim
            | some w₂, hw₂, hseq => ⟨nd, w₁, w₂, outTys, hnd, hw₁, hw₂, hseq⟩
          step3 (lowerNodes sub cfg K r final
            (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys) us) Identity.refl h
      step2 (lowerNode sub cfg K ctx (ctx.liveAt u (r.neededAfter us final)) nd) Identity.refl h
  step1 (nth? r.nodes u) Identity.refl h

/-- `Type`-valued forward simulation of `Region.lowerNodes`. -/
def lowerNodesRun {R : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type}
    {sub : List Ty → Region S → Option (WiringDiagram S)}
    (hsub : LowerSpecT sem asBool R sub) (hlen : OutLenT R) (harity : sem.OutArity)
    {cfg : LowerCfg S} {K : List Ty} {r : Region S} {final : List ValRef} :
    (us : List NodeId) → {ctx : Ctx Ty} → {w : WiringDiagram S} →
    lowerNodes sub cfg K r final ctx us ≡ some w →
    (_ : w.Aligned) ×'
      ((env : Env Val) → {kv cv : List (Tagged Val)} → {s : State Part} →
        kv.length ≡ K.length → mapMOpt env ctx.refs ≡ some cv →
        ((∀ {env' : Env Val} {s' : State Part} {fv : List (Tagged Val)},
          NodesRunT sem asBool R r us env s (.inr (env', s')) → mapMOpt env' final ≡ some fv →
          DiagRun sem asBool w (kv ++ cv) s (.inr (0, kv ++ fv, s'))) ×
         (NodesRunT sem asBool R r us env s (.inl .stop) →
          DiagRun sem asBool w (kv ++ cv) s (.inl .stop))))
  | [], _, _, h =>
      ⟨pullWireAligned h, fun _ {_ _ s} hk hctx =>
        ⟨fun hrun hfv =>
          match hrun with
          | .nil => pullWireRun h hk hctx hfv s,
         fun hrun => nomatch hrun⟩⟩
  | u :: us, ctx, _, h =>
      let ⟨nd, _, _, outTys, hnd, hw₁, hw₂, hseq⟩ := lowerNodesConsDecomp h
      let ⟨ha₁, hspec₁⟩ := lowerNodeRun hsub hlen harity hw₁
      let ⟨ha₂, hspec₂⟩ := lowerNodesRun hsub hlen harity us hw₂
      ⟨seqAligned hseq ha₁ ha₂, fun env {_ _ s} hk hctx =>
        let ⟨lv, hlv⟩ := mapMOptLiveAt hctx u (r.neededAfter us final)
        let hctx' : ∀ {outs : List (Tagged Val)}, outs.length ≡ outTys.length →
            mapMOpt (env.bind u outs) (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys).refs ≡
              some (lv ++ outs) := fun houts =>
          Identity.transport
            (fun refs => mapMOpt (env.bind u _) refs ≡ some (lv ++ _))
            (mapAppend Prod.fst (ctx.liveAt u (r.neededAfter us final)) (Ctx.ofOuts u outTys)).symm
            (mapMOptAppend _ _ (mapMOptLiveAtBind _ hlv) (mapMOptOfOuts env u houts))
        ⟨fun hrun hfv =>
          match hrun with
          | .cons hn' hnode hrest =>
              let hndEq : _ ≡ nd := Identity.someInject (hn'.symm.trans hnd)
              let hnode' := Identity.transport (fun m => NodeRunT sem asBool R env m s _) hndEq hnode
              let ⟨houts, h₁⟩ := hspec₁ env hk hctx hlv hnode'
              let h₂ := (hspec₂ (env.bind u _) hk (hctx' (houts _ _ Identity.refl))).1 hrest hfv
              seqRunPass hseq ha₁ h₁ h₂,
         fun hrun =>
          match hrun with
          | .cons hn' hnode hrest =>
              let hndEq : _ ≡ nd := Identity.someInject (hn'.symm.trans hnd)
              let hnode' := Identity.transport (fun m => NodeRunT sem asBool R env m s _) hndEq hnode
              let ⟨houts, h₁⟩ := hspec₁ env hk hctx hlv hnode'
              let h₂ := (hspec₂ (env.bind u _) hk (hctx' (houts _ _ Identity.refl))).2 hrest
              seqRunPass hseq ha₁ h₁ h₂
          | .stop hn' hnode =>
              let hndEq : _ ≡ nd := Identity.someInject (hn'.symm.trans hnd)
              let hnode' := Identity.transport (fun m => NodeRunT sem asBool R env m s _) hndEq hnode
              let ⟨_, h₁⟩ := hspec₁ env hk hctx hlv hnode'
              seqRunStop hseq ha₁ h₁⟩⟩

/-- `Type`-valued forward simulation of `Region.lowerRegion` by recursion on `fuel`. -/
def lowerRegionSpec (harity : sem.OutArity) (cfg : LowerCfg S) :
    (fuel d : Nat) →
      LowerSpecT sem asBool (RunAtT sem asBool cfg.pick d) (lowerRegion cfg fuel)
  | 0, _, _, _, _, h => (Identity.noneNotSome h).elim
  | fuel + 1, 0, _, r, _, h =>
      let ⟨ha, _⟩ := lowerNodesRun (lowerRegionSpec harity cfg fuel 0) (outLenRunAt 0) harity (cfg.pick r) h
      ⟨ha, fun _ _ _ _ _ _ hrun => hrun.elim⟩
  | fuel + 1, d + 1, _, r, _, h =>
      let ⟨ha, hspec⟩ := lowerNodesRun (lowerRegionSpec harity cfg fuel d) (outLenRunAt d) harity (cfg.pick r) h
      ⟨ha, fun _ args _ _ hk hargs hrun =>
        let ⟨hok, hstop⟩ := hspec (Env.ofArgs args) hk (mapMOptOfArgs hargs)
        match hrun with
        | .ok hnodes hout => hok hnodes hout
        | .stop hnodes => hstop hnodes⟩

/-- Top-level `Type`-valued Layer 1 → Layer 2 run simulation at `K = []`. -/
def lowerRegionRun (harity : sem.OutArity) {cfg : LowerCfg S} {fuel : Nat} {r : Region S}
    {w : WiringDiagram S} (h : lowerRegion cfg fuel [] r ≡ some w)
    {args : List (Tagged Val)} {s : State Part} {e : RunEnd Val Part}
    (hargs : args.length ≡ r.inVals.length)
    (hrun : RunT sem asBool cfg.pick r args s e) :
    DiagRun sem asBool w args s (RunEnd.toDiagram e) :=
  Identity.transport (fun e' => DiagRun sem asBool w args s (RunEnd.toDiagram e'))
    (RunEnd.carriedNil e)
    ((lowerRegionSpec harity cfg fuel hrun.1 [] r w h).2 [] args s e Identity.refl hargs hrun.2)

end LowerSim

/-! ### Executable witness-producing Layer 1 interpreter -/

section Runner

/-- Execute a `theta` loop for up to `loopSteps` rounds, returning a `ThetaRunT` witness. -/
def runThetaT (asBool : Tagged Val → Option Bool)
    {Body : List (Tagged Val) → State Part → RunEnd Val Part → Type}
    (runBody : (v : List (Tagged Val)) → (s : State Part) →
      Option ((e : RunEnd Val Part) × Body v s e)) :
    Nat → (v : List (Tagged Val)) → (s : State Part) →
      Option ((e : RunEnd Val Part) × ThetaRunT asBool Body v s e)
  | 0, _, _ => none
  | steps + 1, v, s =>
      match runBody v s with
      | none => none
      | some ⟨.inl .stop, hb⟩ => some ⟨.inl .stop, .exit (.stop hb)⟩
      | some ⟨.inl .fault, _⟩ => none
      | some ⟨.inr ([], _), _⟩ => none
      | some ⟨.inr (c :: v', s'), hb⟩ =>
          match hc : asBool c with
          | none => none
          | some false => some ⟨.inr (v', s'), .exit (.done hb (Identity.ofEq hc))⟩
          | some true =>
              match runThetaT asBool runBody steps v' s' with
              | none => none
              | some ⟨e, rest⟩ => some ⟨e, .next (.again hb (Identity.ofEq hc)) rest⟩

/-- Execute one RVSDG node, returning a `NodeRunT` witness. -/
def runNodeT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    {sub : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type}
    (runSub : (r : Region S) → (v : List (Tagged Val)) → (s : State Part) →
      Option ((e : RunEnd Val Part) × sub r v s e))
    (loopSteps : Nat) (env : Env Val) (s : State Part) :
    (n : Node S) → Option ((e : RunEnd Val Part) × NodeRunT sem asBool sub env n s e)
  | .op o vs _ =>
      match ha : mapMOpt env vs with
      | none => none
      | some args =>
          match hs : sem.stepOutcome o args s with
          | .ok (outs, s') => some ⟨.inr (outs, s'), .opOk (Identity.ofEq ha) (Identity.ofEq hs)⟩
          | .stop => some ⟨.inl .stop, .opStop (Identity.ofEq ha) (Identity.ofEq hs)⟩
          | .fault => none
  | .select _ c ts fs =>
      match hf : env c with
      | none => none
      | some flag =>
          match hb : asBool flag with
          | none => none
          | some b =>
              match ho : mapMOpt env (if b then ts else fs) with
              | none => none
              | some outs =>
                  some ⟨.inr (outs, s), .select (Identity.ofEq hf) (Identity.ofEq hb) (Identity.ofEq ho)⟩
  | .gamma c vs _ brs =>
      match hf : env c with
      | none => none
      | some flag =>
          match hb : asBool flag with
          | none => none
          | some b =>
              match hbr : nth? brs (if b then 0 else 1) with
              | none => none
              | some br =>
                  match ha : mapMOpt env vs with
                  | none => none
                  | some args =>
                      match runSub br args s with
                      | none => none
                      | some ⟨e, hsub⟩ =>
                          some ⟨e, .gamma (Identity.ofEq hf) (Identity.ofEq hb)
                            (Identity.ofEq hbr) (Identity.ofEq ha) hsub⟩
  | .theta vs _ body =>
      match ha : mapMOpt env vs with
      | none => none
      | some args =>
          match runThetaT asBool (runSub body) loopSteps args s with
          | none => none
          | some ⟨e, hloop⟩ => some ⟨e, .theta (Identity.ofEq ha) hloop⟩

/-- Execute a scheduled list of nodes, returning a `NodesRunT` witness. -/
def runNodesT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    {sub : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type}
    (runSub : (r : Region S) → (v : List (Tagged Val)) → (s : State Part) →
      Option ((e : RunEnd Val Part) × sub r v s e))
    (loopSteps : Nat) (r : Region S) :
    (us : List NodeId) → (env : Env Val) → (s : State Part) →
      Option ((e : Halt ⊕ (Env Val × State Part)) × NodesRunT sem asBool sub r us env s e)
  | [], env, s => some ⟨.inr (env, s), .nil⟩
  | u :: us, env, s =>
      match hn : nth? r.nodes u with
      | none => none
      | some nd =>
          match runNodeT sem asBool runSub loopSteps env s nd with
          | none => none
          | some ⟨.inl .stop, hnd⟩ => some ⟨.inl .stop, .stop (Identity.ofEq hn) hnd⟩
          | some ⟨.inl .fault, _⟩ => none
          | some ⟨.inr (outs, s₁), hnd⟩ =>
              match runNodesT sem asBool runSub loopSteps r us (env.bind u outs) s₁ with
              | none => none
              | some ⟨e, rest⟩ => some ⟨e, .cons (Identity.ofEq hn) hnd rest⟩

/-- Execute a region to nesting depth `d`, returning a `RunAtT` witness. -/
def runnerAtT (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (pick : Region S → List NodeId) (loopSteps : Nat) :
    (d : Nat) → (r : Region S) → (args : List (Tagged Val)) → (s : State Part) →
      Option ((e : RunEnd Val Part) × RunAtT sem asBool pick d r args s e)
  | 0, _, _, _ => none
  | d + 1, r, args, s =>
      match runNodesT sem asBool (runnerAtT sem asBool pick loopSteps d) loopSteps r
          (pick r) (Env.ofArgs args) s with
      | none => none
      | some ⟨.inl .stop, hnodes⟩ => some ⟨.inl .stop, .stop hnodes⟩
      | some ⟨.inl .fault, _⟩ => none
      | some ⟨.inr (env', s'), hnodes⟩ =>
          match ho : mapMOpt env' r.outVals with
          | none => none
          | some outs => some ⟨.inr (outs, s'), .ok hnodes (Identity.ofEq ho)⟩

end Runner

/-! ### Bridges to `Prop` sequential runs and `Free` computations -/

section Bridges

private def envEndToOutcome : Halt ⊕ (Env Val × State Part) → Outcome (Env Val × State Part)
  | .inl .stop => .stop
  | .inl .fault => .fault
  | .inr p => .ok p

omit [DecidableEq Eff] in
/-- Projection from `ThetaRunT` (`Prelude.Loop`) to `Prop` `ThetaRun`. -/
theorem thetaRunT_to_thetaRun {asBool : Tagged Val → Option Bool}
    {BodyT : List (Tagged Val) → State Part → RunEnd Val Part → Type}
    {BodyP : StepRel Val Part}
    (hBody : ∀ v s e, BodyT v s e → BodyP v s (RunEnd.toOutcome e))
    {v : List (Tagged Val)} {s : State Part} {e : RunEnd Val Part}
    (h : ThetaRunT asBool BodyT v s e) :
    ThetaRun asBool BodyP v s (RunEnd.toOutcome e) :=
  let rec go : ∀ {p : List (Tagged Val) × State Part} {e' : RunEnd Val Part},
      Prelude.Loop (ThetaRound asBool BodyT) p e' →
      ThetaRun asBool BodyP p.1 p.2 (RunEnd.toOutcome e')
    | _, _, .exit (.stop hb) => .stop (hBody _ _ _ hb)
    | _, _, .exit (.done hb hc) => .done (hBody _ _ _ hb) hc.toEq
    | _, _, .next (.again hb hc) rest => .again (hBody _ _ _ hb) hc.toEq (go rest)
  go h

/-- Projection from `NodeRunT` to `Prop` `Region.NodeRun`. -/
theorem nodeRunT_to_nodeRun {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {subT : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type}
    {subP : Region S → StepRel Val Part}
    (hSub : ∀ r v s e, subT r v s e → subP r v s (RunEnd.toOutcome e))
    {env : Env Val} {n : Node S} {s : State Part} {e : RunEnd Val Part}
    (h : NodeRunT sem asBool subT env n s e) :
    NodeRun sem asBool subP env n s (RunEnd.toOutcome e) := by
  cases h with
  | opOk ha hs =>
    exact .op ((mapMEqMapMOpt env _).trans ha).toEq ((sem.stepGlobal_eq_some_iff _ _ _ _).mpr hs.toEq)
  | opStop ha hs =>
    exact .opStop ((mapMEqMapMOpt env _).trans ha).toEq hs.toEq
  | select hf hb ho =>
    exact .select hf.toEq hb.toEq ((mapMEqMapMOpt env _).trans ho).toEq
  | gamma hf hb hbr ha hsub =>
    exact .gamma hf.toEq hb.toEq (by rw [← nth?_eq_getElem?]; exact hbr.toEq)
      ((mapMEqMapMOpt env _).trans ha).toEq (hSub _ _ _ _ hsub)
  | theta ha hloop =>
    exact .theta ((mapMEqMapMOpt env _).trans ha).toEq (thetaRunT_to_thetaRun (hSub _) hloop)

/-- Projection from `NodesRunT` to `Prop` `Region.NodesRun`. -/
theorem nodesRunT_to_nodesRun {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {subT : Region S → List (Tagged Val) → State Part → RunEnd Val Part → Type}
    {subP : Region S → StepRel Val Part}
    (hSub : ∀ r v s e, subT r v s e → subP r v s (RunEnd.toOutcome e))
    {r : Region S} {us : List NodeId} {env : Env Val} {s : State Part}
    {e : Halt ⊕ (Env Val × State Part)}
    (h : NodesRunT sem asBool subT r us env s e) :
    NodesRun sem asBool subP r us env s (envEndToOutcome e) := by
  induction h with
  | nil => exact .nil
  | cons hn hnd _ ih =>
    exact .cons (by rw [← nth?_eq_getElem?]; exact hn.toEq) (nodeRunT_to_nodeRun hSub hnd) ih
  | stop hn hnd =>
    exact .stop (by rw [← nth?_eq_getElem?]; exact hn.toEq) (nodeRunT_to_nodeRun hSub hnd)

/-- Projection from `RunAtT` to `Prop` `Region.RunSeqAt`. -/
theorem runAtT_to_runSeqAt {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {pick : Region S → List NodeId} :
    ∀ {d : Nat} {r : Region S} {args : List (Tagged Val)} {s : State Part} {e : RunEnd Val Part},
      RunAtT sem asBool pick d r args s e →
      RunSeqAt sem asBool pick d r args s (RunEnd.toOutcome e)
  | 0, _, _, _, _, h => h.elim
  | _ + 1, _, _, _, _, .ok hnodes hout =>
      ⟨_, nodesRunT_to_nodesRun (fun _ _ _ _ hr => runAtT_to_runSeqAt hr) hnodes,
        ((mapMEqMapMOpt _ _).trans hout).toEq⟩
  | _ + 1, _, _, _, _, .stop hnodes =>
      nodesRunT_to_nodesRun (fun _ _ _ _ hr => runAtT_to_runSeqAt hr) hnodes

/-- Projection from `RunT` to `Prop` `Region.RunSeq`. -/
theorem runT_to_runSeq {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {pick : Region S → List NodeId} {r : Region S} {args : List (Tagged Val)} {s : State Part}
    {e : RunEnd Val Part} (h : RunT sem asBool pick r args s e) :
    RunSeq sem asBool pick r args s (RunEnd.toOutcome e) :=
  ⟨h.1, runAtT_to_runSeqAt h.2⟩

/-- Option continuation helper for `Free` computations returning `Option`. -/
def optFree {C : Container.{0, 0}} {α β : Type} (o : Option α) (k : α → Free C (Option β)) :
    Free C (Option β) :=
  match o with
  | none => .pure none
  | some a => k a

/-- `Free`-tree evaluation of a scheduled list of straight-line (`op` and `select`) nodes. -/
def evalNodesFree (asBool : Tagged Val → Option Bool) (r : Region S) :
    List NodeId → Env Val → Free (S.container Val) (Option (Env Val))
  | [], env => .pure (some env)
  | u :: us, env =>
      optFree (nth? r.nodes u) fun nd =>
        match nd with
        | .op o vs _ =>
            optFree (mapMOpt env vs) fun args =>
              .request (o, args) fun outs => evalNodesFree asBool r us (env.bind u outs)
        | .select _ c ts fs =>
            optFree (env c) fun flag =>
              optFree (asBool flag) fun b =>
                optFree (mapMOpt env (if b then ts else fs)) fun outs =>
                  evalNodesFree asBool r us (env.bind u outs)
        | .gamma _ _ _ _ => .pure none
        | .theta _ _ _ => .pure none

/-- `Free`-tree evaluation of a straight-line (`op` and `select`) region along schedule `sched`. -/
def evalRegionFree (asBool : Tagged Val → Option Bool) (r : Region S) (sched : List NodeId)
    (args : List (Tagged Val)) : Free (S.container Val) (Option (List (Tagged Val))) :=
  (evalNodesFree asBool r sched (Env.ofArgs args)).map fun oenv =>
    oenv.bind (fun env => mapMOpt env r.outVals)

private def thetaEmpty {asBool : Tagged Val → Option Bool} {v : List (Tagged Val)} {s : State Part}
    {e : RunEnd Val Part} :
    ThetaRunT asBool (fun _ _ _ => Empty) v s e → Empty :=
  Loop.elim (R := fun _ _ => Empty)
    (fun _ _ round =>
      match round with
      | .stop h => h
      | .done h _ => h)
    (fun _ _ _ round _ =>
      match round with
      | .again h _ => h)

private def evalNodesEnd :
    Halt ⊕ (Env Val × State Part) → Halt ⊕ (Option (Env Val) × State Part)
  | .inl h => .inl h
  | .inr (env, s) => .inr (some env, s)

/-- Expected machine result of `evalRegionFree` for a `RunEnd`. -/
def evalRegionEnd :
    RunEnd Val Part → Halt ⊕ (Option (List (Tagged Val)) × State Part)
  | .inl h => .inl h
  | .inr (outs, s) => .inr (some outs, s)

private def machineRunStep {C : Container.{0, 0}} {R Halt α : Type} (m : Machine C R Halt)
    {a : C.Shape} (next : C.Pos a → Free C α) (r : R)
    {res : Halt ⊕ (C.Pos a × R)} (h : m (a, r) ≡ res) :
    m.run (.request a next) r ≡ (Free.resume next res).run m :=
  Identity.cong (fun o => (Free.resume next o).run m) h

/-- Constructive bridge from depth-0 `NodesRunT` to `sem.machine.run (evalNodesFree ...)`. -/
def nodesRunAt0ToFree {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} :
    {us : List NodeId} → {env : Env Val} → {s : State Part} →
    {e : Halt ⊕ (Env Val × State Part)} →
    NodesRunT sem asBool (fun _ _ _ _ => Empty) r us env s e →
    sem.machine.run (evalNodesFree asBool r us env) s ≡ evalNodesEnd e
  | [], _, _, _, .nil => Identity.refl
  | u :: us, env, s, _, .cons hn hnd rest =>
      let ih := nodesRunAt0ToFree rest
      let kNd : Node S → Free (S.container Val) (Option (Env Val)) := fun nd =>
        match nd with
        | .op o vs _ =>
            optFree (mapMOpt env vs) fun args =>
              .request (o, args) fun outs => evalNodesFree asBool r us (env.bind u outs)
        | .select _ c ts fs =>
            optFree (env c) fun flag =>
              optFree (asBool flag) fun b =>
                optFree (mapMOpt env (if b then ts else fs)) fun outs =>
                  evalNodesFree asBool r us (env.bind u outs)
        | .gamma _ _ _ _ => .pure none
        | .theta _ _ _ => .pure none
      (Identity.cong (fun o => sem.machine.run (optFree o kNd) s) hn).trans <|
        match hnd, ih with
        | .opOk (o := o) (args := args) hargs hstep, ih =>
            (Identity.cong
              (fun oa => sem.machine.run (optFree oa fun args =>
                .request (o, args) fun outs => evalNodesFree asBool r us (env.bind u outs)) s)
              hargs).trans <|
              (machineRunStep sem.machine (a := (o, args))
                (fun outs => evalNodesFree asBool r us (env.bind u outs)) s
                (Identity.cong Outcome.sumIso.to hstep)).trans ih
        | .select (ts := ts) (fs := fs) hflag hb houts, ih =>
            let selBranch (b' : Bool) : List ValRef := if b' then ts else fs
            (Identity.cong
              (fun of => sem.machine.run (optFree of fun flag =>
                optFree (asBool flag) fun b' =>
                  optFree (mapMOpt env (selBranch b')) fun outs =>
                    evalNodesFree asBool r us (env.bind u outs)) s)
              hflag).trans <|
              (Identity.cong
                (fun ob => sem.machine.run (optFree ob fun b' =>
                  optFree (mapMOpt env (selBranch b')) fun outs =>
                    evalNodesFree asBool r us (env.bind u outs)) s)
                hb).trans <|
                (Identity.cong
                  (fun oo => sem.machine.run (optFree oo fun outs =>
                    evalNodesFree asBool r us (env.bind u outs)) s)
                  houts).trans ih
        | .gamma _ _ _ _ hsub, _ => hsub.elim
        | .theta _ hloop, _ => (thetaEmpty hloop).elim
  | u :: us, env, s, _, .stop hn hnd =>
      let kNd : Node S → Free (S.container Val) (Option (Env Val)) := fun nd =>
        match nd with
        | .op o vs _ =>
            optFree (mapMOpt env vs) fun args =>
              .request (o, args) fun outs => evalNodesFree asBool r us (env.bind u outs)
        | .select _ c ts fs =>
            optFree (env c) fun flag =>
              optFree (asBool flag) fun b =>
                optFree (mapMOpt env (if b then ts else fs)) fun outs =>
                  evalNodesFree asBool r us (env.bind u outs)
        | .gamma _ _ _ _ => .pure none
        | .theta _ _ _ => .pure none
      (Identity.cong (fun o => sem.machine.run (optFree o kNd) s) hn).trans <|
        match hnd with
        | .opStop (o := o) hargs hstep =>
            (Identity.cong
              (fun oa => sem.machine.run (optFree oa fun args =>
                .request (o, args) fun outs => evalNodesFree asBool r us (env.bind u outs)) s)
              hargs).trans <|
              machineRunStep sem.machine (a := (o, _))
                (fun outs => evalNodesFree asBool r us (env.bind u outs)) s
                (Identity.cong Outcome.sumIso.to hstep)
        | .gamma _ _ _ _ hsub => hsub.elim
        | .theta _ hloop => (thetaEmpty hloop).elim

/-- Constructive bridge from a depth-1 `RunAtT` witness to `sem.machine.run (evalRegionFree ...)`. -/
def runAt1ToFree {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {pick : Region S → List NodeId} {r : Region S} {args : List (Tagged Val)} {s : State Part}
    {e : RunEnd Val Part} (h : RunAtT sem asBool pick 1 r args s e) :
    sem.machine.run (evalRegionFree asBool r (pick r) args) s ≡ evalRegionEnd e :=
  let postFree : Option (Env Val) → Free (S.container Val) (Option (List (Tagged Val))) :=
    fun oenv => .pure (oenv.bind (fun env => mapMOpt env r.outVals))
  match h with
  | .ok hnodes hout =>
      (sem.machine.runBind postFree (evalNodesFree asBool r (pick r) (Env.ofArgs args)) s).trans <|
        (Identity.cong (sem.machine.resume postFree) (nodesRunAt0ToFree hnodes)).trans <|
          Identity.cong (fun ov => (Sum.inr (ov, _) : Halt ⊕ (Option (List (Tagged Val)) × State Part))) hout
  | .stop hnodes =>
      (sem.machine.runBind postFree (evalNodesFree asBool r (pick r) (Env.ofArgs args)) s).trans <|
        Identity.cong (sem.machine.resume postFree) (nodesRunAt0ToFree hnodes)

end Bridges

end Region

end Sonatina
