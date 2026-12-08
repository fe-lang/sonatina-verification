import Sonatina.Proceduralize

/-!
# Direct Layer 2 Certification (`WiringDiagram.certifyPure`) and Observation N2 Obstruction

Certifies arbitrary acyclic pure Layer 2 `WiringDiagram S` realizations directly against a
Layer 1 `Region S` — supporting:
- **Operator sharing (`∇`) on different operands** (Lawrence Fig. 5.2(a), Fig. 5.6),
- **Multi-case `Para_×` bypass tags / stored continuations** (Lawrence Fig. 5.7 `Para_×`),
- **Explicit register `MOV` boxes** (Lawrence Fig. 5.7(c)),
- **Speculative reuse sharing** (Lawrence Fig. 5.7(b), under `TotalPure ∧ BoolSem`),
- **Non-speculative duplication / tail sharing** (Lawrence Fig. 5.7(a), without `TotalPure`).

Also establishes `NOTES.md` Observation N2 as a kernel-checked theorem
(`untagged_four_op_obstruction`): with untagged 1-case bypasses and no later tests, no 4-op
wiring diagram of Figure 5.7 can execute only `{A, X}` on `T`, `{B, X}` on `FT`, and
`{A, Y}` on `FF`.
-/

set_option autoImplicit false

namespace Sonatina

namespace WiringDiagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-! ### 1. Constructive direct Layer 2 symbolic verifier (axiom-free) -/

/-- Constructive **must-demand (anticipation)** check (axiom-free): returns `true` when node `u`
is guaranteed to be demanded on every non-strict execution agreeing with `env` — either directly
(`r.isNodeDemanded env u`) or by splitting on an already-demanded untested `.select` node whose
true and false arms both demand `u` (e.g., `h(x)` in Lawrence Figure 5.6). -/
def isMustDemanded (r : Region S) : Nat → List (NodeId × Bool) → NodeId → Bool
  | fuel, env, u =>
      if r.isNodeDemanded env u then true
      else
        match fuel with
        | 0 => false
        | fuel' + 1 =>
            (List.range r.nodes.length).any fun sel =>
              match nth? r.nodes sel with
              | none => false
              | some nd =>
                  match nd with
                  | .select _ _ _ _ =>
                      match assocLookup sel env with
                      | some _ => false
                      | none =>
                          r.isNodeDemanded env sel &&
                          isMustDemanded r fuel' ((sel, true) :: env) u &&
                          isMustDemanded r fuel' ((sel, false) :: env) u
                  | .op _ _ _ => false
                  | .gamma _ _ _ _ => false
                  | .theta _ _ _ => false

/-- Find a pure `.op o` node in `r` whose inputs match `boxInRefs` under `env`
(and which is must-demanded under `env` when `allowSpec = false`). -/
def findMatchingPureOp [DecidableEq S.Op] (r : Region S) (env : List (NodeId × Bool))
    (allowSpec : Bool) (o : S.Op) (boxInRefs : List ValRef) : Option NodeId :=
  Region.findFirst (fun u =>
    match nth? r.nodes u with
    | none => false
    | some nd =>
        match nd with
        | .op o' vs _ =>
            decide (o' = o) && (S.effects o').isEmpty &&
            Plan.refListsEqUnder r env boxInRefs vs &&
            (allowSpec || isMustDemanded r 2 env u)
        | .select _ _ _ _ => false
        | .gamma _ _ _ _ => false
        | .theta _ _ _ => false) (List.range r.nodes.length)

/-- Find a `.select` node in `r` whose condition matches `condRef` under `env`
(and which is demanded under `env` when `allowSpec = false`). -/
def findMatchingSelect (r : Region S) (env : List (NodeId × Bool))
    (allowSpec : Bool) (condRef : ValRef) : Option NodeId :=
  Region.findFirst (fun sel =>
    match nth? r.nodes sel with
    | none => false
    | some nd =>
        match nd with
        | .select _ c _ _ =>
            Plan.refsEqUnder r env condRef c &&
            (allowSpec || r.isNodeDemanded env sel)
        | .op _ _ _ => false
        | .gamma _ _ _ _ => false
        | .theta _ _ _ => false) (List.range r.nodes.length)

/-- Symbolic execution verifier directly over a Layer 2 `WiringDiagram S` (axiom-free).
Handles multi-case `Para_×` bypasses `m`, shared operators matching different Layer 1 nodes on
different paths, and optional typed identity `MOV` operations (`isMove`). -/
def certifyDest [DecidableEq Ty] [DecidableEq S.Op] (r : Region S) (isMove : S.Op → Bool)
    (w : WiringDiagram S) (allowSpec : Bool) :
    Nat → Dest → List ValRef → List (NodeId × Bool) → Bool
  | _, .exit outCase, symVals, env =>
      decide (outCase = 0) && Plan.refListsEqUnder r env symVals r.outVals
  | 0, .box _ _ _, _, _ => false
  | fuel + 1, .box i m _, symVals, env =>
      match nth? w.boxes i with
      | none => false
      | some bspec =>
          match nth? w.afterBox i with
          | none => false
          | some routes =>
              let bpLen := bspec.bypass.portCount m
              let (bpRefs, boxInRefs) := splitAt bpLen symVals
              match bspec.kind with
              | .op o =>
                  let boxOutRefs? : Option (List ValRef) :=
                    if isMove o then
                      match boxInRefs with
                      | [] => none
                      | v :: rest =>
                          match rest with
                          | _ :: _ => none
                          | [] =>
                              match S.inVals o with
                              | [] => none
                              | ty :: tyRest =>
                                  match tyRest with
                                  | _ :: _ => none
                                  | [] =>
                                      match r.valRefType? v with
                                      | none => none
                                      | some vTy =>
                                          if decide (vTy = ty) then some [v] else none
                    else
                      match findMatchingPureOp r env allowSpec o boxInRefs with
                      | none => none
                      | some u => some (r.nodeOutRefs u)
                  match boxOutRefs? with
                  | none => false
                  | some boxOutRefs =>
                      let outIdx := Boundary.prodCase bspec.kind.outBoundary m 0
                      match nth? routes outIdx with
                      | none => false
                      | some none => false
                      | some (some nextRoute) =>
                          match PolyMap.pullPorts nextRoute.portSrc (bpRefs ++ boxOutRefs) with
                          | none => false
                          | some nextSymVals =>
                              certifyDest r isMove w allowSpec fuel nextRoute.dest nextSymVals env
              | .branch _ =>
                  match boxInRefs with
                  | [] => false
                  | condRef :: rest =>
                      match rest with
                      | _ :: _ => false
                      | [] =>
                          match findMatchingSelect r env allowSpec condRef with
                          | none => false
                          | some sel =>
                              let idxT := Boundary.prodCase bspec.kind.outBoundary m 0
                              let idxF := Boundary.prodCase bspec.kind.outBoundary m 1
                              match nth? routes idxT with
                              | none => false
                              | some none => false
                              | some (some routeT) =>
                                  match nth? routes idxF with
                                  | none => false
                                  | some none => false
                                  | some (some routeF) =>
                                      match PolyMap.pullPorts routeT.portSrc bpRefs with
                                      | none => false
                                      | some valsT =>
                                          match PolyMap.pullPorts routeF.portSrc bpRefs with
                                          | none => false
                                          | some valsF =>
                                              certifyDest r isMove w allowSpec fuel routeT.dest
                                                valsT ((sel, true) :: env) &&
                                              certifyDest r isMove w allowSpec fuel routeF.dest
                                                valsF ((sel, false) :: env)

/-- Complete constructive static verifier directly certifying a Layer 2 `WiringDiagram S`
against a pure Layer 1 `.op` + `.select` region `r` (axiom-free). -/
def certifyPure [DecidableEq Ty] [DecidableEq S.Op] (r : Region S) (isMove : S.Op → Bool)
    (w : WiringDiagram S) (fuel : Nat) (allowSpec : Bool) : Bool :=
  r.inEffs.isEmpty &&
  (List.range r.nodes.length).all (fun u => !(r.isEffOp u)) &&
  match nth? w.entry 0 with
  | none => false
  | some none => false
  | some (some entryRoute) =>
      let initCtx := (List.range r.inVals.length).map ValRef.arg
      match PolyMap.pullPorts entryRoute.portSrc initCtx with
      | none => false
      | some initSymVals =>
          certifyDest r isMove w allowSpec fuel entryRoute.dest initSymVals []

/-! ### 2. Universal soundness proofs of `certifyPure` (in `Prop`) -/

section CertifySoundness

/-- Semantic law for typed identity `MOV` operations (Lawrence Fig. 5.7(c)). -/
def MoveLaw {Val : Ty → Type} {Part : Eff → Type} (sem : OpSem S Val Part)
    (isMove : S.Op → Bool) : Prop :=
  ∀ o, isMove o = true →
    S.effects o = [] ∧
    ∀ v : Tagged Val, TypedVals (S.inVals o) [v] → sem.eval o [v] [] = some ([v], [])

theorem splitAt_mapM {α β : Type} {f : α → Option β} (k : Nat) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys →
      (splitAt k xs).1.mapM f = some (splitAt k ys).1 ∧
      (splitAt k xs).2.mapM f = some (splitAt k ys).2 := by
  induction k with
  | zero =>
    intro xs ys hm
    exact ⟨rfl, hm⟩
  | succ k ih =>
    intro xs ys hm
    cases xs with
    | nil =>
      simp at hm; subst hm; exact ⟨rfl, rfl⟩
    | cons a as =>
      simp only [List.mapM_cons, bind, Option.bind] at hm
      cases hfa : f a with
      | none => simp [hfa] at hm
      | some b =>
        simp [hfa] at hm
        cases hrest : as.mapM f with
        | none => simp [hrest] at hm
        | some bs =>
          simp [hrest] at hm; subst hm
          rcases ih hrest with ⟨hl, hr⟩
          refine ⟨?_, hr⟩
          simp only [splitAt, List.mapM_cons, bind, Option.bind, hfa, hl]
          rfl

theorem pullPorts_mapM {α β : Type} {f : α → Option β} {ports : List Nat}
    {src dst : List α} {srcVals : List β}
    (hsrc : src.mapM f = some srcVals)
    (hpull : PolyMap.pullPorts ports src = some dst) :
    ∃ dstVals, PolyMap.pullPorts ports srcVals = some dstVals ∧ dst.mapM f = some dstVals := by
  induction ports generalizing dst with
  | nil =>
    simp [PolyMap.pullPorts] at hpull; subst hpull
    exact ⟨[], rfl, rfl⟩
  | cons idx rest ih =>
    simp only [PolyMap.pullPorts, List.mapM_cons, bind, Option.bind, nth?_eq_getElem?] at hpull ⊢
    cases hget : src[idx]? with
    | none => simp [hget] at hpull
    | some a =>
      simp [hget] at hpull
      cases hpr : rest.mapM (fun i => src[i]?) with
      | none => simp [hpr] at hpull
      | some ds =>
        simp [hpr] at hpull; subst hpull
        have hpr' : PolyMap.pullPorts rest src = some ds := by
          unfold PolyMap.pullPorts
          simpa only [nth?_eq_getElem?] using hpr
        have hval_get := Region.mapM_getElem? hsrc hget
        have hfa_def : (f a).isSome := Region.mapM_mem_isSome hsrc (List.mem_of_getElem? hget)
        cases hfa : f a with
        | none => simp [hfa] at hfa_def
        | some b =>
          rw [hfa] at hval_get
          rcases ih hpr' with ⟨dsVals, hdsPull, hdsMap⟩
          refine ⟨b :: dsVals, ?_, ?_⟩
          · simp only [hval_get]
            unfold PolyMap.pullPorts at hdsPull
            simp only [nth?_eq_getElem?] at hdsPull
            rw [hdsPull]; rfl
          · simp only [List.mapM_cons, bind, Option.bind, hfa, hdsMap]; rfl

theorem findFirst_some {α : Type} {pred : α → Bool} {xs : List α} {x : α}
    (h : Region.findFirst pred xs = some x) : x ∈ xs ∧ pred x = true := by
  induction xs with
  | nil => simp [Region.findFirst] at h
  | cons a as ih =>
    unfold Region.findFirst at h
    by_cases hp : pred a = true
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., hp⟩
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨hm, hpx⟩
      exact ⟨List.mem_cons_of_mem a hm, hpx⟩

theorem isMustDemanded_defined {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {r : Region S} {argVals resVals : List (Tagged Val)} {s₀ : State Part}
    {val : Region.SelectValuation sem asBool r argVals s₀}
    (hout : r.outVals.mapM val.valOf = some resVals) :
    ∀ {fuel : Nat} {env : List (NodeId × Bool)} {u : NodeId},
      Plan.EnvConsistent val env →
      isMustDemanded r fuel env u = true →
      ∃ p, (val.valOf (.res u p)).isSome := by
  intro fuel
  induction fuel with
  | zero =>
    intro env u henv hdem
    unfold isMustDemanded at hdem
    by_cases hd : r.isNodeDemanded env u = true
    · exact Plan.isNodeDemanded_defined hout henv hd
    · simp [hd] at hdem
  | succ f ih =>
    intro env u henv hdem
    unfold isMustDemanded at hdem
    by_cases hd : r.isNodeDemanded env u = true
    · exact Plan.isNodeDemanded_defined hout henv hd
    · have hdf : r.isNodeDemanded env u = false := Bool.eq_false_iff.mpr hd
      simp only [hdf, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, nth?_eq_getElem?] at hdem
      rcases hdem with ⟨sel, _, hsel⟩
      cases hns : r.nodes[sel]? with
      | none => simp [hns] at hsel
      | some nd =>
        simp only [hns] at hsel
        cases nd with
        | op _ _ _ => simp at hsel
        | gamma _ _ _ _ => simp at hsel
        | theta _ _ _ => simp at hsel
        | select outTys c ts fs =>
          cases hlk : assocLookup sel env with
          | some _ => simp [hlk] at hsel
          | none =>
            simp only [hlk, Bool.and_eq_true] at hsel
            rcases hsel with ⟨⟨hsel_dem, htrue⟩, hfalse⟩
            have hsel_def := Plan.isNodeDemanded_defined hout henv hsel_dem
            rcases Plan.select_branch_eq val hns hsel_def with ⟨cVal, b, hc, hb, hres⟩
            have henv' := Plan.envConsistent_cons henv hns hc hb hres
            cases b with
            | true => exact ih henv' htrue
            | false => exact ih henv' hfalse

theorem certifyDest_sound [DecidableEq Ty] [DecidableEq S.Op] {Val : Ty → Type} {Part : Eff → Type}
    [DecidableEq Eff]
    {sem : OpSem S Val Part} (hlaw : sem.Lawful) {asBool : Tagged Val → Option Bool}
    {isMove : S.Op → Bool} (hmove : MoveLaw sem isMove)
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {w : WiringDiagram S}
    {argVals resVals : List (Tagged Val)} {s₀ : State Part}
    (hargs : TypedVals r.inVals argVals)
    (val : Region.SelectValuation sem asBool r argVals s₀)
    (hout : r.outVals.mapM val.valOf = some resVals)
    {allowSpec : Bool}
    (hspec_total : allowSpec = true →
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
    ∀ (fuel : Nat) (dest : Dest) (symVals : List ValRef) (vals : List (Tagged Val))
      (env : List (NodeId × Bool)) (logRev : List Nat),
      Plan.EnvConsistent val env →
      symVals.mapM val.valOf = some vals →
      certifyDest r isMove w allowSpec fuel dest symVals env = true →
      ∃ log, w.runFromDest sem asBool fuel dest vals s₀ logRev = some (0, resVals, s₀, log) := by
  intro fuel
  induction fuel with
  | zero =>
    intro dest symVals vals env logRev henv hsym hcert
    cases dest with
    | box _ _ _ => simp [certifyDest] at hcert
    | exit outCase =>
      simp only [certifyDest, Bool.and_eq_true, decide_eq_true_eq] at hcert
      rcases hcert with ⟨rfl, heq⟩
      have hvals_eq : vals = resVals := by
        rw [Plan.refListsEqUnder_mapM henv heq, hout] at hsym
        injection hsym with h; exact h.symm
      subst hvals_eq
      exact ⟨logRev.reverse, rfl⟩
  | succ fuel' ih =>
    intro dest symVals vals env logRev henv hsym hcert
    cases dest with
    | exit outCase =>
      simp only [certifyDest, Bool.and_eq_true, decide_eq_true_eq] at hcert
      rcases hcert with ⟨rfl, heq⟩
      have hvals_eq : vals = resVals := by
        rw [Plan.refListsEqUnder_mapM henv heq, hout] at hsym
        injection hsym with h; exact h.symm
      subst hvals_eq
      exact ⟨logRev.reverse, rfl⟩
    | box i m c =>
      simp only [certifyDest, nth?_eq_getElem?] at hcert
      cases hbi : w.boxes[i]? with
      | none => simp [hbi] at hcert
      | some bspec =>
        simp only [hbi] at hcert
        cases hai : w.afterBox[i]? with
        | none => simp [hai] at hcert
        | some routes =>
          simp only [hai] at hcert
          rcases splitAt_mapM (bspec.bypass.portCount m) hsym with ⟨hbp_m, hin_m⟩
          cases hkind : bspec.kind with
          | op o =>
            simp only [hkind] at hcert
            have hstep : ∃ boxOutRefs boxOutVals,
                (if isMove o then
                   match (splitAt (bspec.bypass.portCount m) symVals).2 with
                   | [] => none
                   | v :: rest =>
                       match rest with
                       | _ :: _ => none
                       | [] =>
                           match S.inVals o with
                           | [] => none
                           | ty :: tyRest =>
                               match tyRest with
                               | _ :: _ => none
                               | [] =>
                                   match r.valRefType? v with
                                   | none => none
                                   | some vTy =>
                                       if decide (vTy = ty) then some [v] else none
                 else
                   match findMatchingPureOp r env allowSpec o
                       (splitAt (bspec.bypass.portCount m) symVals).2 with
                   | none => none
                   | some u => some (r.nodeOutRefs u)) = some boxOutRefs ∧
                sem.stepGlobal o (splitAt (bspec.bypass.portCount m) vals).2 s₀ =
                  some (boxOutVals, s₀) ∧
                boxOutRefs.mapM val.valOf = some boxOutVals := by
              by_cases hmv : isMove o = true
              · simp only [hmv, ↓reduceIte] at hcert ⊢
                cases hbin : (splitAt (bspec.bypass.portCount m) symVals).2 with
                | nil => simp [hbin] at hcert
                | cons v rest =>
                  cases rest with
                  | cons _ _ => simp [hbin] at hcert
                  | nil =>
                    cases hinv : S.inVals o with
                    | nil => simp [hbin, hinv] at hcert
                    | cons ty tyRest =>
                      cases tyRest with
                      | cons _ _ => simp [hbin, hinv] at hcert
                      | nil =>
                        cases hvty : r.valRefType? v with
                        | none => simp [hbin, hinv, hvty] at hcert
                        | some vTy =>
                          by_cases hteq : vTy = ty
                          · subst hteq
                            rw [hbin] at hin_m
                            simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure] at hin_m
                            cases hv : val.valOf v with
                            | none => simp [hv] at hin_m
                            | some tv =>
                              simp [hv] at hin_m
                              have htv_ty : tv.1 = vTy :=
                                Plan.selectValuation_typed hlaw hwf hargs val v vTy tv hvty hv
                              rcases hmove o hmv with ⟨heff_nil, heval_mv⟩
                              have htyped_mv : TypedVals (S.inVals o) [tv] := by
                                rw [hinv]; exact ⟨htv_ty, trivial⟩
                              refine ⟨[v], [tv], by simp [hvty], ?_, by simp [hv, pure]⟩
                              rw [← hin_m]
                              unfold OpSem.stepGlobal
                              simp [heff_nil, readFootprint, heval_mv tv htyped_mv, applyFootprint]
                          · simp [hbin, hinv, hvty, hteq] at hcert
              · have hmvf : isMove o = false := Bool.eq_false_iff.mpr hmv
                simp only [hmvf, Bool.false_eq_true, ↓reduceIte] at hcert ⊢
                cases hfind : findMatchingPureOp r env allowSpec o
                    (splitAt (bspec.bypass.portCount m) symVals).2 with
                | none => simp [hfind] at hcert
                | some u =>
                  rcases findFirst_some hfind with ⟨_, hmatch⟩
                  simp only [nth?_eq_getElem?] at hmatch
                  cases hru : r.nodes[u]? with
                  | none => simp [hru] at hmatch
                  | some nd =>
                    simp only [hru] at hmatch
                    cases nd with
                    | select _ _ _ _ => simp at hmatch
                    | gamma _ _ _ _ => simp at hmatch
                    | theta _ _ _ => simp at hmatch
                    | op o' vs es =>
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmatch
                      rcases hmatch with ⟨⟨⟨rfl, hemp⟩, hin_eq⟩, hdem_ok⟩
                      have hpure : S.effects o' = [] := by
                        cases h : S.effects o' with | nil => rfl | cons _ _ => simp [h] at hemp
                      have hvs_m : vs.mapM val.valOf =
                          some (splitAt (bspec.bypass.portCount m) vals).2 := by
                        rw [← Plan.refListsEqUnder_mapM henv hin_eq, hin_m]
                      have hpeval : ∃ vOut, sem.eval o' (splitAt (bspec.bypass.portCount m) vals).2 [] =
                          some (vOut, []) ∧ ∀ p, val.valOf (.res u p) = vOut[p]? := by
                        cases hallow : allowSpec with
                        | false =>
                          simp only [hallow, Bool.false_or] at hdem_ok
                          have hudef := isMustDemanded_defined hout henv hdem_ok
                          rcases Plan.selectFrontier_step_pure (s := s₀) hlaw hwf val hru hpure hudef with
                            ⟨vIn', vOut', fpOut', hvIn', heval', _, hvOut'⟩
                          rw [hvs_m] at hvIn'; injection hvIn' with h1; subst h1
                          have hfpNil : fpOut' = [] := by
                            cases fpOut' with
                            | nil => rfl
                            | cons p _ =>
                              have hm := hlaw.footprint_sub o' _ [] vOut' _ heval' p (List.mem_cons_self ..)
                              rw [hpure] at hm; cases hm
                          subst hfpNil
                          exact ⟨vOut', heval', hvOut'⟩
                        | true =>
                          rcases (hspec_total hallow).1 u o' vs es hru hpure with
                            ⟨vIn', vOut', hvIn', heval', hvOut'⟩
                          rw [hvs_m] at hvIn'; injection hvIn' with h1; subst h1
                          exact ⟨vOut', heval', hvOut'⟩
                      rcases hpeval with ⟨vOut, heval, hvOut⟩
                      have hlen := Plan.selectValuation_op_out_len hlaw hwf hargs val hru hvs_m heval
                      refine ⟨r.nodeOutRefs u, vOut, rfl, ?_,
                        Plan.mapM_valOf_nodeOutRefs_select val hru hlen hvOut⟩
                      unfold OpSem.stepGlobal
                      simp [hpure, readFootprint, heval, applyFootprint]
            rcases hstep with ⟨boxOutRefs, boxOutVals, hboxOut_eq, hstepG, hboxOut_m⟩
            rw [hboxOut_eq] at hcert
            dsimp only at hcert
            cases hrt : routes[Boundary.prodCase (BoxKind.op o).outBoundary m 0]? with
            | none => simp [hrt] at hcert
            | some optR =>
              cases optR with
              | none => simp [hrt] at hcert
              | some nextRoute =>
                simp only [hrt] at hcert
                cases hpull : PolyMap.pullPorts nextRoute.portSrc
                    ((splitAt (bspec.bypass.portCount m) symVals).1 ++ boxOutRefs) with
                | none => simp [hpull] at hcert
                | some nextSymVals =>
                  simp only [hpull] at hcert
                  have hafter_m := Region.mapM_append hbp_m hboxOut_m
                  rcases pullPorts_mapM hafter_m hpull with ⟨nextVals, hpullVals, hnext_m⟩
                  rcases ih nextRoute.dest nextSymVals nextVals env (i :: logRev) henv hnext_m hcert with
                    ⟨log, hlog⟩
                  refine ⟨log, ?_⟩
                  simp only [runFromDest, nth?_eq_getElem?, hbi, hai, hkind, hstepG, hrt,
                    routeVals, hpullVals]
                  exact hlog
          | branch boolTy' =>
            simp only [hkind] at hcert
            cases hbin : (splitAt (bspec.bypass.portCount m) symVals).2 with
            | nil => simp [hbin] at hcert
            | cons condRef rest =>
              cases rest with
              | cons _ _ => simp [hbin] at hcert
              | nil =>
                simp only [hbin] at hcert
                rw [hbin] at hin_m
                simp only [List.mapM_cons, List.mapM_nil, bind, Option.bind, pure] at hin_m
                cases hcv : val.valOf condRef with
                | none => simp [hcv] at hin_m
                | some cVal =>
                  simp [hcv] at hin_m
                  cases hfind : findMatchingSelect r env allowSpec condRef with
                  | none => simp [hfind] at hcert
                  | some sel =>
                    simp only [hfind] at hcert
                    rcases findFirst_some hfind with ⟨_, hmatch⟩
                    simp only [nth?_eq_getElem?] at hmatch
                    cases hrs : r.nodes[sel]? with
                    | none => simp [hrs] at hmatch
                    | some nd =>
                      simp only [hrs] at hmatch
                      cases nd with
                      | op _ _ _ => simp at hmatch
                      | gamma _ _ _ _ => simp at hmatch
                      | theta _ _ _ => simp at hmatch
                      | select outTys c ts fs =>
                        simp only [Bool.and_eq_true] at hmatch
                        rcases hmatch with ⟨hcond_eq, hdem_ok⟩
                        have hsel_res : ∃ cVal' b, val.valOf c = some cVal' ∧ asBool cVal' = some b ∧
                            ∀ p, val.valOf (.res sel p) =
                              match (if b then ts else fs)[p]? with
                              | some ref' => val.valOf ref'
                              | none => none := by
                          cases hallow : allowSpec with
                          | false =>
                            simp only [hallow, Bool.false_or] at hdem_ok
                            exact Plan.select_branch_eq val hrs
                              (Plan.isNodeDemanded_defined hout henv hdem_ok)
                          | true =>
                            exact (hspec_total hallow).2 sel outTys c ts fs hrs
                        rcases hsel_res with ⟨cVal', b, hc', hb', hres⟩
                        have hc_eq : cVal' = cVal := by
                          have h1 := Plan.refsEqUnder_valOf henv hcond_eq
                          rw [hcv, hc'] at h1; injection h1 with h2; exact h2.symm
                        subst hc_eq
                        have henv' := Plan.envConsistent_cons henv hrs hc' hb' hres
                        cases hrtT : routes[Boundary.prodCase (BoxKind.branch (S := S) boolTy').outBoundary m 0]? with
                        | none => simp [hrtT] at hcert
                        | some optT =>
                          cases optT with
                          | none => simp [hrtT] at hcert
                          | some routeT =>
                            simp only [hrtT] at hcert
                            cases hrtF : routes[Boundary.prodCase (BoxKind.branch (S := S) boolTy').outBoundary m 1]? with
                            | none => simp [hrtF] at hcert
                            | some optF =>
                              cases optF with
                              | none => simp [hrtF] at hcert
                              | some routeF =>
                                simp only [hrtF] at hcert
                                cases hpT : PolyMap.pullPorts routeT.portSrc
                                    (splitAt (bspec.bypass.portCount m) symVals).1 with
                                | none => simp [hpT] at hcert
                                | some valsT =>
                                  simp only [hpT] at hcert
                                  cases hpF : PolyMap.pullPorts routeF.portSrc
                                      (splitAt (bspec.bypass.portCount m) symVals).1 with
                                  | none => simp [hpF] at hcert
                                  | some valsF =>
                                    simp only [hpF, Bool.and_eq_true] at hcert
                                    cases b with
                                    | true =>
                                      rcases pullPorts_mapM hbp_m hpT with ⟨vT, hpvT, hmT⟩
                                      rcases ih routeT.dest valsT vT ((sel, true) :: env) (i :: logRev)
                                        henv' hmT hcert.1 with ⟨log, hlog⟩
                                      refine ⟨log, ?_⟩
                                      simp only [runFromDest, nth?_eq_getElem?, hbi, hai, hkind]
                                      rw [← hin_m]
                                      simp only [hb', ↓reduceIte, hrtT, routeVals, hpvT]
                                      exact hlog
                                    | false =>
                                      rcases pullPorts_mapM hbp_m hpF with ⟨vF, hpvF, hmF⟩
                                      rcases ih routeF.dest valsF vF ((sel, false) :: env) (i :: logRev)
                                        henv' hmF hcert.2 with ⟨log, hlog⟩
                                      refine ⟨log, ?_⟩
                                      simp only [runFromDest, nth?_eq_getElem?, hbi, hai, hkind]
                                      rw [← hin_m]
                                      simp only [hb', Bool.false_eq_true, ↓reduceIte, hrtF, routeVals, hpvF]
                                      exact hlog

/-- Non-strict universal soundness directly on Layer 2 `WiringDiagram S` (no `TotalPure` needed!). -/
theorem certifyPure_sound_nonstrict [DecidableEq Ty] [DecidableEq S.Op] {Val : Ty → Type}
    {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (hlaw : sem.Lawful) (asBool : Tagged Val → Option Bool)
    {isMove : S.Op → Bool} (hmove : MoveLaw sem isMove)
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    {w : WiringDiagram S} {fuel : Nat}
    (hcert : w.certifyPure r isMove fuel false = true)
    {argVals resVals : List (Tagged Val)} {s₀ sOut : State Part}
    (hargs : TypedVals r.inVals argVals)
    (heval : r.EvalSelect sem asBool argVals s₀ resVals sOut) :
    ∃ log, w.exec sem asBool fuel 0 argVals s₀ = some (0, resVals, sOut, log) := by
  unfold certifyPure at hcert
  simp only [Bool.and_eq_true, nth?_eq_getElem?] at hcert
  rcases hcert with ⟨⟨hinEffEmpty, _⟩, hrest⟩
  have hinEffNil : r.inEffs = [] := by
    cases h : r.inEffs with | nil => rfl | cons _ _ => simp [h] at hinEffEmpty
  rcases heval with ⟨val, houtVals, _, houtFrame⟩
  have hs_eq : s₀ = sOut := by
    funext e
    exact (houtFrame e (by rw [hinEffNil]; simp)).symm
  subst hs_eq
  cases he0 : w.entry[0]? with
  | none => simp [he0] at hrest
  | some optE =>
    cases optE with
    | none => simp [he0] at hrest
    | some entryRoute =>
      simp only [he0] at hrest
      let initCtx := (List.range r.inVals.length).map ValRef.arg
      cases hpull : PolyMap.pullPorts entryRoute.portSrc initCtx with
      | none => simp [hpull, initCtx] at hrest
      | some initSymVals =>
        simp only [hpull, initCtx] at hrest
        have hinit_m := Plan.mapM_valOf_range_arg_select val (Region.typedVals_length hargs)
        rcases pullPorts_mapM hinit_m hpull with ⟨initVals, hpv0, hsym0⟩
        have henv0 : Plan.EnvConsistent val [] := fun _ _ h => by simp [assocLookup] at h
        rcases certifyDest_sound hlaw hmove hwf hargs val houtVals
          (fun hc => by cases hc) fuel entryRoute.dest initSymVals initVals [] []
          henv0 hsym0 hrest with ⟨log, hlog⟩
        refine ⟨log, ?_⟩
        simp only [exec, nth?_eq_getElem?, he0, routeVals, hpv0]
        exact hlog

/-- Speculative universal soundness directly on Layer 2 `WiringDiagram S`
(supports Lawrence Fig. 5.7(b), Fig. 5.7(c) moves, AND Fig. 5.7 `Para_×` multi-case bypasses!). -/
theorem certifyPure_sound_speculative [DecidableEq Ty] [DecidableEq S.Op] {Val : Ty → Type}
    {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (hlaw : sem.Lawful) (asBool : Tagged Val → Option Bool)
    {isMove : S.Op → Bool} (hmove : MoveLaw sem isMove)
    {boolTy : Ty} {r : Region S} (hwf : r.WellFormedSelect boolTy)
    (htot : Region.TotalPure sem) (hbool : Region.BoolSem boolTy asBool)
    {w : WiringDiagram S} {fuel : Nat}
    (hcert : w.certifyPure r isMove fuel true = true)
    {argVals resVals : List (Tagged Val)} {s₀ sOut : State Part}
    (hargs : TypedVals r.inVals argVals)
    (heval : r.EvalSelect sem asBool argVals s₀ resVals sOut) :
    ∃ log, w.exec sem asBool fuel 0 argVals s₀ = some (0, resVals, sOut, log) := by
  unfold certifyPure at hcert
  simp only [Bool.and_eq_true, nth?_eq_getElem?] at hcert
  rcases hcert with ⟨⟨hinEffEmpty, _⟩, hrest⟩
  have hinEffNil : r.inEffs = [] := by
    cases h : r.inEffs with | nil => rfl | cons _ _ => simp [h] at hinEffEmpty
  rcases heval with ⟨val, houtVals, _, houtFrame⟩
  have hs_eq : s₀ = sOut := by
    funext e
    exact (houtFrame e (by rw [hinEffNil]; simp)).symm
  subst hs_eq
  rcases Plan.extend_total_selectValuation hlaw hwf htot hbool hargs val with
    ⟨val', hagree, _, _, htot_op, htot_sel⟩
  have houtVals' : r.outVals.mapM val'.valOf = some resVals :=
    Plan.mapM_agree_some hagree houtVals
  cases he0 : w.entry[0]? with
  | none => simp [he0] at hrest
  | some optE =>
    cases optE with
    | none => simp [he0] at hrest
    | some entryRoute =>
      simp only [he0] at hrest
      let initCtx := (List.range r.inVals.length).map ValRef.arg
      cases hpull : PolyMap.pullPorts entryRoute.portSrc initCtx with
      | none => simp [hpull, initCtx] at hrest
      | some initSymVals =>
        simp only [hpull, initCtx] at hrest
        have hinit_m := Plan.mapM_valOf_range_arg_select val' (Region.typedVals_length hargs)
        rcases pullPorts_mapM hinit_m hpull with ⟨initVals, hpv0, hsym0⟩
        have henv0 : Plan.EnvConsistent val' [] := fun _ _ h => by simp [assocLookup] at h
        rcases certifyDest_sound hlaw hmove hwf hargs val' houtVals'
          (fun _ => ⟨htot_op, htot_sel⟩) fuel entryRoute.dest initSymVals initVals [] []
          henv0 hsym0 hrest with ⟨log, hlog⟩
        refine ⟨log, ?_⟩
        simp only [exec, nth?_eq_getElem?, he0, routeVals, hpv0]
        exact hlog

end CertifySoundness

/-! ### 3. Formal Proof of `NOTES.md` Observation N2 (Untagged Continuation Obstruction) -/

section ObservationN2

/-- Helper: `routeVals` always preserves the route's destination. -/
theorem routeVals_dest {α : Type} {r : WireRoute} {vals : List α} {p : Dest × List α}
    (h : routeVals r vals = some p) : p.1 = r.dest := by
  unfold routeVals at h
  cases hp : PolyMap.pullPorts r.portSrc vals with
  | none => rw [hp] at h; cases h
  | some dstVals => rw [hp] at h; injection h with h'; rw [← h']

/-- Whether a `Dest` enters at untagged bypass case `m = 0` (or exits). -/
def destIsUntagged : Dest → Prop
  | .exit _ => True
  | .box _ m _ => m = 0

/-- A `WiringDiagram` is **untagged** (`Para_×` bypasses have at most 1 case) when every route
targeting a box enters at bypass case `m = 0`. -/
def IsUntagged (w : WiringDiagram S) : Prop :=
  (∀ r, some r ∈ w.entry → destIsUntagged r.dest) ∧
  (∀ routes ∈ w.afterBox, ∀ r, some r ∈ routes → destIsUntagged r.dest)

/-- Every `.op` box reachable after an `.op` box `i` is again an `.op` box (no later tests after
entering the compute phase — the exact assumption of `NOTES.md` Observation N2). -/
def NoBranchAfterOp (w : WiringDiagram S) : Prop :=
  ∀ (i : Nat) (bspec : BoxSpec S) (o : S.Op) (routes : List (Option WireRoute)) (r : WireRoute),
    w.boxes[i]? = some bspec →
    bspec.kind = .op o →
    w.afterBox[i]? = some routes →
    some r ∈ routes →
    match r.dest with
    | .exit _ => True
    | .box j _ _ => ∃ bspec' o', w.boxes[j]? = some bspec' ∧ bspec'.kind = .op o'

/-- Helper: `runFromDest` treats its accumulated reversed log purely as a prefix — changing
`lr₁` to `lr₂` replaces `lr₁.reverse` with `lr₂.reverse` in the returned trajectory log. -/
theorem runFromDest_log_shift {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} :
    ∀ {fuel : Nat} {dest : Dest} {vals out : List (Tagged Val)} {s s' : State Part}
      {c : Nat} {lr₁ lr₂ log₁ : List Nat},
      w.runFromDest sem asBool fuel dest vals s lr₁ = some (c, out, s', log₁) →
      ∃ suf, log₁ = lr₁.reverse ++ suf ∧
        w.runFromDest sem asBool fuel dest vals s lr₂ = some (c, out, s', lr₂.reverse ++ suf) := by
  intro fuel
  induction fuel with
  | zero =>
    intro dest _ _ _ _ _ lr₁ lr₂ log₁ hr
    cases dest with
    | box _ _ _ => simp [runFromDest] at hr
    | exit _ =>
      simp only [runFromDest, Option.some.injEq, Prod.mk.injEq] at hr ⊢
      rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[], by simp, rfl, rfl, rfl, by simp⟩
  | succ f ih =>
    intro dest vals out s s' c lr₁ lr₂ log₁ hr
    cases dest with
    | exit _ =>
      simp only [runFromDest, Option.some.injEq, Prod.mk.injEq] at hr ⊢
      rcases hr with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨[], by simp, rfl, rfl, rfl, by simp⟩
    | box idx mv cv =>
      simp only [runFromDest, nth?_eq_getElem?] at hr ⊢
      cases hb : w.boxes[idx]? with
      | none => simp [hb] at hr
      | some bs =>
        simp only [hb] at hr ⊢
        cases ha : w.afterBox[idx]? with
        | none => simp [ha] at hr
        | some rts =>
          simp only [ha] at hr ⊢
          cases hk : bs.kind with
          | op o =>
            simp only [hk] at hr ⊢
            cases hs : sem.stepGlobal o (splitAt (bs.bypass.portCount mv) vals).2 s with
            | none => simp [hs] at hr
            | some rs =>
              simp only [hs] at hr ⊢
              cases hrt : rts[Boundary.prodCase (BoxKind.op o).outBoundary mv 0]? with
              | none => simp [hrt] at hr
              | some optR =>
                cases optR with
                | none => simp [hrt] at hr
                | some nr =>
                  simp only [hrt] at hr ⊢
                  cases hrv : routeVals nr ((splitAt (bs.bypass.portCount mv) vals).1 ++ rs.1) with
                  | none => simp [hrv] at hr
                  | some pv =>
                    simp only [hrv] at hr ⊢
                    rcases ih (lr₂ := idx :: lr₂) hr with ⟨suf', hlg1, hrec2⟩
                    refine ⟨idx :: suf', ?_, ?_⟩
                    · rw [hlg1, List.reverse_cons, List.append_assoc]; rfl
                    · simpa [List.reverse_cons, List.append_assoc] using hrec2
          | branch bty =>
            simp only [hk] at hr ⊢
            cases hbi : (splitAt (bs.bypass.portCount mv) vals).2 with
            | nil => simp [hbi] at hr
            | cons v r =>
              cases r with
              | cons _ _ => simp [hbi] at hr
              | nil =>
                simp only [hbi] at hr ⊢
                cases hbo : asBool v with
                | none => simp [hbo] at hr
                | some bv =>
                  simp only [hbo] at hr ⊢
                  cases hrt : rts[Boundary.prodCase (BoxKind.branch bty).outBoundary mv (if bv then 0 else 1)]? with
                  | none => simp [hrt] at hr
                  | some optR =>
                    cases optR with
                    | none => simp [hrt] at hr
                    | some nr =>
                      simp only [hrt] at hr ⊢
                      cases hrv : routeVals nr (splitAt (bs.bypass.portCount mv) vals).1 with
                      | none => simp [hrv] at hr
                      | some pv =>
                        simp only [hrv] at hr ⊢
                        rcases ih (lr₂ := idx :: lr₂) hr with ⟨suf', hlg1, hrec2⟩
                        refine ⟨idx :: suf', ?_, ?_⟩
                        · rw [hlg1, List.reverse_cons, List.append_assoc]; rfl
                        · simpa [List.reverse_cons, List.append_assoc] using hrec2

/-- Helper: in an untagged diagram with no branches after ops, any two trajectories starting
from the same `.op` box `(i, m = 0)` visit the exact same sequence of box indices! -/
theorem untagged_op_suffix_det {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} (hunt : w.IsUntagged) (hnobr : w.NoBranchAfterOp) :
    ∀ {fuel₁ fuel₂ : Nat} {dest : Dest}
      {vals₁ vals₂ out₁ out₂ : List (Tagged Val)}
      {s₁ s₂ s₁' s₂' : State Part} {c₁ c₂ : Nat}
      {logRev₁ logRev₂ log₁ log₂ : List Nat},
      (match dest with
       | .exit _ => True
       | .box i m _ => m = 0 ∧ ∃ bspec o, w.boxes[i]? = some bspec ∧ bspec.kind = .op o) →
      w.runFromDest sem asBool fuel₁ dest vals₁ s₁ logRev₁ = some (c₁, out₁, s₁', log₁) →
      w.runFromDest sem asBool fuel₂ dest vals₂ s₂ logRev₂ = some (c₂, out₂, s₂', log₂) →
      ∃ suf, log₁ = logRev₁.reverse ++ suf ∧ log₂ = logRev₂.reverse ++ suf := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ dest _ _ _ _ _ _ _ _ _ _ logRev₁ logRev₂ log₁ log₂ _ h1 h2
    cases dest with
    | box _ _ _ => simp [runFromDest] at h1
    | exit _ =>
      simp only [runFromDest, Option.some.injEq, Prod.mk.injEq] at h1 h2
      exact ⟨[], by rw [← h1.2.2.2]; simp, by rw [← h2.2.2.2]; simp⟩
  | succ f1 ih =>
    intro fuel₂ dest vals₁ vals₂ out₁ out₂ s₁ s₂ s₁' s₂' c₁ c₂ logRev₁ logRev₂ log₁ log₂ hdest h1 h2
    cases dest with
    | exit _ =>
      simp only [runFromDest, Option.some.injEq, Prod.mk.injEq] at h1 h2
      exact ⟨[], by rw [← h1.2.2.2]; simp, by rw [← h2.2.2.2]; simp⟩
    | box i m c =>
      rcases hdest with ⟨rfl, bspec, o, hbi, hkind⟩
      cases fuel₂ with
      | zero => simp [runFromDest] at h2
      | succ f2 =>
        simp only [runFromDest, nth?_eq_getElem?, hbi, hkind] at h1 h2
        cases hai : w.afterBox[i]? with
        | none => simp [hai] at h1
        | some routes =>
          simp only [hai] at h1 h2
          cases hs1 : sem.stepGlobal o (splitAt (bspec.bypass.portCount 0) vals₁).2 s₁ with
          | none => simp [hs1] at h1
          | some r1 =>
            cases hs2 : sem.stepGlobal o (splitAt (bspec.bypass.portCount 0) vals₂).2 s₂ with
            | none => simp [hs2] at h2
            | some r2 =>
              simp only [hs1] at h1; simp only [hs2] at h2
              cases hrt : routes[Boundary.prodCase (BoxKind.op o).outBoundary 0 0]? with
              | none => simp [hrt] at h1
              | some optR =>
                cases optR with
                | none => simp [hrt] at h1
                | some nextRoute =>
                  simp only [hrt] at h1 h2
                  cases hrv1 : routeVals nextRoute ((splitAt (bspec.bypass.portCount 0) vals₁).1 ++ r1.1) with
                  | none => simp [hrv1] at h1
                  | some p1 =>
                    cases hrv2 : routeVals nextRoute ((splitAt (bspec.bypass.portCount 0) vals₂).1 ++ r2.1) with
                    | none => simp [hrv2] at h2
                    | some p2 =>
                      simp only [hrv1] at h1; simp only [hrv2] at h2
                      rw [routeVals_dest hrv1] at h1
                      rw [routeVals_dest hrv2] at h2
                      have hmem_rt : some nextRoute ∈ routes := List.mem_of_getElem? hrt
                      have hmem_routes : routes ∈ w.afterBox := List.mem_of_getElem? hai
                      have hnext_ok : match nextRoute.dest with
                          | .exit _ => True
                          | .box j m' _ => m' = 0 ∧ ∃ bs' o', w.boxes[j]? = some bs' ∧ bs'.kind = .op o' := by
                        have hu := hunt.2 routes hmem_routes nextRoute hmem_rt
                        have hb := hnobr i bspec o routes nextRoute hbi hkind hai hmem_rt
                        cases hd : nextRoute.dest with
                        | exit _ => trivial
                        | box j m' _ => rw [hd] at hu hb; exact ⟨hu, hb⟩
                      rcases ih hnext_ok h1 h2 with ⟨suf, hlog1, hlog2⟩
                      refine ⟨i :: suf, ?_, ?_⟩
                      · rw [hlog1, List.reverse_cons, List.append_assoc]; rfl
                      · rw [hlog2, List.reverse_cons, List.append_assoc]; rfl

/-- Extract the sub-trajectory starting at the first visit to an `.op` box `target` inside a run. -/
theorem runFromDest_split_at_op {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} (hunt : w.IsUntagged) :
    ∀ {fuel : Nat} {dest : Dest} {vals out : List (Tagged Val)} {s s' : State Part}
      {c : Nat} {logRev log : List Nat} {target : Nat},
      destIsUntagged dest →
      w.runFromDest sem asBool fuel dest vals s logRev = some (c, out, s', log) →
      target ∈ log → target ∉ logRev →
      ∃ fuel' c' vals' s_t suf,
        w.runFromDest sem asBool fuel' (.box target 0 c') vals' s_t [] = some (c, out, s', suf) ∧
        ∃ pre, log = logRev.reverse ++ pre ++ suf ∧ target ∉ pre := by
  intro fuel
  induction fuel with
  | zero =>
    intro dest _ _ _ _ _ logRev log target _ hrun hmem hnotrev
    cases dest with
    | box _ _ _ => simp [runFromDest] at hrun
    | exit _ =>
      simp only [runFromDest, Option.some.injEq, Prod.mk.injEq] at hrun
      rw [← hrun.2.2.2, List.mem_reverse] at hmem
      exact absurd hmem hnotrev
  | succ f ih =>
    intro dest vals out s s' c logRev log target hdest0 hrun hmem hnotrev
    cases dest with
    | exit _ =>
      simp only [runFromDest, Option.some.injEq, Prod.mk.injEq] at hrun
      rw [← hrun.2.2.2, List.mem_reverse] at hmem
      exact absurd hmem hnotrev
    | box i m c₀ =>
      dsimp only [destIsUntagged] at hdest0; subst hdest0
      by_cases hit : i = target
      · subst hit
        rcases runFromDest_log_shift (lr₂ := []) hrun with ⟨suf, hlg, hsuf⟩
        simp only [List.reverse_nil, List.nil_append] at hsuf
        exact ⟨f + 1, c₀, vals, s, suf, hsuf, [], by simpa using hlg, by simp⟩
      · have hnotrev' : target ∉ i :: logRev := fun hm => by
          cases List.mem_cons.mp hm with
          | inl h => exact hit h.symm
          | inr h => exact hnotrev h
        simp only [runFromDest, nth?_eq_getElem?] at hrun
        cases hb : w.boxes[i]? with
        | none => simp [hb] at hrun
        | some bs =>
          simp only [hb] at hrun
          cases ha : w.afterBox[i]? with
          | none => simp [ha] at hrun
          | some rts =>
            simp only [ha] at hrun
            cases hk : bs.kind with
            | op o =>
              simp only [hk] at hrun
              cases hs : sem.stepGlobal o (splitAt (bs.bypass.portCount 0) vals).2 s with
              | none => simp [hs] at hrun
              | some rs =>
                simp only [hs] at hrun
                cases hrt : rts[Boundary.prodCase (BoxKind.op o).outBoundary 0 0]? with
                | none => simp [hrt] at hrun
                | some optR =>
                  cases optR with
                  | none => simp [hrt] at hrun
                  | some nr =>
                    simp only [hrt] at hrun
                    cases hrv : routeVals nr ((splitAt (bs.bypass.portCount 0) vals).1 ++ rs.1) with
                    | none => simp [hrv] at hrun
                    | some pv =>
                      simp only [hrv] at hrun
                      rw [routeVals_dest hrv] at hrun
                      have hnr0 := hunt.2 rts (List.mem_of_getElem? ha) nr (List.mem_of_getElem? hrt)
                      rcases ih hnr0 hrun hmem hnotrev' with ⟨fl', c', vs', st', suf, hsuf, pre, hlg, hnp⟩
                      refine ⟨fl', c', vs', st', suf, hsuf, i :: pre, ?_, ?_⟩
                      · rw [hlg, List.reverse_cons]; simp [List.append_assoc]
                      · intro hm; cases List.mem_cons.mp hm with
                        | inl h => exact hit h.symm
                        | inr h => exact hnp h
            | branch bty =>
              simp only [hk] at hrun
              cases hbi : (splitAt (bs.bypass.portCount 0) vals).2 with
              | nil => simp [hbi] at hrun
              | cons v r =>
                cases r with
                | cons _ _ => simp [hbi] at hrun
                | nil =>
                  simp only [hbi] at hrun
                  cases hbo : asBool v with
                  | none => simp [hbo] at hrun
                  | some bv =>
                    simp only [hbo] at hrun
                    cases hrt : rts[Boundary.prodCase (BoxKind.branch (S := S) bty).outBoundary 0 (if bv then 0 else 1)]? with
                    | none => simp [hrt] at hrun
                    | some optR =>
                      cases optR with
                      | none => simp [hrt] at hrun
                      | some nr =>
                        simp only [hrt] at hrun
                        cases hrv : routeVals nr (splitAt (bs.bypass.portCount 0) vals).1 with
                        | none => simp [hrv] at hrun
                        | some pv =>
                          simp only [hrv] at hrun
                          rw [routeVals_dest hrv] at hrun
                          have hnr0 := hunt.2 rts (List.mem_of_getElem? ha) nr (List.mem_of_getElem? hrt)
                          rcases ih hnr0 hrun hmem hnotrev' with ⟨fl', c', vs', st', suf, hsuf, pre, hlg, hnp⟩
                          refine ⟨fl', c', vs', st', suf, hsuf, i :: pre, ?_, ?_⟩
                          · rw [hlg, List.reverse_cons]; simp [List.append_assoc]
                          · intro hm; cases List.mem_cons.mp hm with
                            | inl h => exact hit h.symm
                            | inr h => exact hnp h

/-- **Formal Proof of `NOTES.md` Observation N2**:
In an untagged Layer 2 wiring diagram (`IsUntagged`, 1-case bypasses) with no tests after
entering the compute ops (`NoBranchAfterOp`), if `iA` and `iX` are two `.op` boxes:
it is **impossible** to have:
- a `T` run visiting both `iA` and `iX`,
- an `FT` run visiting `iX` without visiting `iA`, and
- an `FF` run visiting `iA` without visiting `iX`.

Thus any 4-op realization of Lawrence Figure 5.7 with `2/2/2` dynamic ops (no duplication and
no speculation) MUST either add a later test or use a multi-case `Para_×` bypass tag! -/
theorem untagged_four_op_obstruction {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} (hunt : w.IsUntagged) (hnobr : w.NoBranchAfterOp)
    {iA iX : Nat} {bsA bsX : BoxSpec S} {oA oX : S.Op}
    (hA : w.boxes[iA]? = some bsA ∧ bsA.kind = .op oA)
    (hX : w.boxes[iX]? = some bsX ∧ bsX.kind = .op oX)
    {flT flFT flFF : Nat} {inT inFT inFF outT outFT outFF : List (Tagged Val)}
    {sT sFT sFF sT' sFT' sFF' : State Part} {cT cFT cFF : Nat} {logT logFT logFF : List Nat}
    (hrunT : w.exec sem asBool flT 0 inT sT = some (cT, outT, sT', logT))
    (hrunFT : w.exec sem asBool flFT 0 inFT sFT = some (cFT, outFT, sFT', logFT))
    (hrunFF : w.exec sem asBool flFF 0 inFF sFF = some (cFF, outFF, sFF', logFF))
    (hT_A : iA ∈ logT) (hT_X : iX ∈ logT)
    (hFT_X : iX ∈ logFT) (hFT_noA : iA ∉ logFT)
    (hFF_A : iA ∈ logFF) (hFF_noX : iX ∉ logFF) : False := by
  have hexec_dest : ∀ {fl : Nat} {inV outV : List (Tagged Val)} {s s' : State Part}
      {c : Nat} {lg : List Nat},
      w.exec sem asBool fl 0 inV s = some (c, outV, s', lg) →
      ∃ d vs, destIsUntagged d ∧
        w.runFromDest sem asBool fl d vs s [] = some (c, outV, s', lg) := by
    intro fl inV outV s s' c lg h
    simp only [exec, nth?_eq_getElem?] at h
    cases he : w.entry[0]? with
    | none => simp [he] at h
    | some optE =>
      cases optE with
      | none => simp [he] at h
      | some er =>
        simp only [he] at h
        cases hrv : routeVals er inV with
        | none => simp [hrv] at h
        | some pv =>
          simp only [hrv] at h
          rw [routeVals_dest hrv] at h
          exact ⟨er.dest, pv.2, hunt.1 er (List.mem_of_getElem? he), h⟩
  rcases hexec_dest hrunT with ⟨dT, vsT, hdT0, hrT⟩
  rcases hexec_dest hrunFT with ⟨dFT, vsFT, hdFT0, hrFT⟩
  rcases hexec_dest hrunFF with ⟨dFF, vsFF, hdFF0, hrFF⟩
  -- Split T at first visit to iA, and also at first visit to iX
  rcases runFromDest_split_at_op hunt hdT0 hrT hT_A (by simp) with
    ⟨flTA, cTA, vsTA, sTA, sufTA, hTA, preTA, hlogT_A, hnoA_pre⟩
  rcases runFromDest_split_at_op hunt hdT0 hrT hT_X (by simp) with
    ⟨flTX, cTX, vsTX, sTX, sufTX, hTX, preTX, hlogT_X, hnoX_pre⟩
  -- Split FT at iX and FF at iA
  rcases runFromDest_split_at_op hunt hdFT0 hrFT hFT_X (by simp) with
    ⟨flFTX, cFTX, vsFTX, sFTX, sufFTX, hFTX, preFTX, hlogFT_X, _⟩
  rcases runFromDest_split_at_op hunt hdFF0 hrFF hFF_A (by simp) with
    ⟨flFFA, cFFA, vsFFA, sFFA, sufFFA, hFFA, preFFA, hlogFF_A, _⟩
  -- Compare deterministic suffixes from iA (T vs FF) and from iX (T vs FT)
  have hc_irrel : ∀ {fl : Nat} {i m c₁ c₂ : Nat} {vs : List (Tagged Val)} {s : State Part} {lr : List Nat},
      w.runFromDest sem asBool fl (.box i m c₁) vs s lr =
      w.runFromDest sem asBool fl (.box i m c₂) vs s lr := by
    intro fl; cases fl <;> intros <;> rfl
  have hdetA : sufTA = sufFFA := by
    have h1 := untagged_op_suffix_det hunt hnobr (dest := .box iA 0 cTA)
      ⟨rfl, bsA, oA, hA.1, hA.2⟩ hTA
      (by rw [hc_irrel (c₂ := cFFA)]; exact hFFA)
    rcases h1 with ⟨sf, h1, h2⟩
    simp at h1 h2; rw [h1, h2]
  have hdetX : sufTX = sufFTX := by
    have h1 := untagged_op_suffix_det hunt hnobr (dest := .box iX 0 cTX)
      ⟨rfl, bsX, oX, hX.1, hX.2⟩ hTX
      (by rw [hc_irrel (c₂ := cFTX)]; exact hFTX)
    rcases h1 with ⟨sf, h1, h2⟩
    simp at h1 h2; rw [h1, h2]
  -- On path T: either iX ∈ sufTA (so iX ∈ sufFFA ⊆ logFF!) or iX ∈ preTA
  simp only [List.reverse_nil, List.nil_append] at hlogT_A hlogT_X hlogFT_X hlogFF_A
  rw [hlogT_A, List.mem_append] at hT_X
  cases hT_X with
  | inr hX_in_sufA =>
    rw [hdetA] at hX_in_sufA
    exact hFF_noX (hlogFF_A ▸ List.mem_append_right _ hX_in_sufA)
  | inl hX_in_preA =>
    -- iX occurs in preTA (before iA!), so preTX.length < preTA.length, hence iA ∉ preTX, hence iA ∈ sufTX!
    have hnoA_preTX : iA ∉ preTX := by
      have heq_lists : preTA ++ sufTA = preTX ++ sufTX := hlogT_A.symm.trans hlogT_X
      have hlen_lt : preTX.length < preTA.length := by
        cases Nat.lt_or_ge preTX.length preTA.length with
        | inl hlt => exact hlt
        | inr hle =>
          have hpref : preTA = preTX.take preTA.length := by
            have := congrArg (List.take preTA.length) heq_lists
            simpa [List.take_append_of_le_length hle] using this
          rw [hpref] at hX_in_preA
          exact False.elim (hnoX_pre (List.mem_of_mem_take hX_in_preA))
      have hpref2 : preTX = preTA.take preTX.length := by
        have := congrArg (List.take preTX.length) heq_lists
        simpa [List.take_append_of_le_length (Nat.le_of_lt hlen_lt)] using this.symm
      intro hA_in
      rw [hpref2] at hA_in
      exact hnoA_pre (List.mem_of_mem_take hA_in)
    rw [hlogT_X, List.mem_append] at hT_A
    cases hT_A with
    | inl h => exact hnoA_preTX h
    | inr hA_in_sufX =>
      rw [hdetX] at hA_in_sufX
      exact hFT_noA (hlogFT_X ▸ List.mem_append_right _ hA_in_sufX)

end ObservationN2

end WiringDiagram

end Sonatina
