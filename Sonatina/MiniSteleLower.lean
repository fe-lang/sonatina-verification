import Sonatina.MiniSteleSound
import Sonatina.Scoped
import Sonatina.LoopForms

/-!
# The diagram of a MiniStele statement

`lower n s` is the Layer 2 diagram of a statement: the lowering of its region in the order of
the table, with the fuel of the depth of the statement.

- `compile_scoped`: the region of each statement is in scope (`Region.ScopedAt`).
- `lower_total`: each statement has a diagram.
- `lower_runs` and `lower_stops`: a statement with a result gives a run of the diagram to
  exit `0` with the local variables and the storage of the result, and a statement that
  reverts gives a run of the diagram that stops.
-/

set_option autoImplicit false

namespace Sonatina.MiniStele

open Sonatina.Region

/-- The diagram of a statement on `n` local variables. -/
def lower (n : Nat) (s : SStmt) : Option (WiringDiagram evmSig) :=
  lowerRegion (tableCfg EvmTy.word) (s.depth + 1) [] (compile n s)

/-! ### References of a builder -/

theorem length_argRefs (n : Nat) : (argRefs n).length = n := by
  show ((Ctx.argsFrom 0 (List.replicate n EvmTy.word)).map Prod.fst).length = n
  rw [List.length_map, Ctx.length_argsFrom, List.length_replicate]

theorem length_resRefs (u : NodeId) (n : Nat) : (resRefs u n).length = n := by
  show ((Ctx.resFrom u 0 (List.replicate n EvmTy.word)).map Prod.fst).length = n
  rw [List.length_map, Ctx.length_resFrom, List.length_replicate]

theorem argRefs_bound {n : Nat} {ref : ValRef} (h : ref ∈ argRefs n) :
    ∃ i, i < n ∧ ref = .arg i := by
  obtain ⟨i, hi, hr⟩ := Ctx.argsFrom_bound h
  rw [List.length_replicate, Nat.zero_add] at hi
  exact ⟨i, hi, hr⟩

theorem resRefs_bound {u : NodeId} {n : Nat} {ref : ValRef} (h : ref ∈ resRefs u n) :
    ∃ q, q < n ∧ ref = .res u q := by
  obtain ⟨q, hq, hr⟩ := Ctx.resFrom_bound h
  rw [List.length_replicate, Nat.zero_add] at hq
  exact ⟨q, hq, hr⟩

theorem mem_update {α : Type} : ∀ {xs : List α} {i : Nat} {v x : α},
    x ∈ update xs i v → x ∈ xs ∨ x = v
  | [], _, _, _, h => by cases h
  | _ :: _, 0, _, _, h =>
      (List.mem_cons.mp h).elim .inr fun h' => .inl (List.mem_cons_of_mem _ h')
  | _ :: _, _ + 1, _, _, h =>
      (List.mem_cons.mp h).elim (fun h' => .inl (h' ▸ List.mem_cons_self ..)) fun h' =>
        (mem_update h').elim (fun h'' => .inl (List.mem_cons_of_mem _ h'')) .inr

theorem forall_mem_one {P : ValRef → Prop} {x : ValRef} (hx : P x) : ∀ ref ∈ [x], P ref :=
  fun _ href => List.mem_singleton.mp href ▸ hx

theorem forall_mem_two {P : ValRef → Prop} {x y : ValRef} (hx : P x) (hy : P y) :
    ∀ ref ∈ [x, y], P ref :=
  fun ref href => (List.mem_cons.mp href).elim (fun h => h ▸ hx) (forall_mem_one hy ref)

/-- The table of a builder is in scope with sub-regions to depth `d`, and its `n` local
variables are references of the table. -/
structure Builder.Scoped (d n : Nat) (b : Builder) : Prop where
  table : TableScoped (ScopedAt d) n b.nodes
  vars : ∀ ref ∈ b.vars, RefIn n b.nodes b.nodes.length ref
  length : b.vars.length = n

section Scope

variable {d n : Nat}

theorem init_scoped (d n : Nat) : (Builder.init n).Scoped d n where
  table := fun u nd h => by
    have h' : ([] : List (Node evmSig))[u]? = some nd := h
    rw [List.getElem?_nil] at h'
    cases h'
  vars := fun ref href => by
    obtain ⟨i, hi, rfl⟩ := argRefs_bound href
    exact hi
  length := length_argRefs n

theorem emit_scoped {b : Builder} {es : List EvmEff}
    {node : List (EvmEff × EffRef EvmEff) → Node evmSig} (hb : b.Scoped d n)
    (hform : (node (es.map fun e => (e, effRef b.effs e))).Form (ScopedAt d))
    (hrefs : ∀ ref ∈ (node (es.map fun e => (e, effRef b.effs e))).valInputs,
      RefIn n b.nodes b.nodes.length ref) :
    (b.emit es node).Scoped d n where
  table := hb.table.snoc hform hrefs
  vars := fun ref href =>
    (hb.vars ref href).of_isPrefix (emit_prefix ..) (emit_prefix ..).length_le
  length := hb.length

/-- The first output of a new node with an output is a reference of the table. -/
theorem emit_next {b : Builder} {es : List EvmEff}
    {node : List (EvmEff × EffRef EvmEff) → Node evmSig}
    (harity : 0 < (node (es.map fun e => (e, effRef b.effs e))).arity) :
    RefIn n (b.emit es node).nodes (b.emit es node).nodes.length b.next := by
  refine ⟨?_, _, getElem?_of_prefix (List.prefix_refl _), harity⟩
  rw [emit_length]
  exact Nat.lt_succ_self _

theorem op_scoped {b : Builder} {o : EvmOp} {vs : List ValRef} (hb : b.Scoped d n)
    (hlen : vs.length = (evmSig.inVals o).length)
    (hvs : ∀ ref ∈ vs, RefIn n b.nodes b.nodes.length ref) : (b.op o vs).Scoped d n :=
  emit_scoped hb hlen hvs

theorem op_next {b : Builder} {o : EvmOp} {vs : List ValRef}
    (harity : 0 < (evmSig.outVals o).length) :
    RefIn n (b.op o vs).nodes (b.op o vs).nodes.length b.next :=
  emit_next harity

theorem forall_mem_nil {P : ValRef → Prop} : ∀ ref ∈ ([] : List ValRef), P ref :=
  fun _ h => by cases h

/-- One operation with an output: the table is in scope, and the first output is a reference
of the table. -/
theorem value_scoped {b : Builder} {o : EvmOp} {vs : List ValRef} (hb : b.Scoped d n)
    (hlen : vs.length = (evmSig.inVals o).length) (harity : 0 < (evmSig.outVals o).length)
    (hvs : ∀ ref ∈ vs, RefIn n b.nodes b.nodes.length ref) :
    (b.op o vs).Scoped d n ∧ RefIn n (b.op o vs).nodes (b.op o vs).nodes.length b.next :=
  ⟨op_scoped hb hlen hvs, op_next harity⟩

theorem const_scoped {b : Builder} (hb : b.Scoped d n) (k : Nat) :
    (b.op (.const k) []).Scoped d n ∧
      RefIn n (b.op (.const k) []).nodes (b.op (.const k) []).nodes.length b.next :=
  value_scoped hb rfl Nat.zero_lt_one forall_mem_nil

/-- A `select` of one word: the table is in scope, and its output is a reference of the
table. -/
theorem select_scoped {b : Builder} {c t f : ValRef} (hb : b.Scoped d n)
    (hc : RefIn n b.nodes b.nodes.length c) (ht : RefIn n b.nodes b.nodes.length t)
    (hf : RefIn n b.nodes b.nodes.length f) :
    (b.select c t f).Scoped d n ∧
      RefIn n (b.select c t f).nodes (b.select c t f).nodes.length b.next := by
  have hform : (Node.select (S := evmSig) [EvmTy.word] c [t] [f]).Form (ScopedAt d) :=
    ⟨rfl, rfl⟩
  have hrefs : ∀ ref ∈ (Node.select (S := evmSig) [EvmTy.word] c [t] [f]).valInputs,
      RefIn n b.nodes b.nodes.length ref := fun ref href =>
    (List.mem_cons.mp href).elim (fun h => h ▸ hc) (forall_mem_two ht hf ref)
  exact ⟨emit_scoped (es := []) (node := fun _ => .select [.word] c [t] [f]) hb hform hrefs,
    emit_next (es := []) (node := fun _ => .select [.word] c [t] [f]) Nat.zero_lt_one⟩

theorem region_scoped {b : Builder} {es : List EvmEff} {outs : List ValRef}
    (hb : b.Scoped d n) (houts : ∀ ref ∈ outs, RefIn n b.nodes b.nodes.length ref) :
    ScopedAt (d + 1) (b.region n es outs) := by
  refine ⟨?_, ?_⟩
  · show TableScoped (ScopedAt d) (List.replicate n EvmTy.word).length b.nodes
    rw [List.length_replicate]
    exact hb.table
  · show ∀ ref ∈ outs, RefIn (List.replicate n EvmTy.word).length b.nodes b.nodes.length ref
    rw [List.length_replicate]
    exact houts

theorem region_inVals (b : Builder) (n : Nat) (es : List EvmEff) (outs : List ValRef) :
    (b.region n es outs).inVals.length = n :=
  List.length_replicate ..

theorem gamma_scoped {b : Builder} {c : ValRef} {es : List EvmEff} {brT brF : Region evmSig}
    (hb : b.Scoped d n) (hc : RefIn n b.nodes b.nodes.length c) (hT : ScopedAt d brT)
    (hF : ScopedAt d brF) (hiT : brT.inVals.length = n) (hiF : brF.inVals.length = n)
    (hout : brF.outVals.length = brT.outVals.length) : (b.gamma c es brT brF).Scoped d n :=
  emit_scoped hb
    ⟨brT, brF, rfl, rfl, hb.length.trans hiT.symm, hb.length.trans hiF.symm, hout, hT, hF⟩
    fun ref href => (List.mem_cons.mp href).elim (fun h => h ▸ hc) (hb.vars ref)

/-- An output of a `gamma` below the number of the outputs of its branches is a reference of
the table. -/
theorem gamma_res {b : Builder} {c : ValRef} {es : List EvmEff} {brT brF : Region evmSig}
    {q : Nat} (hq : q < brT.outVals.length) :
    RefIn n (b.gamma c es brT brF).nodes (b.gamma c es brT brF).nodes.length
      (.res b.nodes.length q) := by
  refine ⟨?_, _, getElem?_of_prefix (List.prefix_refl _), hq⟩
  rw [show (b.gamma c es brT brF).nodes.length = b.nodes.length + 1 from emit_length ..]
  exact Nat.lt_succ_self _

theorem gammaVars_scoped {b : Builder} {c : ValRef} {es : List EvmEff}
    {brT brF : Region evmSig} (hg : (b.gamma c es brT brF).Scoped d n)
    (hout : brT.outVals.length = n) :
    ((b.gamma c es brT brF).withVars (resRefs b.nodes.length n)).Scoped d n where
  table := hg.table
  vars := fun ref href => by
    obtain ⟨q, hq, rfl⟩ := resRefs_bound href
    exact gamma_res (by rw [hout]; exact hq)
  length := length_resRefs _ _

theorem binNodes_scoped {op : SBinOp} {x y : ValRef} {b : Builder} (hb : b.Scoped d n)
    (hx : RefIn n b.nodes b.nodes.length x) (hy : RefIn n b.nodes b.nodes.length y) :
    (binNodes op x y b).1.Scoped d n ∧
      RefIn n (binNodes op x y b).1.nodes (binNodes op x y b).1.nodes.length
        (binNodes op x y b).2 := by
  have hin : ([x, y] : List ValRef).length = (evmSig.inVals op.op).length := by
    cases op <;> rfl
  have hout : 0 < (evmSig.outVals op.op).length := by
    cases op <;> exact Nat.zero_lt_one
  cases ht : op.isTotal with
  | true =>
    rw [binNodes_total ht]
    exact ⟨op_scoped hb hin (forall_mem_two hx hy), op_next hout⟩
  | false =>
    rw [binNodes_guarded ht]
    have hb₁ : (b.op .assertNonZero [y]).Scoped d n := op_scoped hb rfl (forall_mem_one hy)
    have hpre := op_prefix b .assertNonZero [y]
    exact ⟨op_scoped hb₁ hin (forall_mem_two (hx.of_isPrefix hpre hpre.length_le)
      (hy.of_isPrefix hpre hpre.length_le)), op_next hout⟩

theorem loopRegion_scoped {es : List EvmEff} {round : Region evmSig}
    (hround : ScopedAt d round) (hin : round.inVals.length = n)
    (hout : round.outVals.length = n + 1) : ScopedAt (d + 1) (loopRegion n es round) := by
  have hlen : (loopRegion n es round).inVals.length = n := List.length_replicate ..
  refine ⟨?_, ?_⟩
  · intro u nd hnd
    have hnd' : [Node.theta (argRefs n) (es.map fun e => (e, EffRef.entry e)) round][u]? =
        some nd := hnd
    cases u with
    | zero =>
      injection hnd' with hnd'
      subst hnd'
      refine ⟨⟨(length_argRefs n).trans hin.symm, by rw [hin]; exact hout, hround⟩, ?_⟩
      intro ref href
      obtain ⟨i, hi, rfl⟩ := argRefs_bound href
      show i < (loopRegion n es round).inVals.length
      rw [hlen]
      exact hi
    | succ u =>
      rw [List.getElem?_cons_succ, List.getElem?_nil] at hnd'
      cases hnd'
  · intro ref href
    obtain ⟨q, hq, rfl⟩ := resRefs_bound href
    exact ⟨Nat.zero_lt_one, _, rfl, by show q < round.inVals.length; rw [hin]; exact hq⟩

theorem skipRegion_scoped (d n : Nat) (es : List EvmEff) :
    ScopedAt (d + 1) (skipRegion n es) := by
  refine ⟨?_, ?_⟩
  · intro u nd hnd
    have hnd' : ([] : List (Node evmSig))[u]? = some nd := hnd
    rw [List.getElem?_nil] at hnd'
    cases hnd'
  · intro ref href
    obtain ⟨i, hi, rfl⟩ := argRefs_bound href
    show i < (List.replicate n EvmTy.word).length
    rw [List.length_replicate]
    exact hi

/-- The nodes of an expression are in scope, and its value is a reference of the table. -/
theorem compileSExpr_scoped (e : SExpr) :
    ∀ (d n : Nat) (b : Builder), e.depth ≤ d → b.Scoped d n →
      (compileSExpr e b).1.Scoped d n ∧
        RefIn n (compileSExpr e b).1.nodes (compileSExpr e b).1.nodes.length
          (compileSExpr e b).2 := by
  induction e with
  | lit k =>
    intro d n b _ hb
    exact const_scoped hb k
  | var v =>
    intro d n b _ hb
    cases h : nth? b.vars v with
    | some ref =>
      rw [compileSExpr_var_some h]
      rw [nth?_eq_getElem?] at h
      exact ⟨hb, hb.vars ref (List.mem_of_getElem? h)⟩
    | none =>
      rw [compileSExpr_var_none h]
      exact const_scoped hb 0
  | bin op l r ihl ihr =>
    intro d n b hd hb
    obtain ⟨hdl, hdr⟩ := Nat.max_le.mp (show max l.depth r.depth ≤ d from hd)
    obtain ⟨hb₁, hr₁⟩ := ihl d n b hdl hb
    obtain ⟨hb₂, hr₂⟩ := ihr d n _ hdr hb₁
    have hpre := compileSExpr_prefix r (compileSExpr l b).1
    exact binNodes_scoped hb₂ (hr₁.of_isPrefix hpre hpre.length_le) hr₂
  | ite c t f ihc iht ihf =>
    intro d n b hd hb
    obtain ⟨hdc, hd₂⟩ := Nat.max_le.mp
      (show max c.depth (max t.depth f.depth + 1) ≤ d from hd)
    obtain ⟨hb₀, hr₀⟩ := ihc d n b hdc hb
    cases hp : (t.isPure && f.isPure) with
    | true =>
      rw [compileSExpr_ite_pure hp]
      obtain ⟨hdt, hdf⟩ := Nat.max_le.mp (Nat.le_of_succ_le hd₂)
      obtain ⟨hb₁, hr₁⟩ := iht d n _ hdt hb₀
      obtain ⟨hb₂, hr₂⟩ := ihf d n _ hdf hb₁
      have hp₁ := compileSExpr_prefix t (compileSExpr c b).1
      have hp₂ := compileSExpr_prefix f (compileSExpr t (compileSExpr c b).1).1
      exact select_scoped hb₂ (hr₀.of_isPrefix (hp₁.trans hp₂) (hp₁.trans hp₂).length_le)
        (hr₁.of_isPrefix hp₂ hp₂.length_le) hr₂
    | false =>
      rw [compileSExpr_ite_gamma hp hb.length]
      cases d with
      | zero => exact absurd hd₂ (Nat.not_succ_le_zero _)
      | succ d' =>
        obtain ⟨hdt, hdf⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ hd₂)
        obtain ⟨hT, hrT⟩ := iht d' n (.init n) hdt (init_scoped d' n)
        obtain ⟨hF, hrF⟩ := ihf d' n (.init n) hdf (init_scoped d' n)
        exact ⟨gamma_scoped hb₀ hr₀ (region_scoped hT (forall_mem_one hrT))
            (region_scoped hF (forall_mem_one hrF)) (region_inVals ..) (region_inVals ..) rfl,
          emit_next Nat.zero_lt_one⟩
  | callvalue =>
    intro d n b _ hb
    exact value_scoped (o := .callvalue) (vs := []) hb rfl Nat.zero_lt_one forall_mem_nil
  | sload k =>
    intro d n b _ hb
    exact value_scoped (o := .sload k) (vs := []) hb rfl Nat.zero_lt_one forall_mem_nil
  | aload base len idx ih =>
    intro d n b hd hb
    obtain ⟨hb₀, hr₀⟩ := ih d n b hd hb
    exact value_scoped (o := .aload base len) hb₀ rfl Nat.zero_lt_one (forall_mem_one hr₀)

/-- The nodes of a statement are in scope. -/
theorem compileSStmt_scoped (s : SStmt) :
    ∀ (d n : Nat) (b : Builder), s.depth ≤ d → b.Scoped d n → (compileSStmt s b).Scoped d n := by
  induction s with
  | skip => intro d n b _ hb; exact hb
  | assign v e =>
    intro d n b hd hb
    obtain ⟨hb', hr⟩ := compileSExpr_scoped e d n b hd hb
    exact ⟨hb'.table,
      fun ref href => (mem_update href).elim (hb'.vars ref) fun h => h ▸ hr,
      (length_update ..).trans hb'.length⟩
  | sstore k e =>
    intro d n b hd hb
    obtain ⟨hb', hr⟩ := compileSExpr_scoped e d n b hd hb
    exact op_scoped hb' rfl (forall_mem_one hr)
  | astore base len idx e =>
    intro d n b hd hb
    obtain ⟨hdi, hde⟩ := Nat.max_le.mp (show max idx.depth e.depth ≤ d from hd)
    obtain ⟨hb₁, hr₁⟩ := compileSExpr_scoped idx d n b hdi hb
    obtain ⟨hb₂, hr₂⟩ := compileSExpr_scoped e d n _ hde hb₁
    have hpre := compileSExpr_prefix e (compileSExpr idx b).1
    exact op_scoped hb₂ rfl (forall_mem_two (hr₁.of_isPrefix hpre hpre.length_le) hr₂)
  | require c =>
    intro d n b hd hb
    obtain ⟨hb', hr⟩ := compileSExpr_scoped c d n b hd hb
    exact op_scoped hb' rfl (forall_mem_one hr)
  | seq s₁ s₂ ih₁ ih₂ =>
    intro d n b hd hb
    obtain ⟨hd₁, hd₂⟩ := Nat.max_le.mp (show max s₁.depth s₂.depth ≤ d from hd)
    exact ih₂ d n _ hd₂ (ih₁ d n b hd₁ hb)
  | ifElse c t f iht ihf =>
    intro d n b hd hb
    rw [compileSStmt_ifElse c t f b hb.length]
    obtain ⟨hdc, hd₂⟩ := Nat.max_le.mp
      (show max c.depth (max t.depth f.depth + 1) ≤ d from hd)
    cases d with
    | zero => exact absurd hd₂ (Nat.not_succ_le_zero _)
    | succ d' =>
      obtain ⟨hdt, hdf⟩ := Nat.max_le.mp (Nat.le_of_succ_le_succ hd₂)
      obtain ⟨hb₀, hr₀⟩ := compileSExpr_scoped c (d' + 1) n b hdc hb
      have hT := iht d' n (.init n) hdt (init_scoped d' n)
      have hF := ihf d' n (.init n) hdf (init_scoped d' n)
      exact gammaVars_scoped
        (gamma_scoped hb₀ hr₀ (region_scoped hT hT.vars) (region_scoped hF hF.vars)
          (region_inVals ..) (region_inVals ..) (hF.length.trans hT.length.symm))
        hT.length
  | whileLoop c body ihb =>
    intro d n b hd hb
    rw [compileSStmt_while c body b hb.length]
    obtain ⟨hdc, hd₂⟩ := Nat.max_le.mp
      (show max c.depth (max c.depth body.depth + 2) ≤ d from hd)
    cases d with
    | zero => exact absurd hd₂ (Nat.not_succ_le_zero _)
    | succ d₁ =>
      cases d₁ with
      | zero => exact absurd (Nat.le_of_succ_le_succ hd₂) (Nat.not_succ_le_zero _)
      | succ d₂ =>
        obtain ⟨hdc₂, hdb₂⟩ := Nat.max_le.mp
          (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hd₂))
        obtain ⟨hb₀, hr₀⟩ := compileSExpr_scoped c (d₂ + 1 + 1) n b hdc hb
        have hB := ihb d₂ n (.init n) hdb₂ (init_scoped d₂ n)
        obtain ⟨hR, hrR⟩ := compileSExpr_scoped c d₂ n _ hdc₂ hB
        have hround := region_scoped (es := unionEffs c.effs body.effs) hR
          (outs := (compileSExpr c (compileSStmt body (.init n))).2 ::
            (compileSExpr c (compileSStmt body (.init n))).1.vars)
          fun ref href => (List.mem_cons.mp href).elim (fun h => h ▸ hrR) (hR.vars ref)
        exact gammaVars_scoped
          (gamma_scoped hb₀ hr₀
            (loopRegion_scoped hround (region_inVals ..)
              (by show (_ :: _).length = _; rw [List.length_cons, hR.length]))
            (skipRegion_scoped _ n _) (List.length_replicate ..) (List.length_replicate ..)
            ((length_argRefs n).trans (length_resRefs 0 n).symm))
          (length_resRefs 0 n)

/-- The region of a statement is in scope. -/
theorem compile_scoped (n : Nat) (s : SStmt) : ScopedAt (s.depth + 1) (compile n s) := by
  have hb := compileSStmt_scoped s s.depth n (.init n) (Nat.le_refl _) (init_scoped _ n)
  exact region_scoped hb hb.vars

end Scope

/-! ### The diagram and its runs -/

/-- Each statement has a diagram. -/
theorem lower_total (n : Nat) (s : SStmt) : ∃ w, lower n s = some w := by
  obtain ⟨w, hw, _⟩ := lowerRegion_total (tableCfg EvmTy.word) (fun _ => rfl) _ _
    (compile_scoped n s) []
  exact ⟨w, hw⟩

/-- A statement with a result gives a run of its diagram to exit `0`, with the local variables
and the storage of the result. -/
theorem lower_runs {cv : Nat} {s : SStmt} {env env' : List Nat} {σ σ' : Store}
    {w : WiringDiagram evmSig} (h : ExecSStmt cv s env σ (some (env', σ')))
    (hw : lower env.length s = some w) :
    w.Runs (evmOpSem cv) evmAsBool 0 (env.map word) (stateOf σ) 0 (env'.map word)
      (stateOf σ') :=
  lowerRegion_runs (evmOpSem_outArity cv) hw
    (by rw [List.length_map]; exact (List.length_replicate ..).symm) (compile_sound h)

/-- A statement that reverts gives a run of its diagram that stops. -/
theorem lower_stops {cv : Nat} {s : SStmt} {env : List Nat} {σ : Store}
    {w : WiringDiagram evmSig} (h : ExecSStmt cv s env σ none)
    (hw : lower env.length s = some w) :
    w.Stops (evmOpSem cv) evmAsBool 0 (env.map word) (stateOf σ) :=
  lowerRegion_stops (evmOpSem_outArity cv) hw
    (by rw [List.length_map]; exact (List.length_replicate ..).symm) (compile_sound h)

end Sonatina.MiniStele
