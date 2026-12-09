import Sonatina.Motion

/-!
# Regions in scope, and the totality of the lowering

A region is in scope (`Region.ScopedAt`) when, in the order of its table,

- each value reference of a node is an argument of the region or an output of a node before
  it, at a place below the number of the outputs of that node (`RefIn`, `Node.arity`);
- each node has the number of inputs and outputs that its form needs, with sub-regions in
  scope (`Node.Form`);
- each output value of the region is an argument or an output of a node.

`Region.lowerRegion_total` is the totality of the lowering on these regions: a region in scope
to depth `d` has a diagram at the fuel `d` when the schedule of the lowering is the order of
the table. The diagram has an entry route to a box or to exit `0`
(`WiringDiagram.Enters`), so it is an argument of each control combinator.
-/

set_option autoImplicit false

namespace Sonatina

namespace WiringDiagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-! ### Entry routes -/

/-- The diagram has an entry route from the input case `0`, to exit `0` or to a box. -/
def Enters (w : WiringDiagram S) : Prop :=
  ∃ r, w.entry[0]? = some (some r) ∧ (r.dest = .exit 0 ∨ ∃ i m c, r.dest = .box i m c)

/-- The diagram has an entry route from the input case `0` to a box. -/
def EntersBox (w : WiringDiagram S) : Prop :=
  ∃ r i m c, w.entry[0]? = some (some r) ∧ r.dest = .box i m c

theorem EntersBox.enters {w : WiringDiagram S} (h : w.EntersBox) : w.Enters := by
  obtain ⟨r, i, m, c, he, hd⟩ := h
  exact ⟨r, he, .inr ⟨i, m, c, hd⟩⟩

theorem wire_enters (inTys outTys : List Ty) (portSrc : List Nat) :
    (wire (S := S) inTys outTys portSrc).Enters :=
  ⟨⟨.exit 0, portSrc⟩, rfl, .inl rfl⟩

theorem opBox_entersBox (o : S.Op) (passTys : List Ty) : (opBox o passTys).EntersBox :=
  ⟨_, 0, 0, 0, rfl, rfl⟩

theorem branch_entersBox (boolTy : Ty) (passTys : List Ty) :
    (branch (S := S) boolTy passTys).EntersBox :=
  ⟨_, 0, 0, 0, rfl, rfl⟩

theorem redirect_dest_exit {next : WireRoute} {g : Nat → Nat} {r : WireRoute}
    (h : r.dest = .exit 0) : (WireRoute.redirect next g r).dest = next.dest := by
  simp only [WireRoute.redirect, h]

theorem redirect_dest_box {next : WireRoute} {g : Nat → Nat} {r : WireRoute} {i m c : Nat}
    (h : r.dest = .box i m c) : (WireRoute.redirect next g r).dest = .box i m c := by
  simp only [WireRoute.redirect, h]

theorem mapExit_dest_box {g : Nat → Nat} {r : WireRoute} {i m c : Nat}
    (h : r.dest = .box i m c) : (WireRoute.mapExit g r).dest = .box i m c := by
  simp only [WireRoute.mapExit, h]

/-- The composition of two diagrams with entry routes, its entry route, and its first output
case. -/
theorem seq_entry {w₁ w₂ : WiringDiagram S} {r₁ r₂ : WireRoute}
    (h₁ : w₁.entry[0]? = some (some r₁)) (h₂ : w₂.entry[0]? = some (some r₂)) :
    ∃ w, seq w₁ w₂ = some w ∧
      w.entry[0]? =
        some (some (WireRoute.redirect (r₂.shift w₁.boxes.length) Nat.succ r₁)) ∧
      w.outerOut = w₂.outerOut.take 1 ++ w₁.outerOut.drop 1 := by
  refine ⟨seqWith r₂ w₁ w₂, ?_, ?_, rfl⟩
  · unfold seq
    rw [nth?_eq_getElem?, h₂]
  · show (w₁.entry.map (Option.map (WireRoute.redirect (r₂.shift w₁.boxes.length)
      Nat.succ)))[0]? = _
    rw [List.getElem?_map, h₁]
    rfl

theorem seq_enters {w₁ w₂ : WiringDiagram S} (h₁ : w₁.Enters) (h₂ : w₂.Enters) :
    ∃ w, seq w₁ w₂ = some w ∧ w.Enters ∧
      w.outerOut = w₂.outerOut.take 1 ++ w₁.outerOut.drop 1 := by
  obtain ⟨r₁, he₁, hd₁⟩ := h₁
  obtain ⟨r₂, he₂, hd₂⟩ := h₂
  obtain ⟨w, hw, hew, hout⟩ := seq_entry he₁ he₂
  refine ⟨w, hw, ⟨_, hew, ?_⟩, hout⟩
  rcases hd₁ with hd₁ | ⟨i, m, c, hd₁⟩
  · rw [redirect_dest_exit hd₁]
    rcases hd₂ with hd₂ | ⟨i, m, c, hd₂⟩
    · exact .inl (by show r₂.dest.shift _ = _; rw [hd₂]; rfl)
    · exact .inr ⟨i + w₁.boxes.length, m, c, by show r₂.dest.shift _ = _; rw [hd₂]; rfl⟩
  · exact .inr ⟨i, m, c, redirect_dest_box hd₁⟩

theorem seq_entersBox {w₁ w₂ : WiringDiagram S} (h₁ : w₁.Enters) (h₂ : w₂.Enters)
    (hb : w₁.EntersBox ∨ w₂.EntersBox) : ∃ w, seq w₁ w₂ = some w ∧ w.EntersBox := by
  obtain ⟨r₁, he₁, hd₁⟩ := h₁
  obtain ⟨r₂, he₂, hd₂⟩ := h₂
  obtain ⟨w, hw, hew, _⟩ := seq_entry he₁ he₂
  refine ⟨w, hw, ?_⟩
  rcases hd₁ with hd₁ | ⟨i, m, c, hd₁⟩
  · rcases hb with ⟨r, i, m, c, he, hd⟩ | ⟨r, i, m, c, he, hd⟩
    · rw [he₁] at he
      injection he with he
      injection he with he
      subst he
      rw [hd₁] at hd
      cases hd
    · rw [he₂] at he
      injection he with he
      injection he with he
      subst he
      exact ⟨_, i + w₁.boxes.length, m, c, hew, by
        rw [redirect_dest_exit hd₁]
        show r₂.dest.shift _ = _
        rw [hd]
        rfl⟩
  · exact ⟨_, i, m, c, hew, redirect_dest_box hd₁⟩

theorem mapExits_entersBox (g : Nat → Nat) (out : Boundary Ty) {w : WiringDiagram S}
    (h : w.EntersBox) : (mapExits g out w).EntersBox := by
  obtain ⟨r, i, m, c, he, hd⟩ := h
  refine ⟨WireRoute.mapExit g r, i, m, c, ?_, mapExit_dest_box hd⟩
  show (w.entry.map (Option.map (WireRoute.mapExit g)))[0]? = _
  rw [List.getElem?_map, he]
  rfl

theorem iterate_entersBox {w : WiringDiagram S} (h : w.EntersBox) :
    ∃ w', iterate w = some w' ∧ w'.EntersBox := by
  obtain ⟨r, i, m, c, he, hd⟩ := h
  refine ⟨iterateWith r w, ?_, WireRoute.redirect r id r, i, m, c, ?_, redirect_dest_box hd⟩
  · unfold iterate
    rw [nth?_eq_getElem?, he]
    simp only [hd]
  · show (w.entry.map (Option.map (WireRoute.redirect r id)))[0]? = _
    rw [List.getElem?_map, he]
    rfl

theorem cond_entersBox (boolTy : Ty) (passTys outTys : List Ty) {wT wF : WiringDiagram S}
    (hT : wT.Enters) (hF : wF.Enters) :
    ∃ w, cond boolTy passTys outTys wT wF = some w ∧ w.EntersBox := by
  obtain ⟨w₁, h₁, hb₁⟩ := seq_entersBox (branch_entersBox (S := S) boolTy passTys).enters hT
    (.inl (branch_entersBox boolTy passTys))
  have hb₁' := mapExits_entersBox swapExit [passTys, outTys] hb₁
  obtain ⟨w₂, h₂, hb₂⟩ := seq_entersBox hb₁'.enters hF (.inl hb₁')
  refine ⟨mapExits (fun _ => 0) [outTys] w₂, ?_, mapExits_entersBox _ _ hb₂⟩
  unfold cond
  rw [h₁]
  simp only [h₂]

end WiringDiagram

namespace Node

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- The number of the outputs of a node. -/
def arity : Node S → Nat
  | .op o _ _ => (S.outVals o).length
  | .select outTys _ _ _ => outTys.length
  | .gamma _ _ _ brs =>
      match nth? brs 0 with
      | some br => br.outVals.length
      | none => 0
  | .theta _ _ body => body.inVals.length

/-- The form of a node: the number of its inputs and outputs, with sub-regions in `P`. -/
def Form (P : Region S → Prop) : Node S → Prop
  | .op o vs _ => vs.length = (S.inVals o).length
  | .select outTys _ ts fs => ts.length = outTys.length ∧ fs.length = outTys.length
  | .gamma _ vs _ brs =>
      ∃ brT brF, nth? brs 0 = some brT ∧ nth? brs 1 = some brF ∧
        vs.length = brT.inVals.length ∧ vs.length = brF.inVals.length ∧
        brF.outVals.length = brT.outVals.length ∧ P brT ∧ P brF
  | .theta vs _ body =>
      vs.length = body.inVals.length ∧ body.outVals.length = body.inVals.length + 1 ∧ P body

theorem Form.mono {P Q : Region S → Prop} (h : ∀ r, P r → Q r) :
    ∀ {nd : Node S}, nd.Form P → nd.Form Q
  | .op _ _ _, hf => hf
  | .select _ _ _ _, hf => hf
  | .gamma _ _ _ _, ⟨brT, brF, h₀, h₁, h₂, h₃, h₄, hT, hF⟩ =>
      ⟨brT, brF, h₀, h₁, h₂, h₃, h₄, h _ hT, h _ hF⟩
  | .theta _ _ _, ⟨h₁, h₂, hb⟩ => ⟨h₁, h₂, h _ hb⟩

end Node

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- A reference to one of `nIn` arguments, or to an output of a node before `u` in the table
`nodes`. -/
def RefIn (nIn : Nat) (nodes : List (Node S)) (u : NodeId) : ValRef → Prop
  | .arg i => i < nIn
  | .res p q => p < u ∧ ∃ nd, nodes[p]? = some nd ∧ q < nd.arity

/-- The nodes of a table are in scope, with sub-regions in `P`. -/
def TableScoped (P : Region S → Prop) (nIn : Nat) (nodes : List (Node S)) : Prop :=
  ∀ u nd, nodes[u]? = some nd → nd.Form P ∧ ∀ ref ∈ nd.valInputs, RefIn nIn nodes u ref

/-- A region in scope, with sub-regions to depth `d`. -/
def ScopedAt : Nat → Region S → Prop
  | 0, _ => False
  | d + 1, r =>
      TableScoped (ScopedAt d) r.inVals.length r.nodes ∧
        ∀ ref ∈ r.outVals, RefIn r.inVals.length r.nodes r.nodes.length ref

theorem ScopedAt.succ : ∀ {d : Nat} {r : Region S}, ScopedAt d r → ScopedAt (d + 1) r
  | 0, _, h => h.elim
  | _ + 1, _, ⟨hnodes, hout⟩ =>
      ⟨fun u nd hnd => ⟨(hnodes u nd hnd).1.mono fun _ => ScopedAt.succ, (hnodes u nd hnd).2⟩,
        hout⟩

theorem ScopedAt.le {d d' : Nat} (hle : d ≤ d') {r : Region S} (h : ScopedAt d r) :
    ScopedAt d' r := by
  induction hle with
  | refl => exact h
  | step _ ih => exact ih.succ

theorem getElem?_of_isPrefix {α : Type} {xs ys : List α} (h : xs <+: ys) {i : Nat} {x : α}
    (hx : xs[i]? = some x) : ys[i]? = some x := by
  obtain ⟨t, rfl⟩ := h
  have hi : i < xs.length := Nat.lt_of_not_le fun hle => by
    rw [List.getElem?_eq_none hle] at hx
    cases hx
  rw [List.getElem?_append_left hi]
  exact hx

/-- A reference of a table is a reference of each table that starts with it. -/
theorem RefIn.of_isPrefix {nIn : Nat} {nodes nodes' : List (Node S)} {u u' : NodeId}
    (hpre : nodes <+: nodes') (hu : u ≤ u') :
    ∀ {ref : ValRef}, RefIn nIn nodes u ref → RefIn nIn nodes' u' ref
  | .arg _, h => h
  | .res _ _, ⟨hp, nd, hnd, hq⟩ =>
      ⟨Nat.lt_of_lt_of_le hp hu, nd, getElem?_of_isPrefix hpre hnd, hq⟩

/-- A table in scope with one more node in scope. -/
theorem TableScoped.snoc {P : Region S → Prop} {nIn : Nat} {nodes : List (Node S)}
    {nd : Node S} (h : TableScoped P nIn nodes) (hform : nd.Form P)
    (hrefs : ∀ ref ∈ nd.valInputs, RefIn nIn nodes nodes.length ref) :
    TableScoped P nIn (nodes ++ [nd]) := by
  intro u nd' hnd'
  by_cases hu : u < nodes.length
  · rw [List.getElem?_append_left hu] at hnd'
    obtain ⟨hf, hr⟩ := h u nd' hnd'
    exact ⟨hf, fun ref href =>
      (hr ref href).of_isPrefix (List.prefix_append _ _) (Nat.le_refl _)⟩
  · have hlen : u < (nodes ++ [nd]).length := Nat.lt_of_not_le fun hle => by
      rw [List.getElem?_eq_none hle] at hnd'
      cases hnd'
    rw [List.length_append] at hlen
    have hueq : u = nodes.length := Nat.le_antisymm (Nat.le_of_lt_succ hlen) (Nat.le_of_not_lt hu)
    subst hueq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hnd'
    injection hnd' with hnd'
    subst hnd'
    exact ⟨hform, fun ref href =>
      (hrefs ref href).of_isPrefix (List.prefix_append _ _) (Nat.le_refl _)⟩

/-- A diagram of a lowering with the carried types `K` and `n` output values: it has an entry
route, and its first output case has the carried values and the output values. -/
def Lowered (K : List Ty) (n : Nat) (w : WiringDiagram S) : Prop :=
  w.Enters ∧ ∃ tys rest, w.outerOut = tys :: rest ∧ tys.length = K.length + n

/-! ### Contexts -/

theorem indexOf?_some {α : Type} [DecidableEq α] {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ i, indexOf? x xs = some i := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    unfold indexOf?
    by_cases hxy : x = y
    · exact ⟨0, if_pos hxy⟩
    · rw [if_neg hxy]
      obtain ⟨i, hi⟩ := ih ((List.mem_cons.mp h).resolve_left hxy)
      exact ⟨i + 1, by rw [hi]; rfl⟩

theorem Ctx.tyOf_some {ctx : Ctx Ty} {ref : ValRef} (h : ref ∈ ctx.refs) :
    ∃ ty, ctx.tyOf ref = some ty := by
  induction ctx with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨ref', ty'⟩ := p
    have h' : ref ∈ ref' :: Ctx.refs rest := h
    unfold Ctx.tyOf
    by_cases heq : ref = ref'
    · exact ⟨ty', if_pos heq⟩
    · rw [if_neg heq]
      exact ih ((List.mem_cons.mp h').resolve_left heq)

theorem Ctx.refs_append (c₁ c₂ : Ctx Ty) : Ctx.refs (c₁ ++ c₂) = c₁.refs ++ c₂.refs :=
  List.map_append ..

theorem Ctx.mem_argsFrom {tys : List Ty} :
    ∀ {k i : Nat}, i < tys.length → ValRef.arg (k + i) ∈ (Ctx.argsFrom k tys).refs := by
  induction tys with
  | nil => intro k i h; cases h
  | cons ty tys ih =>
    intro k i h
    cases i with
    | zero => exact List.mem_cons_self ..
    | succ i =>
      have hmem := ih (k := k + 1) (i := i) (Nat.lt_of_succ_lt_succ h)
      rw [Nat.add_right_comm, Nat.add_assoc] at hmem
      exact List.mem_cons_of_mem _ hmem

theorem Ctx.mem_ofArgs {tys : List Ty} {i : Nat} (h : i < tys.length) :
    ValRef.arg i ∈ (Ctx.ofArgs tys).refs := by
  have hmem := Ctx.mem_argsFrom (k := 0) h
  rwa [Nat.zero_add] at hmem

theorem Ctx.mem_resFrom {u : NodeId} {tys : List Ty} :
    ∀ {p q : Nat}, q < tys.length → ValRef.res u (p + q) ∈ (Ctx.resFrom u p tys).refs := by
  induction tys with
  | nil => intro p q h; cases h
  | cons ty tys ih =>
    intro p q h
    cases q with
    | zero => exact List.mem_cons_self ..
    | succ q =>
      have hmem := ih (p := p + 1) (q := q) (Nat.lt_of_succ_lt_succ h)
      rw [Nat.add_right_comm, Nat.add_assoc] at hmem
      exact List.mem_cons_of_mem _ hmem

theorem Ctx.mem_ofOuts {u : NodeId} {tys : List Ty} {q : Nat} (h : q < tys.length) :
    ValRef.res u q ∈ (Ctx.ofOuts u tys).refs := by
  have hmem := Ctx.mem_resFrom (u := u) (p := 0) h
  rwa [Nat.zero_add] at hmem

theorem Ctx.length_argsFrom : ∀ (k : Nat) (tys : List Ty),
    (Ctx.argsFrom k tys).length = tys.length
  | _, [] => rfl
  | k, _ :: tys => congrArg Nat.succ (Ctx.length_argsFrom (k + 1) tys)

theorem Ctx.length_resFrom (u : NodeId) : ∀ (p : Nat) (tys : List Ty),
    (Ctx.resFrom u p tys).length = tys.length
  | _, [] => rfl
  | p, _ :: tys => congrArg Nat.succ (Ctx.length_resFrom u (p + 1) tys)

/-- A reference of the arguments from `k` is an argument below `k` and the number of the
types. -/
theorem Ctx.argsFrom_bound {tys : List Ty} :
    ∀ {k : Nat} {ref : ValRef}, ref ∈ (Ctx.argsFrom k tys).refs →
      ∃ i, i < k + tys.length ∧ ref = .arg i := by
  induction tys with
  | nil =>
    intro k ref h
    have h' : ref ∈ ([] : List ValRef) := h
    cases h'
  | cons ty tys ih =>
    intro k ref h
    have h' : ref ∈ ValRef.arg k :: (Ctx.argsFrom (k + 1) tys).refs := h
    rcases List.mem_cons.mp h' with heq | hrest
    · exact ⟨k, Nat.lt_add_of_pos_right (Nat.succ_pos _), heq⟩
    · obtain ⟨i, hi, hr⟩ := ih hrest
      exact ⟨i, by rw [List.length_cons]; omega, hr⟩

/-- A reference of the outputs of node `u` from `p` is an output of `u` below `p` and the
number of the types. -/
theorem Ctx.resFrom_bound {u : NodeId} {tys : List Ty} :
    ∀ {p : Nat} {ref : ValRef}, ref ∈ (Ctx.resFrom u p tys).refs →
      ∃ q, q < p + tys.length ∧ ref = .res u q := by
  induction tys with
  | nil =>
    intro p ref h
    have h' : ref ∈ ([] : List ValRef) := h
    cases h'
  | cons ty tys ih =>
    intro p ref h
    have h' : ref ∈ ValRef.res u p :: (Ctx.resFrom u (p + 1) tys).refs := h
    rcases List.mem_cons.mp h' with heq | hrest
    · exact ⟨p, Nat.lt_add_of_pos_right (Nat.succ_pos _), heq⟩
    · obtain ⟨q, hq, hr⟩ := ih hrest
      exact ⟨q, by rw [List.length_cons]; omega, hr⟩

/-- A reference of a context that the continuation reads is live, when it is not an output of
the node. -/
theorem Ctx.mem_liveFrom_of {ctx : Ctx Ty} {u : NodeId} {ref : ValRef} (hctx : ref ∈ ctx.refs)
    (hres : Ctx.isResOf u ref = false) :
    ∀ {needed seen : List ValRef}, ref ∈ needed → ref ∉ seen →
      ref ∈ (ctx.liveFrom u seen needed).refs := by
  intro needed
  induction needed with
  | nil => intro seen h; cases h
  | cons x rest ih =>
    intro seen hmem hseen
    unfold Ctx.liveFrom
    cases hskip : (seen.contains x || Ctx.isResOf u x) with
    | true =>
      rw [if_pos rfl]
      rcases List.mem_cons.mp hmem with heq | hrest
      · subst heq
        rw [hres, Bool.or_false] at hskip
        exact absurd (List.contains_iff_mem.mp hskip) hseen
      · exact ih hrest hseen
    | false =>
      rw [if_neg (by simp)]
      rcases List.mem_cons.mp hmem with heq | hrest
      · subst heq
        obtain ⟨ty, hty⟩ := Ctx.tyOf_some hctx
        simp only [hty]
        exact List.mem_cons_self ..
      · by_cases heq : ref = x
        · subst heq
          obtain ⟨ty, hty⟩ := Ctx.tyOf_some hctx
          simp only [hty]
          exact List.mem_cons_self ..
        · have hseen' : ref ∉ x :: seen := fun h =>
            (List.mem_cons.mp h).elim heq hseen
          cases ctx.tyOf x with
          | none => exact ih hrest hseen'
          | some ty => exact List.mem_cons_of_mem _ (ih hrest hseen')

theorem Ctx.mem_liveAt {ctx : Ctx Ty} {u : NodeId} {needed : List ValRef} {ref : ValRef}
    (hctx : ref ∈ ctx.refs) (hneed : ref ∈ needed) (hres : Ctx.isResOf u ref = false) :
    ref ∈ (ctx.liveAt u needed).refs :=
  Ctx.mem_liveFrom_of hctx hres hneed (List.not_mem_nil)

/-- The wire to references of the context exists. -/
theorem pullWire_total (K : List Ty) {ctx : Ctx Ty} {targets : List ValRef}
    (h : ∀ ref ∈ targets, ref ∈ ctx.refs) :
    ∃ w : WiringDiagram S, pullWire K ctx targets = some w ∧ w.Enters ∧
      ∃ tys, w.outerOut = [K ++ tys] ∧ tys.length = targets.length := by
  obtain ⟨ps, hps⟩ : ∃ ps, ctx.ports K.length targets = some ps :=
    mapM_some_of_forall fun ref href => by
      obtain ⟨i, hi⟩ := indexOf?_some (h ref href)
      simp only [Ctx.port, hi]
      rfl
  obtain ⟨tys, htys⟩ : ∃ tys, ctx.tysOf targets = some tys :=
    mapM_some_of_forall fun ref href => by
      obtain ⟨ty, hty⟩ := Ctx.tyOf_some (h ref href)
      rw [hty]
      rfl
  refine ⟨WiringDiagram.wire (K ++ ctx.tys) (K ++ tys) (List.range K.length ++ ps), ?_,
    WiringDiagram.wire_enters .., tys, rfl, mapM_length htys⟩
  simp only [pullWire, hps, htys]

/-! ### The totality of the lowering -/

/-- The diagram of a node in scope exists, and its output types have the number of the outputs
of the node. -/
theorem lowerNode_total {sub : List Ty → Region S → Option (WiringDiagram S)}
    {P : Region S → Prop}
    (hsub : ∀ K' br, P br → ∃ w, sub K' br = some w ∧ Lowered K' br.outVals.length w)
    (cfg : LowerCfg S) (K : List Ty) {ctx live : Ctx Ty} {nd : Node S} (hform : nd.Form P)
    (hin : ∀ ref ∈ nd.valInputs, ref ∈ ctx.refs) (hlive : ∀ ref ∈ live.refs, ref ∈ ctx.refs) :
    ∃ w outTys, lowerNode sub cfg K ctx live nd = some (w, outTys) ∧ w.Enters ∧
      outTys.length = nd.arity := by
  cases nd with
  | op o vs es =>
    have hlen : vs.length = (S.inVals o).length := hform
    obtain ⟨w₀, h₀, he₀, _⟩ := pullWire_total (S := S) K (ctx := ctx)
      (targets := live.refs ++ vs) fun ref href =>
        (List.mem_append.mp href).elim (hlive ref) (hin ref)
    obtain ⟨w, hw, hew, _⟩ := WiringDiagram.seq_enters he₀
      (WiringDiagram.opBox_entersBox o (K ++ live.tys)).enters
    exact ⟨w, S.outVals o, by simp only [lowerNode, if_pos hlen, h₀, hw], hew, rfl⟩
  | select outTys c ts fs =>
    have hlen : ts.length = outTys.length ∧ fs.length = outTys.length := hform
    have hc : c ∈ ctx.refs := hin c (List.mem_cons_self ..)
    have hts : ∀ ref ∈ ts, ref ∈ ctx.refs := fun ref href =>
      hin ref (List.mem_cons_of_mem _ (List.mem_append_left _ href))
    have hfs : ∀ ref ∈ fs, ref ∈ ctx.refs := fun ref href =>
      hin ref (List.mem_cons_of_mem _ (List.mem_append_right _ href))
    obtain ⟨w₀, h₀, he₀, _⟩ := pullWire_total (S := S) K (ctx := ctx)
      (targets := ctx.refs ++ [c]) fun ref href =>
        (List.mem_append.mp href).elim id fun h' => by
          rw [List.mem_singleton.mp h']
          exact hc
    obtain ⟨wT, hT, heT, _⟩ := pullWire_total (S := S) K (ctx := ctx)
      (targets := live.refs ++ ts) fun ref href =>
        (List.mem_append.mp href).elim (hlive ref) (hts ref)
    obtain ⟨wF, hF, heF, _⟩ := pullWire_total (S := S) K (ctx := ctx)
      (targets := live.refs ++ fs) fun ref href =>
        (List.mem_append.mp href).elim (hlive ref) (hfs ref)
    obtain ⟨wc, hwc, hec⟩ := WiringDiagram.cond_entersBox cfg.boolTy (K ++ ctx.tys)
      (K ++ live.tys ++ outTys) heT heF
    obtain ⟨w, hw, hew, _⟩ := WiringDiagram.seq_enters he₀ hec.enters
    exact ⟨w, outTys, by simp only [lowerNode, if_pos hlen, h₀, hT, hF, hwc, hw], hew, rfl⟩
  | gamma c vs es brs =>
    obtain ⟨brT, brF, hbT, hbF, h₁, h₂, h₃, hPT, hPF⟩ := hform
    have hc : c ∈ ctx.refs := hin c (List.mem_cons_self ..)
    have hvs : ∀ ref ∈ vs, ref ∈ ctx.refs := fun ref href =>
      hin ref (List.mem_cons_of_mem _ href)
    obtain ⟨w₀, h₀, he₀, _⟩ := pullWire_total (S := S) K (ctx := ctx)
      (targets := live.refs ++ vs ++ [c]) fun ref href =>
        (List.mem_append.mp href).elim
          (fun h' => (List.mem_append.mp h').elim (hlive ref) (hvs ref))
          fun h' => by
            rw [List.mem_singleton.mp h']
            exact hc
    obtain ⟨wT, hT, heT, tys, rest, hout, hlen⟩ := hsub (K ++ live.tys) brT hPT
    obtain ⟨wF, hF, heF, _⟩ := hsub (K ++ live.tys) brF hPF
    have houtTys : ((nthD wT.outerOut 0 []).drop (K.length + live.length)).length =
        brT.outVals.length := by
      rw [hout]
      show (tys.drop (K.length + live.length)).length = _
      rw [List.length_drop, hlen, List.length_append, Ctx.length_tys]
      omega
    obtain ⟨wc, hwc, hec⟩ := WiringDiagram.cond_entersBox cfg.boolTy
      (K ++ live.tys ++ brT.inVals)
      (K ++ live.tys ++ (nthD wT.outerOut 0 []).drop (K.length + live.length)) heT heF
    obtain ⟨w, hw, hew, _⟩ := WiringDiagram.seq_enters he₀ hec.enters
    refine ⟨w, (nthD wT.outerOut 0 []).drop (K.length + live.length), ?_, hew, ?_⟩
    · simp only [lowerNode, hbT, hbF, if_pos (And.intro h₁ (And.intro h₂ h₃)), h₀, hT, hF,
        if_pos houtTys, hwc, hw]
    · show _ = (match nth? brs 0 with
        | some br => br.outVals.length
        | none => 0)
      rw [hbT]
      exact houtTys
  | theta vs es body =>
    obtain ⟨h₁, h₂, hP⟩ := hform
    obtain ⟨w₀, h₀, he₀, _⟩ := pullWire_total (S := S) K (ctx := ctx)
      (targets := live.refs ++ vs) fun ref href =>
        (List.mem_append.mp href).elim (hlive ref) (hin ref)
    obtain ⟨wB, hB, heB, _⟩ := hsub (K ++ live.tys) body hP
    obtain ⟨wBr, hBr, heBr, _⟩ := WiringDiagram.seq_enters heB
      (WiringDiagram.wire_enters (S := S) (K ++ live.tys ++ cfg.boolTy :: body.inVals)
        (K ++ live.tys ++ body.inVals ++ [cfg.boolTy])
        (List.range (K.length + live.length) ++
          (List.range body.inVals.length).map (K.length + live.length + 1 + ·) ++
          [K.length + live.length]))
    obtain ⟨g, hg, hgb⟩ := WiringDiagram.seq_entersBox heBr
      (WiringDiagram.branch_entersBox (S := S) cfg.boolTy
        (K ++ live.tys ++ body.inVals)).enters
      (.inr (WiringDiagram.branch_entersBox cfg.boolTy (K ++ live.tys ++ body.inVals)))
    obtain ⟨l, hl, hlb⟩ := WiringDiagram.iterate_entersBox hgb
    obtain ⟨w, hw, hew, _⟩ := WiringDiagram.seq_enters he₀ hlb.enters
    refine ⟨w, body.inVals, ?_, hew, rfl⟩
    have hBr' : WiringDiagram.seq wB (flagLast (K.length + live.length) body.inVals.length
        (K ++ live.tys) body.inVals cfg.boolTy) = some wBr := hBr
    simp only [lowerNode, if_pos (And.intro h₁ h₂), h₀, hB, hBr', hg, hl, hw]

theorem neededAfter_cons (r : Region S) {u : NodeId} (us : List NodeId) (final : List ValRef)
    {nd : Node S} (h : r.nodes[u]? = some nd) :
    r.neededAfter (u :: us) final = nd.valInputs ++ r.neededAfter us final := by
  unfold neededAfter
  rw [List.flatMap_cons, nth?_eq_getElem?, h, List.append_assoc]

/-- The diagram of the nodes from `u` of a table in scope exists, when the context has each
reference that the nodes and the output read. -/
theorem lowerNodes_total {sub : List Ty → Region S → Option (WiringDiagram S)}
    {P : Region S → Prop}
    (hsub : ∀ K' br, P br → ∃ w, sub K' br = some w ∧ Lowered K' br.outVals.length w)
    (cfg : LowerCfg S) (K : List Ty) {r : Region S} {final : List ValRef}
    (hnodes : TableScoped P r.inVals.length r.nodes)
    (hfinal : ∀ ref ∈ final, RefIn r.inVals.length r.nodes r.nodes.length ref) :
    ∀ (k u : Nat) (ctx : Ctx Ty), u + k = r.nodes.length →
      (∀ ref, RefIn r.inVals.length r.nodes u ref →
        ref ∈ r.neededAfter (List.range' u k) final → ref ∈ ctx.refs) →
      ∃ w, lowerNodes sub cfg K r final ctx (List.range' u k) = some w ∧
        Lowered K final.length w := by
  intro k
  induction k with
  | zero =>
    intro u ctx hu hctx
    have hun : r.nodes.length = u := by omega
    obtain ⟨w, hw, hew, tys, hout, hlen⟩ := pullWire_total (S := S) K (ctx := ctx)
      (targets := final) fun ref href =>
        hctx ref (hun ▸ hfinal ref href) (by
          show ref ∈ ([] : List NodeId).flatMap _ ++ final
          exact List.mem_append_right _ href)
    exact ⟨w, hw, hew, K ++ tys, [], hout, by rw [List.length_append, hlen]⟩
  | succ k ih =>
    intro u ctx hu hctx
    have hlt : u < r.nodes.length := by omega
    obtain ⟨nd, hnd⟩ : ∃ nd, r.nodes[u]? = some nd :=
      ⟨r.nodes[u], List.getElem?_eq_getElem hlt⟩
    obtain ⟨hform, hrefs⟩ := hnodes u nd hnd
    have hneed : r.neededAfter (List.range' u (k + 1)) final =
        nd.valInputs ++ r.neededAfter (List.range' (u + 1) k) final := by
      rw [List.range'_succ]
      exact neededAfter_cons r _ final hnd
    obtain ⟨w₁, outTys, h₁, he₁, harity⟩ := lowerNode_total hsub cfg K (ctx := ctx)
      (live := ctx.liveAt u (r.neededAfter (List.range' (u + 1) k) final)) hform
      (fun ref href => hctx ref (hrefs ref href) (by
        rw [hneed]
        exact List.mem_append_left _ href))
      (fun ref href => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp href
        exact (Ctx.mem_liveFrom hp).1)
    obtain ⟨w₂, h₂, he₂, tys, rest, hout, hlen⟩ := ih (u + 1)
      (ctx.liveAt u (r.neededAfter (List.range' (u + 1) k) final) ++ Ctx.ofOuts u outTys)
      (by omega) (fun ref href hmem => by
        rw [Ctx.refs_append]
        cases ref with
        | arg i =>
          have hi : i < r.inVals.length := href
          exact List.mem_append_left _ (Ctx.mem_liveAt
            (hctx (.arg i) hi (by rw [hneed]; exact List.mem_append_right _ hmem)) hmem rfl)
        | res p q =>
          obtain ⟨hp, nd', hnd', hq⟩ := href
          by_cases hpu : p = u
          · subst hpu
            rw [hnd] at hnd'
            injection hnd' with hnd'
            subst hnd'
            exact List.mem_append_right _ (Ctx.mem_ofOuts (by rw [harity]; exact hq))
          · have hp' : p < u := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hp) hpu
            refine List.mem_append_left _ (Ctx.mem_liveAt
              (hctx (.res p q) ⟨hp', nd', hnd', hq⟩ (by
                rw [hneed]
                exact List.mem_append_right _ hmem)) hmem ?_)
            show (p == u) = false
            exact beq_false_of_ne hpu)
    obtain ⟨w, hw, hew, houtw⟩ := WiringDiagram.seq_enters he₁ he₂
    refine ⟨w, ?_, hew, tys, w₁.outerOut.drop 1, by rw [houtw, hout]; rfl, hlen⟩
    rw [List.range'_succ]
    simp only [lowerNodes, nth?_eq_getElem?, hnd, h₁, h₂, hw]

/-- The lowering is total on the regions in scope: with the schedule of the table, a region in
scope to depth `d` has a diagram at the fuel `d`. -/
theorem lowerRegion_total (cfg : LowerCfg S) (hpick : ∀ r, cfg.pick r = tableOrder r) :
    ∀ (d : Nat) (r : Region S), ScopedAt d r → ∀ K : List Ty,
      ∃ w, lowerRegion cfg d K r = some w ∧ Lowered K r.outVals.length w := by
  intro d
  induction d with
  | zero => intro r h; exact h.elim
  | succ d ih =>
    intro r h K
    obtain ⟨hnodes, hfinal⟩ := h
    have hlow := lowerNodes_total (sub := lowerRegion cfg d) (P := ScopedAt d)
      (fun K' br hbr => ih br hbr K') cfg K hnodes hfinal r.nodes.length 0
      (Ctx.ofArgs r.inVals) (Nat.zero_add _) (fun ref href _ => by
        cases ref with
        | arg i => exact Ctx.mem_ofArgs href
        | res p q => exact absurd href.1 (Nat.not_lt_zero _))
    show ∃ w, lowerNodes (lowerRegion cfg d) cfg K r r.outVals (Ctx.ofArgs r.inVals)
      (cfg.pick r) = some w ∧ _
    rw [hpick, tableOrder, List.range_eq_range']
    exact hlow

end Region

end Sonatina
