import Sonatina.Sequential
import Sonatina.Control

/-!
# Lowering of regions to wiring diagrams

`Region.lowerRegion` takes a Layer 1 region with `op`, `select`, `gamma`, and `theta` nodes to a
Layer 2 wiring diagram with one input case and one exit. The nodes are taken in the order of a
schedule policy, and each node is one diagram of the control combinators:

- an operation is a wire and an operation box,
- a `select` is a branch box with a wire for each arm,
- a `gamma` is a conditional (`WiringDiagram.cond`) on the diagrams of its two branches,
- a `theta` is the iteration (`WiringDiagram.iterate`) of the diagram of its body and a branch
  box.

The control wire holds a list of carried values and then the values of a context (`Ctx`): the
references that are live, each with its type. A diagram of a region with the carried types `K`
has the input `K ++ r.inVals` and the output `K` and then the output values, and the carried
values pass. A sub-region of a `gamma` or a `theta` carries the values that are live after the
node.

`Region.lowerRegion_runs` and `Region.lowerRegion_stops` are the simulation: a sequential run of
the region (`Region.RunSeq`) is a run of the diagram, and a run that stops is a run of the
diagram that stops.
-/

set_option autoImplicit false

namespace Sonatina

/-- The references that the control wire holds, in the order of their ports, each with its
type. -/
abbrev Ctx (Ty : Type) : Type := List (ValRef × Ty)

namespace Ctx

variable {Ty : Type}

/-- The references of a context. -/
def refs (ctx : Ctx Ty) : List ValRef := ctx.map Prod.fst

/-- The types of a context. -/
def tys (ctx : Ctx Ty) : List Ty := ctx.map Prod.snd

/-- The port of a reference, after `k` carried ports. -/
def port (k : Nat) (ctx : Ctx Ty) (ref : ValRef) : Option Nat :=
  match indexOf? ref ctx.refs with
  | none => none
  | some i => some (k + i)

/-- The ports of a list of references, after `k` carried ports. -/
def ports (k : Nat) (ctx : Ctx Ty) (targets : List ValRef) : Option (List Nat) :=
  targets.mapM (ctx.port k)

/-- The type of a reference. -/
def tyOf : Ctx Ty → ValRef → Option Ty
  | [], _ => none
  | (ref', ty) :: rest, ref => if ref = ref' then some ty else tyOf rest ref

/-- The types of a list of references. -/
def tysOf (ctx : Ctx Ty) (targets : List ValRef) : Option (List Ty) :=
  targets.mapM ctx.tyOf

/-- The arguments `i`, `i + 1`, … with the given types. -/
def argsFrom : Nat → List Ty → Ctx Ty
  | _, [] => []
  | i, ty :: tys => (.arg i, ty) :: argsFrom (i + 1) tys

/-- The context at the entry of a region with the given input types. -/
def ofArgs (tys : List Ty) : Ctx Ty := argsFrom 0 tys

/-- The outputs `p`, `p + 1`, … of node `u` with the given types. -/
def resFrom (u : NodeId) : Nat → List Ty → Ctx Ty
  | _, [] => []
  | p, ty :: tys => (.res u p, ty) :: resFrom u (p + 1) tys

/-- The outputs of node `u` with the given types. -/
def ofOuts (u : NodeId) (tys : List Ty) : Ctx Ty := resFrom u 0 tys

/-- A reference is an output of node `u`. -/
def isResOf (u : NodeId) : ValRef → Bool
  | .arg _ => false
  | .res u' _ => u' == u

/-- The references of `needed` that the context has, in the order of `needed`, each one time,
without the outputs of node `u` and without the references of `seen`. -/
def liveFrom (ctx : Ctx Ty) (u : NodeId) : List ValRef → List ValRef → Ctx Ty
  | _, [] => []
  | seen, ref :: rest =>
      if seen.contains ref || isResOf u ref then liveFrom ctx u seen rest
      else
        match ctx.tyOf ref with
        | none => liveFrom ctx u (ref :: seen) rest
        | some ty => (ref, ty) :: liveFrom ctx u (ref :: seen) rest

/-- The part of a context that is live after node `u`: the references that `needed` has, without
the outputs of `u`. The order is the order of first use in `needed`, so two points of a region
with the same continuation have the same layout of the control wire. -/
def liveAt (ctx : Ctx Ty) (u : NodeId) (needed : List ValRef) : Ctx Ty :=
  liveFrom ctx u [] needed

end Ctx

/-- The choices of a lowering: the type of flags and the schedule of each region. -/
structure LowerCfg {Ty Eff : Type} (S : Signature Ty Eff) where
  boolTy : Ty
  pick : Region S → List NodeId

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- The value references that the nodes `us` read, and then `final`. -/
def neededAfter (r : Region S) (us : List NodeId) (final : List ValRef) : List ValRef :=
  (us.flatMap fun u =>
    match nth? r.nodes u with
    | some nd => nd.valInputs
    | none => []) ++ final

/-- The wire from the carried values and a context to the carried values and the values of
`targets`. -/
def pullWire (K : List Ty) (ctx : Ctx Ty) (targets : List ValRef) : Option (WiringDiagram S) :=
  match ctx.ports K.length targets with
  | none => none
  | some ps =>
      match ctx.tysOf targets with
      | none => none
      | some tys =>
          some (WiringDiagram.wire (K ++ ctx.tys) (K ++ tys) (List.range K.length ++ ps))

/-- The wire that moves the flag of a loop round from the first place after `k` carried values
to the last place, with `n` state values. -/
def flagLast (k n : Nat) (carried state : List Ty) (boolTy : Ty) : WiringDiagram S :=
  WiringDiagram.wire (carried ++ boolTy :: state) (carried ++ state ++ [boolTy])
    (List.range k ++ (List.range n).map (k + 1 + ·) ++ [k])

/-- The diagram of one node, and the types of its outputs. The input is the carried values and
the context, and the output is the carried values, the live part of the context, and the
outputs of the node. `sub` gives the diagram of a sub-region with its carried types. -/
def lowerNode (sub : List Ty → Region S → Option (WiringDiagram S)) (cfg : LowerCfg S)
    (K : List Ty) (ctx live : Ctx Ty) : Node S → Option (WiringDiagram S × List Ty)
  | .op o vs _ =>
      if vs.length = (S.inVals o).length then
        match pullWire K ctx (live.refs ++ vs) with
        | none => none
        | some w₀ =>
            match WiringDiagram.seq w₀ (WiringDiagram.opBox o (K ++ live.tys)) with
            | none => none
            | some w => some (w, S.outVals o)
      else none
  | .select outTys c ts fs =>
      if ts.length = outTys.length ∧ fs.length = outTys.length then
        match pullWire K ctx (ctx.refs ++ [c]) with
        | none => none
        | some w₀ =>
            match pullWire K ctx (live.refs ++ ts) with
            | none => none
            | some wT =>
                match pullWire K ctx (live.refs ++ fs) with
                | none => none
                | some wF =>
                    match WiringDiagram.cond cfg.boolTy (K ++ ctx.tys)
                        (K ++ live.tys ++ outTys) wT wF with
                    | none => none
                    | some wc =>
                        match WiringDiagram.seq w₀ wc with
                        | none => none
                        | some w => some (w, outTys)
      else none
  | .gamma c vs _ brs =>
      match nth? brs 0 with
      | none => none
      | some brT =>
          match nth? brs 1 with
          | none => none
          | some brF =>
              if vs.length = brT.inVals.length ∧ vs.length = brF.inVals.length ∧
                  brF.outVals.length = brT.outVals.length then
                match pullWire K ctx (live.refs ++ vs ++ [c]) with
                | none => none
                | some w₀ =>
                    match sub (K ++ live.tys) brT with
                    | none => none
                    | some wT =>
                        match sub (K ++ live.tys) brF with
                        | none => none
                        | some wF =>
                            let outTys := (nthD wT.outerOut 0 []).drop (K.length + live.length)
                            if outTys.length = brT.outVals.length then
                              match WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals)
                                  (K ++ live.tys ++ outTys) wT wF with
                              | none => none
                              | some wc =>
                                  match WiringDiagram.seq w₀ wc with
                                  | none => none
                                  | some w => some (w, outTys)
                            else none
              else none
  | .theta vs _ body =>
      if vs.length = body.inVals.length ∧ body.outVals.length = body.inVals.length + 1 then
        match pullWire K ctx (live.refs ++ vs) with
        | none => none
        | some w₀ =>
            match sub (K ++ live.tys) body with
            | none => none
            | some wB =>
                match WiringDiagram.seq wB (flagLast (K.length + live.length) body.inVals.length
                    (K ++ live.tys) body.inVals cfg.boolTy) with
                | none => none
                | some wBr =>
                    match WiringDiagram.seq wBr
                        (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals)) with
                    | none => none
                    | some g =>
                        match WiringDiagram.iterate g with
                        | none => none
                        | some l =>
                            match WiringDiagram.seq w₀ l with
                            | none => none
                            | some w => some (w, body.inVals)
      else none

/-- The diagram of the nodes `us` of a region in order and then a wire to the values of
`final`. -/
def lowerNodes (sub : List Ty → Region S → Option (WiringDiagram S)) (cfg : LowerCfg S)
    (K : List Ty) (r : Region S) (final : List ValRef) :
    Ctx Ty → List NodeId → Option (WiringDiagram S)
  | ctx, [] => pullWire K ctx final
  | ctx, u :: us =>
      match nth? r.nodes u with
      | none => none
      | some n =>
          match lowerNode sub cfg K ctx (ctx.liveAt u (r.neededAfter us final)) n with
          | none => none
          | some (w₁, outTys) =>
              match lowerNodes sub cfg K r final
                  (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys) us with
              | none => none
              | some w₂ => WiringDiagram.seq w₁ w₂

/-- The diagram of a region with the carried types `K`, with sub-regions to depth `fuel`. -/
def lowerRegion (cfg : LowerCfg S) : Nat → List Ty → Region S → Option (WiringDiagram S)
  | 0, _, _ => none
  | fuel + 1, K, r =>
      lowerNodes (lowerRegion cfg fuel) cfg K r r.outVals (Ctx.ofArgs r.inVals) (cfg.pick r)

/-! ### Lists, ports, and environments -/

section Lists

theorem mapM_cons_some {α β : Type} {f : α → Option β} {x : α} {xs : List α} {ys : List β} :
    (x :: xs).mapM f = some ys ↔
      ∃ y ys', f x = some y ∧ xs.mapM f = some ys' ∧ ys = y :: ys' := by
  rw [List.mapM_cons]
  cases hx : f x with
  | none => simp
  | some y =>
    cases hxs : xs.mapM f with
    | none => simp
    | some ys' => simp [eq_comm]

theorem mapM_append_some {α β : Type} {f : α → Option β} {xs₁ xs₂ : List α} {ys : List β} :
    (xs₁ ++ xs₂).mapM f = some ys ↔
      ∃ ys₁ ys₂, xs₁.mapM f = some ys₁ ∧ xs₂.mapM f = some ys₂ ∧ ys = ys₁ ++ ys₂ := by
  induction xs₁ generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, mapM_cons_some]
    constructor
    · rintro ⟨y, ys', hx, hrest, rfl⟩
      obtain ⟨ys₁, ys₂, h₁, h₂, rfl⟩ := ih.mp hrest
      exact ⟨y :: ys₁, ys₂, mapM_cons_some.mpr ⟨y, ys₁, hx, h₁, rfl⟩, h₂, rfl⟩
    · rintro ⟨ys₁, ys₂, h₁, h₂, rfl⟩
      obtain ⟨y, ys', hx, hrest, rfl⟩ := mapM_cons_some.mp h₁
      exact ⟨y, ys' ++ ys₂, hx, ih.mpr ⟨ys', ys₂, hrest, h₂, rfl⟩, rfl⟩

theorem mapM_congr {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, h x (List.mem_cons_self ..),
      ih fun y hy => h y (List.mem_cons_of_mem x hy)]

theorem indexOf?_get {α : Type} [DecidableEq α] {x : α} {xs : List α} {i : Nat}
    (h : indexOf? x xs = some i) : xs[i]? = some x := by
  induction xs generalizing i with
  | nil => cases h
  | cons y ys ih =>
    unfold indexOf? at h
    by_cases hxy : x = y
    · rw [if_pos hxy] at h
      cases h
      rw [hxy]; rfl
    · rw [if_neg hxy] at h
      cases hj : indexOf? x ys with
      | none => rw [hj] at h; cases h
      | some j =>
        rw [hj] at h
        cases h
        exact ih hj

theorem pullPorts_append {α : Type} {p₁ p₂ : List Nat} {xs a b : List α}
    (h₁ : PolyMap.pullPorts p₁ xs = some a) (h₂ : PolyMap.pullPorts p₂ xs = some b) :
    PolyMap.pullPorts (p₁ ++ p₂) xs = some (a ++ b) :=
  mapM_append h₁ h₂

/-- A pull of ports after a prefix is a pull without the prefix. -/
theorem pullPorts_shift {α : Type} {ps : List Nat} (xs : List α) {ys zs : List α}
    (h : PolyMap.pullPorts ps ys = some zs) :
    PolyMap.pullPorts (ps.map (xs.length + ·)) (xs ++ ys) = some zs := by
  unfold PolyMap.pullPorts at h ⊢
  induction ps generalizing zs with
  | nil => exact h
  | cons p ps ih =>
    obtain ⟨z, zs', hp, hrest, rfl⟩ := mapM_cons_some.mp h
    refine mapM_cons_some.mpr ⟨z, zs', ?_, ih hrest, rfl⟩
    rw [nth?_eq_getElem?] at hp ⊢
    rw [List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact hp

/-- A pull of the first ports gives the prefix. -/
theorem pullPorts_prefix {α : Type} (kv cv : List α) :
    PolyMap.pullPorts (List.range kv.length) (kv ++ cv) = some kv := by
  have h := WiringDiagram.pullPorts_range_take (kv ++ cv) kv.length
    (by rw [List.length_append]; exact Nat.le_add_right ..)
  rwa [List.take_left'] at h
  rfl

end Lists

section Ports

variable {Val : Ty → Type}

theorem Ctx.length_refs (ctx : Ctx Ty) : ctx.refs.length = ctx.length := List.length_map ..

theorem Ctx.length_tys (ctx : Ctx Ty) : ctx.tys.length = ctx.length := List.length_map ..

/-- The ports of a list of references pull their values. -/
theorem Ctx.pull {ctx : Ctx Ty} {env : Env Val} {kv cv : List (Tagged Val)}
    {targets : List ValRef} {ps : List Nat} {tv : List (Tagged Val)}
    (hctx : ctx.refs.mapM env = some cv) (hps : ctx.ports kv.length targets = some ps)
    (htv : targets.mapM env = some tv) : PolyMap.pullPorts ps (kv ++ cv) = some tv := by
  unfold Ctx.ports at hps
  unfold PolyMap.pullPorts
  induction targets generalizing ps tv with
  | nil =>
    cases hps
    cases htv
    rfl
  | cons t ts ih =>
    obtain ⟨p, ps', hp, hrest, rfl⟩ := mapM_cons_some.mp hps
    obtain ⟨y, tv', hy, hrest', rfl⟩ := mapM_cons_some.mp htv
    refine mapM_cons_some.mpr ⟨y, tv', ?_, ih hrest hrest', rfl⟩
    unfold Ctx.port at hp
    cases hi : indexOf? t ctx.refs with
    | none => rw [hi] at hp; cases hp
    | some i =>
      rw [hi] at hp
      cases hp
      rw [nth?_eq_getElem?, List.getElem?_append_right (Nat.le_add_right ..),
        Nat.add_sub_cancel_left, mapM_getElem? hctx (indexOf?_get hi)]
      exact hy

theorem pullWire_eq_some {K : List Ty} {ctx : Ctx Ty} {targets : List ValRef}
    {w : WiringDiagram S} (h : pullWire K ctx targets = some w) :
    ∃ ps tys, ctx.ports K.length targets = some ps ∧
      w = WiringDiagram.wire (K ++ ctx.tys) (K ++ tys) (List.range K.length ++ ps) := by
  unfold pullWire at h
  cases hp : ctx.ports K.length targets with
  | none => rw [hp] at h; cases h
  | some ps =>
    rw [hp] at h
    cases ht : ctx.tysOf targets with
    | none => simp only [ht] at h; cases h
    | some tys =>
      simp only [ht] at h
      injection h with h
      exact ⟨ps, tys, rfl, h.symm⟩

theorem pullWire_aligned {K : List Ty} {ctx : Ctx Ty} {targets : List ValRef}
    {w : WiringDiagram S} (h : pullWire K ctx targets = some w) : w.Aligned := by
  obtain ⟨ps, tys, _, rfl⟩ := pullWire_eq_some h
  exact WiringDiagram.wire_aligned _ _ _

/-- The outputs of an operation with a result have the number that the signature declares. -/
theorem outArity_stepGlobal {Part : Eff → Type} [DecidableEq Eff] {sem : OpSem S Val Part}
    (harity : sem.OutArity) {o : S.Op} {args outs : List (Tagged Val)} {s s' : State Part}
    (h : sem.stepGlobal o args s = some (outs, s')) : outs.length = (S.outVals o).length := by
  unfold OpSem.stepGlobal at h
  cases he : sem.eval o args (readFootprint s (S.effects o)) with
  | none => rw [he] at h; cases h
  | some res =>
    obtain ⟨outs', fp'⟩ := res
    rw [he] at h
    injection h with h
    injection h with h₁ _
    subst h₁
    exact harity _ _ _ _ _ he

theorem Env.bind_of_not_res (env : Env Val) {u : NodeId} (outs : List (Tagged Val))
    {ref : ValRef} (h : Ctx.isResOf u ref = false) : env.bind u outs ref = env ref := by
  cases ref with
  | arg i => rfl
  | res u' p =>
    have hne : u' ≠ u := by
      intro heq
      subst heq
      simp [Ctx.isResOf] at h
    simp only [Env.bind, if_neg hne]

/-- A reference with a type in a context is a reference of the context. -/
theorem Ctx.mem_refs_of_tyOf {ctx : Ctx Ty} {ref : ValRef} {ty : Ty}
    (h : ctx.tyOf ref = some ty) : ref ∈ ctx.refs := by
  induction ctx with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨ref', ty'⟩ := p
    unfold Ctx.tyOf at h
    by_cases heq : ref = ref'
    · subst heq
      exact List.mem_cons_self ..
    · rw [if_neg heq] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A reference of the live part of a context is a reference of the context and is not an
output of the node. -/
theorem Ctx.mem_liveFrom {ctx : Ctx Ty} {u : NodeId} {needed seen : List ValRef}
    {p : ValRef × Ty} (hp : p ∈ ctx.liveFrom u seen needed) :
    p.1 ∈ ctx.refs ∧ Ctx.isResOf u p.1 = false := by
  induction needed generalizing seen with
  | nil => cases hp
  | cons ref rest ih =>
    unfold Ctx.liveFrom at hp
    cases hskip : (seen.contains ref || Ctx.isResOf u ref) with
    | true =>
      rw [hskip, if_pos rfl] at hp
      exact ih hp
    | false =>
      rw [hskip, if_neg (by simp)] at hp
      cases hty : ctx.tyOf ref with
      | none =>
        simp only [hty] at hp
        exact ih hp
      | some ty =>
        simp only [hty] at hp
        cases List.mem_cons.mp hp with
        | inl heq =>
          subst heq
          refine ⟨Ctx.mem_refs_of_tyOf hty, ?_⟩
          cases hres : Ctx.isResOf u ref with
          | false => rfl
          | true => simp [hres] at hskip
        | inr hmem => exact ih hmem

/-- The live part of a context has its values in the environment. -/
theorem mapM_liveAt {ctx : Ctx Ty} {env : Env Val} {cv : List (Tagged Val)}
    (hctx : ctx.refs.mapM env = some cv) (u : NodeId) (needed : List ValRef) :
    ∃ lv, (ctx.liveAt u needed).refs.mapM env = some lv := by
  refine mapM_some_of_forall fun x hx => mapM_mem_isSome hctx ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact (Ctx.mem_liveFrom hp).1

/-- The live part of a context keeps its values when node `u` binds its outputs. -/
theorem mapM_liveAt_bind {ctx : Ctx Ty} {env : Env Val} {u : NodeId} {needed : List ValRef}
    {lv : List (Tagged Val)} (outs : List (Tagged Val))
    (h : (ctx.liveAt u needed).refs.mapM env = some lv) :
    (ctx.liveAt u needed).refs.mapM (env.bind u outs) = some lv := by
  rw [← h]
  refine mapM_congr fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact Env.bind_of_not_res env outs (Ctx.mem_liveFrom hp).2

theorem mapM_resFrom {env : Env Val} {u : NodeId} :
    ∀ {tys : List Ty} {pre outs : List (Tagged Val)}, outs.length = tys.length →
      (Ctx.resFrom u pre.length tys).refs.mapM (env.bind u (pre ++ outs)) = some outs := by
  intro tys
  induction tys with
  | nil =>
    intro pre outs h
    cases outs with
    | nil => rfl
    | cons _ _ => cases h
  | cons ty tys ih =>
    intro pre outs h
    cases outs with
    | nil => cases h
    | cons x outs =>
      refine mapM_cons_some.mpr ⟨x, outs, ?_, ?_, rfl⟩
      · rw [Env.bind_self, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · have := ih (pre := pre ++ [x]) (outs := outs) (by simpa using h)
        rwa [List.length_append, List.append_assoc] at this

/-- The outputs of a node have their values after the node binds them. -/
theorem mapM_ofOuts (env : Env Val) (u : NodeId) {tys : List Ty} {outs : List (Tagged Val)}
    (h : outs.length = tys.length) :
    (Ctx.ofOuts u tys).refs.mapM (env.bind u outs) = some outs :=
  mapM_resFrom (pre := []) h

theorem mapM_argsFrom :
    ∀ {tys : List Ty} {pre args : List (Tagged Val)}, args.length = tys.length →
      (Ctx.argsFrom pre.length tys).refs.mapM (Env.ofArgs (pre ++ args)) = some args := by
  intro tys
  induction tys with
  | nil =>
    intro pre args h
    cases args with
    | nil => rfl
    | cons _ _ => cases h
  | cons ty tys ih =>
    intro pre args h
    cases args with
    | nil => cases h
    | cons x args =>
      refine mapM_cons_some.mpr ⟨x, args, ?_, ?_, rfl⟩
      · rw [Env.ofArgs_arg, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      · have := ih (pre := pre ++ [x]) (args := args) (by simpa using h)
        rwa [List.length_append, List.append_assoc] at this

/-- The arguments of a region have their values at its entry. -/
theorem mapM_ofArgs {tys : List Ty} {args : List (Tagged Val)} (h : args.length = tys.length) :
    (Ctx.ofArgs tys).refs.mapM (Env.ofArgs args) = some args :=
  mapM_argsFrom (pre := []) h

end Ports

/-! ### The simulation -/

section Simulation

variable {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
  {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

/-- A wire of references gives their values. -/
theorem pullWire_rel {K : List Ty} {ctx : Ctx Ty} {targets : List ValRef} {w : WiringDiagram S}
    (h : pullWire K ctx targets = some w) {env : Env Val} {kv cv tv : List (Tagged Val)}
    (hk : kv.length = K.length) (hctx : ctx.refs.mapM env = some cv)
    (htv : targets.mapM env = some tv) (s : State Part) :
    w.rel sem asBool (kv ++ cv) s (.ok (0, kv ++ tv, s)) := by
  obtain ⟨ps, tys, hps, rfl⟩ := pullWire_eq_some h
  rw [← hk] at hps ⊢
  exact WiringDiagram.wire_rel _ _ s (pullPorts_append (pullPorts_prefix kv cv)
    (Ctx.pull hctx hps htv))

/-- The outputs of a run of a region have the number of its output references. -/
def OutLen (R : Region S → StepRel Val Part) : Prop :=
  ∀ r args s outs s', R r args s (.ok (outs, s')) → outs.length = r.outVals.length

/-- The diagrams of `sub` have the runs of `R`: the diagram of a region with carried types `K`
takes the carried values and the arguments of a run to the carried values and the outputs, and
a run that stops is a run of the diagram that stops. -/
def LowerSpec (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (R : Region S → StepRel Val Part) (sub : List Ty → Region S → Option (WiringDiagram S)) :
    Prop :=
  ∀ K r w, sub K r = some w → w.Aligned ∧
    ∀ (kv args : List (Tagged Val)) (s : State Part)
      (o : Outcome (List (Tagged Val) × State Part)),
      kv.length = K.length → args.length = r.inVals.length → R r args s o →
      w.rel sem asBool (kv ++ args) s (o.map fun res => (0, kv ++ res.1, res.2))

/-- The round of a `theta` loop as a diagram has the rounds of the loop of the body. -/
theorem thetaRun_iter {R : StepRel Val Part} {g : WiringDiagram S} {n : Nat}
    {kv : List (Tagged Val)}
    (hok : ∀ (v v' : List (Tagged Val)) (c : Tagged Val) (b : Bool) (s s' : State Part),
      v.length = n → R v s (.ok (c :: v', s')) → asBool c = some b →
      v'.length = n ∧ g.rel sem asBool (kv ++ v) s (.ok (if b then 0 else 1, kv ++ v', s')))
    (hstop : ∀ (v : List (Tagged Val)) (s : State Part), v.length = n → R v s .stop →
      g.rel sem asBool (kv ++ v) s .stop)
    {v : List (Tagged Val)} {s : State Part} {o : Outcome (List (Tagged Val) × State Part)}
    (hrun : ThetaRun asBool R v s o) (hv : v.length = n) :
    (∀ outs s', o = .ok (outs, s') → outs.length = n) ∧
      ExitRel.iter (g.rel sem asBool) (kv ++ v) s (o.map fun res => (0, kv ++ res.1, res.2)) := by
  induction hrun with
  | done hb hc =>
    obtain ⟨hlen, hg⟩ := hok _ _ _ _ _ _ hv hb hc
    exact ⟨fun _ _ h => (by cases h; exact hlen), .done (c := 0) hg⟩
  | again hb hc _ ih =>
    obtain ⟨hlen, hg⟩ := hok _ _ _ _ _ _ hv hb hc
    obtain ⟨hlen', hiter⟩ := ih hlen
    exact ⟨hlen', .again hg hiter⟩
  | stop hb => exact ⟨fun _ _ h => (by cases h), .stop (hstop _ _ hv hb)⟩

/-- The wire of a loop round moves the flag to the last place. -/
theorem flagLast_rel {k n : Nat} {carried state : List Ty} {boolTy : Ty}
    {kv v' : List (Tagged Val)} {c : Tagged Val} (hk : kv.length = k) (hn : v'.length = n)
    (s : State Part) :
    (flagLast (S := S) k n carried state boolTy).rel sem asBool (kv ++ c :: v') s
      (.ok (0, kv ++ v' ++ [c], s)) := by
  subst hk hn
  refine WiringDiagram.wire_rel _ _ s (pullPorts_append (pullPorts_append
    (pullPorts_prefix kv (c :: v')) ?_) ?_)
  · have h := pullPorts_shift (kv ++ [c]) (WiringDiagram.pullPorts_range v')
    rwa [List.length_append, List.append_assoc] at h
  · refine mapM_cons_some.mpr ⟨c, [], ?_, rfl, rfl⟩
    rw [nth?_eq_getElem?, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

/-- The carried values and the values of a context have the number of their types. -/
theorem length_carried {K : List Ty} {ctx : Ctx Ty} {env : Env Val} {kv cv : List (Tagged Val)}
    (hk : kv.length = K.length) (hctx : ctx.refs.mapM env = some cv) :
    (kv ++ cv).length = (K ++ ctx.tys).length := by
  rw [List.length_append, List.length_append, hk, mapM_length hctx, Ctx.length_refs,
    Ctx.length_tys]

/-- The diagram of a node has the runs of the node: its input is the carried values and the
values of the context, and its output is the carried values, the values of the live part, and
the outputs of the node. -/
theorem lowerNode_spec {R : Region S → StepRel Val Part}
    {sub : List Ty → Region S → Option (WiringDiagram S)} (hsub : LowerSpec sem asBool R sub)
    (hlen : OutLen R) (harity : sem.OutArity) {cfg : LowerCfg S} {K : List Ty}
    {ctx live : Ctx Ty} {n : Node S} {w : WiringDiagram S} {outTys : List Ty}
    (h : lowerNode sub cfg K ctx live n = some (w, outTys)) :
    w.Aligned ∧
      ∀ {env : Env Val} {kv cv lv : List (Tagged Val)} {s : State Part}
        {o : Outcome (List (Tagged Val) × State Part)},
        kv.length = K.length → ctx.refs.mapM env = some cv → live.refs.mapM env = some lv →
        NodeRun sem asBool R env n s o →
        (∀ outs s', o = .ok (outs, s') → outs.length = outTys.length) ∧
          w.rel sem asBool (kv ++ cv) s (o.map fun res => (0, kv ++ (lv ++ res.1), res.2)) := by
  cases n with
  | op o vs es =>
    simp only [lowerNode] at h
    by_cases hvs : vs.length = (S.inVals o).length
    · rw [if_pos hvs] at h
      cases hw₀ : pullWire (S := S) K ctx (live.refs ++ vs) with
      | none => simp only [hw₀] at h; cases h
      | some w₀ =>
        simp only [hw₀] at h
        cases hseq : WiringDiagram.seq w₀ (WiringDiagram.opBox o (K ++ live.tys)) with
        | none => simp only [hseq] at h; cases h
        | some w' =>
          simp only [hseq] at h
          injection h with h
          injection h with h₁ h₂
          subst h₁ h₂
          have ha₀ := pullWire_aligned hw₀
          refine ⟨WiringDiagram.seq_aligned hseq ha₀ (WiringDiagram.opBox_aligned _ _), ?_⟩
          intro env kv cv lv s o hk hctx hlv hrun
          have hpass : (kv ++ lv).length = (K ++ live.tys).length := length_carried hk hlv
          cases hrun with
          | @op _ _ _ args outs _ s' hargs hstep =>
            have houts := outArity_stepGlobal harity hstep
            refine ⟨fun _ _ ho => (by cases ho; exact houts), ?_⟩
            have h₀ := pullWire_rel (sem := sem) (asBool := asBool) hw₀ hk hctx
              (mapM_append hlv hargs) s
            have h₁ := WiringDiagram.opBox_rel (sem := sem) (asBool := asBool) o
              (K ++ live.tys) hpass ((mapM_length hargs).trans hvs) houts hstep
            rw [List.append_assoc] at h₁
            have := WiringDiagram.seq_rel hseq ha₀ _ _ _ (.pass h₀ h₁)
            simpa only [Outcome.map, List.append_assoc] using this
          | @opStop _ _ _ args _ hargs hstop =>
            refine ⟨fun _ _ ho => (by cases ho), ?_⟩
            have h₀ := pullWire_rel (sem := sem) (asBool := asBool) hw₀ hk hctx
              (mapM_append hlv hargs) s
            have h₁ := WiringDiagram.opBox_rel_stop (sem := sem) (asBool := asBool) o
              (K ++ live.tys) hpass ((mapM_length hargs).trans hvs) hstop
            rw [List.append_assoc] at h₁
            exact WiringDiagram.seq_rel hseq ha₀ _ _ _ (.pass h₀ h₁)
    · rw [if_neg hvs] at h
      cases h
  | select outTys' c ts fs =>
    simp only [lowerNode] at h
    by_cases hlens : ts.length = outTys'.length ∧ fs.length = outTys'.length
    · rw [if_pos hlens] at h
      cases hw₀ : pullWire (S := S) K ctx (ctx.refs ++ [c]) with
      | none => simp only [hw₀] at h; cases h
      | some w₀ =>
        simp only [hw₀] at h
        cases hwT : pullWire (S := S) K ctx (live.refs ++ ts) with
        | none => simp only [hwT] at h; cases h
        | some wT =>
          simp only [hwT] at h
          cases hwF : pullWire (S := S) K ctx (live.refs ++ fs) with
          | none => simp only [hwF] at h; cases h
          | some wF =>
            simp only [hwF] at h
            cases hc : WiringDiagram.cond cfg.boolTy (K ++ ctx.tys) (K ++ live.tys ++ outTys')
                wT wF with
            | none => simp only [hc] at h; cases h
            | some wc =>
              simp only [hc] at h
              cases hseq : WiringDiagram.seq w₀ wc with
              | none => simp only [hseq] at h; cases h
              | some w' =>
                simp only [hseq] at h
                injection h with h
                injection h with h₁ h₂
                subst h₁ h₂
                have ha₀ := pullWire_aligned hw₀
                have haT := pullWire_aligned hwT
                have haF := pullWire_aligned hwF
                refine ⟨WiringDiagram.seq_aligned hseq ha₀
                  (WiringDiagram.cond_aligned hc haT haF), ?_⟩
                intro env kv cv lv s o hk hctx hlv hrun
                cases hrun with
                | @select _ _ _ _ flag b outs _ hflag hb houts =>
                  have hlenOuts : outs.length = outTys'.length := by
                    rw [mapM_length houts]
                    cases b
                    · exact hlens.2
                    · exact hlens.1
                  refine ⟨fun _ _ ho => (by cases ho; exact hlenOuts), ?_⟩
                  have h₀ := pullWire_rel (sem := sem) (asBool := asBool) hw₀ hk hctx
                    (mapM_append hctx (mapM_cons_some.mpr ⟨flag, [], hflag, rfl, rfl⟩)) s
                  have harm : (if b then wT else wF).rel sem asBool (kv ++ cv) s
                      ((Outcome.ok (kv ++ (lv ++ outs), s)).map fun r => (0, r)) := by
                    cases b with
                    | true => exact pullWire_rel hwT hk hctx (mapM_append hlv houts) s
                    | false => exact pullWire_rel hwF hk hctx (mapM_append hlv houts) s
                  have h₁ := WiringDiagram.cond_rel hc haT (length_carried hk hctx) hb harm
                  rw [List.append_assoc] at h₁
                  exact WiringDiagram.seq_rel hseq ha₀ _ _ _ (.pass h₀ h₁)
    · rw [if_neg hlens] at h
      cases h
  | gamma c vs es brs =>
    simp only [lowerNode] at h
    cases hbT : nth? brs 0 with
    | none => simp only [hbT] at h; cases h
    | some brT =>
      simp only [hbT] at h
      cases hbF : nth? brs 1 with
      | none => simp only [hbF] at h; cases h
      | some brF =>
        simp only [hbF] at h
        by_cases hlens : vs.length = brT.inVals.length ∧ vs.length = brF.inVals.length ∧
            brF.outVals.length = brT.outVals.length
        · rw [if_pos hlens] at h
          cases hw₀ : pullWire (S := S) K ctx (live.refs ++ vs ++ [c]) with
          | none => simp only [hw₀] at h; cases h
          | some w₀ =>
            simp only [hw₀] at h
            cases hwT : sub (K ++ live.tys) brT with
            | none => simp only [hwT] at h; cases h
            | some wT =>
              simp only [hwT] at h
              cases hwF : sub (K ++ live.tys) brF with
              | none => simp only [hwF] at h; cases h
              | some wF =>
                simp only [hwF] at h
                by_cases hout : ((nthD wT.outerOut 0 []).drop (K.length + live.length)).length =
                    brT.outVals.length
                · rw [if_pos hout] at h
                  cases hc : WiringDiagram.cond cfg.boolTy (K ++ live.tys ++ brT.inVals)
                      (K ++ live.tys ++ (nthD wT.outerOut 0 []).drop (K.length + live.length))
                      wT wF with
                  | none => simp only [hc] at h; cases h
                  | some wc =>
                    simp only [hc] at h
                    cases hseq : WiringDiagram.seq w₀ wc with
                    | none => simp only [hseq] at h; cases h
                    | some w' =>
                      simp only [hseq] at h
                      injection h with h
                      injection h with h₁ h₂
                      subst h₁ h₂
                      obtain ⟨haT, hspecT⟩ := hsub _ _ _ hwT
                      obtain ⟨haF, hspecF⟩ := hsub _ _ _ hwF
                      have ha₀ := pullWire_aligned hw₀
                      refine ⟨WiringDiagram.seq_aligned hseq ha₀
                        (WiringDiagram.cond_aligned hc haT haF), ?_⟩
                      intro env kv cv lv s o hk hctx hlv hrun
                      have hpass : (kv ++ lv).length = (K ++ live.tys).length :=
                        length_carried hk hlv
                      cases hrun with
                      | @gamma _ _ _ _ flag b br args _ _ hflag hb hbr hargs hsubrun =>
                        have hargsLen : args.length = vs.length := mapM_length hargs
                        rw [nth?_eq_getElem?] at hbT hbF
                        have hbr' : br = if b then brT else brF := by
                          cases b with
                          | true =>
                            have : brs[0]? = some br := hbr
                            rw [hbT] at this
                            injection this with this
                            exact this.symm
                          | false =>
                            have : brs[1]? = some br := hbr
                            rw [hbF] at this
                            injection this with this
                            exact this.symm
                        subst hbr'
                        have harm : (if b then wT else wF).rel sem asBool ((kv ++ lv) ++ args) s
                            ((o.map fun res => ((kv ++ lv) ++ res.1, res.2)).map
                              fun r => (0, r)) := by
                          rw [Outcome.map_map]
                          cases b with
                          | true =>
                            exact hspecT (kv ++ lv) args s o hpass (hargsLen.trans hlens.1)
                              hsubrun
                          | false =>
                            exact hspecF (kv ++ lv) args s o hpass (hargsLen.trans hlens.2.1)
                              hsubrun
                        have hpass' : ((kv ++ lv) ++ args).length =
                            (K ++ live.tys ++ brT.inVals).length := by
                          rw [List.length_append, List.length_append (as := K ++ live.tys),
                            hpass, hargsLen, hlens.1]
                        have h₁ := WiringDiagram.cond_rel hc haT hpass' hb harm
                        have h₀ := pullWire_rel (sem := sem) (asBool := asBool) hw₀ hk hctx
                          (mapM_append (mapM_append hlv hargs)
                            (mapM_cons_some.mpr ⟨flag, [], hflag, rfl, rfl⟩)) s
                        refine ⟨fun outs s' ho => ?_, ?_⟩
                        · subst ho
                          have := hlen _ _ _ _ _ hsubrun
                          rw [this, hout]
                          cases b
                          · exact hlens.2.2
                          · rfl
                        · simp only [List.append_assoc] at h₀ h₁
                          have := WiringDiagram.seq_rel hseq ha₀ _ _ _ (.pass h₀ h₁)
                          simpa only [Outcome.map_map, Function.comp_def, List.append_assoc]
                            using this
                · rw [if_neg hout] at h
                  cases h
        · rw [if_neg hlens] at h
          cases h
  | theta vs es body =>
    simp only [lowerNode] at h
    by_cases hlens : vs.length = body.inVals.length ∧
        body.outVals.length = body.inVals.length + 1
    · rw [if_pos hlens] at h
      cases hw₀ : pullWire (S := S) K ctx (live.refs ++ vs) with
      | none => simp only [hw₀] at h; cases h
      | some w₀ =>
        simp only [hw₀] at h
        cases hwB : sub (K ++ live.tys) body with
        | none => simp only [hwB] at h; cases h
        | some wB =>
          simp only [hwB] at h
          cases hwBr : WiringDiagram.seq wB (flagLast (K.length + live.length)
              body.inVals.length (K ++ live.tys) body.inVals cfg.boolTy) with
          | none => simp only [hwBr] at h; cases h
          | some wBr =>
            simp only [hwBr] at h
            cases hg : WiringDiagram.seq wBr
                (WiringDiagram.branch cfg.boolTy (K ++ live.tys ++ body.inVals)) with
            | none => simp only [hg] at h; cases h
            | some g =>
              simp only [hg] at h
              cases hl : WiringDiagram.iterate g with
              | none => simp only [hl] at h; cases h
              | some l =>
                simp only [hl] at h
                cases hseq : WiringDiagram.seq w₀ l with
                | none => simp only [hseq] at h; cases h
                | some w' =>
                  simp only [hseq] at h
                  injection h with h
                  injection h with h₁ h₂
                  subst h₁ h₂
                  obtain ⟨haB, hspecB⟩ := hsub _ _ _ hwB
                  have ha₀ := pullWire_aligned hw₀
                  have haBr := WiringDiagram.seq_aligned hwBr haB
                    (WiringDiagram.wire_aligned _ _ _)
                  have hag := WiringDiagram.seq_aligned hg haBr
                    (WiringDiagram.branch_aligned _ _)
                  have hal := WiringDiagram.iterate_aligned hl hag
                  refine ⟨WiringDiagram.seq_aligned hseq ha₀ hal, ?_⟩
                  intro env kv cv lv s o hk hctx hlv hrun
                  have hpass : (kv ++ lv).length = (K ++ live.tys).length :=
                    length_carried hk hlv
                  have hklen : (kv ++ lv).length = K.length + live.length := by
                    rw [hpass, List.length_append, Ctx.length_tys]
                  cases hrun with
                  | @theta _ _ _ args _ _ hargs hloop =>
                    have hv : args.length = body.inVals.length :=
                      (mapM_length hargs).trans hlens.1
                    obtain ⟨hlenOut, hiter⟩ := thetaRun_iter (sem := sem) (g := g)
                      (n := body.inVals.length) (kv := kv ++ lv)
                      (fun v v' c b s₁ s₂ hvn hbody hb => by
                        have hv' : v'.length = body.inVals.length := by
                          have := hlen _ _ _ _ _ hbody
                          rw [hlens.2, List.length_cons] at this
                          exact Nat.succ.inj this
                        refine ⟨hv', ?_⟩
                        have hB := hspecB (kv ++ lv) v s₁ _ hpass hvn hbody
                        have hrot := flagLast_rel (S := S) (sem := sem) (asBool := asBool)
                          (carried := K ++ live.tys) (state := body.inVals)
                          (boolTy := cfg.boolTy) (c := c) hklen hv' s₂
                        have hBr := WiringDiagram.seq_rel hwBr haB _ _ _ (.pass hB hrot)
                        have hpass' : ((kv ++ lv) ++ v').length =
                            (K ++ live.tys ++ body.inVals).length := by
                          rw [List.length_append, List.length_append (as := K ++ live.tys),
                            hpass, hv']
                        have hbranch := WiringDiagram.branch_rel (S := S) (sem := sem)
                          cfg.boolTy (K ++ live.tys ++ body.inVals) s₂ hpass' hb
                        exact WiringDiagram.seq_rel hg haBr _ _ _ (.pass hBr hbranch))
                      (fun v s₁ hvn hbody => by
                        have hB := hspecB (kv ++ lv) v s₁ _ hpass hvn hbody
                        exact WiringDiagram.seq_rel hg haBr _ _ _
                          (.stop (WiringDiagram.seq_rel hwBr haB _ _ _ (.stop hB))))
                      hloop hv
                    refine ⟨hlenOut, ?_⟩
                    have hloopRel := WiringDiagram.iterate_rel hl _ _ _ hiter
                    have h₀ := pullWire_rel (sem := sem) (asBool := asBool) hw₀ hk hctx
                      (mapM_append hlv hargs) s
                    simp only [List.append_assoc] at h₀ hloopRel
                    exact WiringDiagram.seq_rel hseq ha₀ _ _ _ (.pass h₀ hloopRel)
    · rw [if_neg hlens] at h
      cases h

/-- The diagram of a list of nodes has the runs of the list: its input is the carried values
and the values of the context, and its output is the carried values and the values of
`final`. -/
theorem lowerNodes_spec {R : Region S → StepRel Val Part}
    {sub : List Ty → Region S → Option (WiringDiagram S)} (hsub : LowerSpec sem asBool R sub)
    (hlen : OutLen R) (harity : sem.OutArity) {cfg : LowerCfg S} {K : List Ty} {r : Region S}
    {final : List ValRef} :
    ∀ {us : List NodeId} {ctx : Ctx Ty} {w : WiringDiagram S},
      lowerNodes sub cfg K r final ctx us = some w →
      w.Aligned ∧
        ∀ {env : Env Val} {kv cv : List (Tagged Val)} {s : State Part},
          kv.length = K.length → ctx.refs.mapM env = some cv →
          (∀ {env' : Env Val} {s' : State Part} {fv : List (Tagged Val)},
            NodesRun sem asBool R r us env s (.ok (env', s')) → final.mapM env' = some fv →
            w.rel sem asBool (kv ++ cv) s (.ok (0, kv ++ fv, s'))) ∧
          (NodesRun sem asBool R r us env s .stop → w.rel sem asBool (kv ++ cv) s .stop) := by
  intro us
  induction us with
  | nil =>
    intro ctx w h
    refine ⟨pullWire_aligned h, ?_⟩
    intro env kv cv s hk hctx
    refine ⟨?_, ?_⟩
    · intro env' s' fv hrun hfv
      cases hrun
      exact pullWire_rel h hk hctx hfv s
    · intro hrun
      cases hrun
  | cons u us ih =>
    intro ctx w h
    simp only [lowerNodes] at h
    cases hn : nth? r.nodes u with
    | none => simp only [hn] at h; cases h
    | some n =>
      simp only [hn] at h
      cases hw₁ : lowerNode sub cfg K ctx (ctx.liveAt u (r.neededAfter us final)) n with
      | none => simp only [hw₁] at h; cases h
      | some res =>
        obtain ⟨w₁, outTys⟩ := res
        simp only [hw₁] at h
        cases hw₂ : lowerNodes sub cfg K r final
            (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys) us with
        | none => simp only [hw₂] at h; cases h
        | some w₂ =>
          simp only [hw₂] at h
          obtain ⟨ha₁, hspec₁⟩ := lowerNode_spec hsub hlen harity hw₁
          obtain ⟨ha₂, hspec₂⟩ := ih hw₂
          refine ⟨WiringDiagram.seq_aligned h ha₁ ha₂, ?_⟩
          intro env kv cv s hk hctx
          obtain ⟨lv, hlv⟩ := mapM_liveAt hctx u (r.neededAfter us final)
          rw [nth?_eq_getElem?] at hn
          have hctx' : ∀ {outs : List (Tagged Val)}, outs.length = outTys.length →
              (ctx.liveAt u (r.neededAfter us final) ++ Ctx.ofOuts u outTys).refs.mapM
                (env.bind u outs) = some (lv ++ outs) := by
            intro outs houts
            unfold Ctx.refs
            rw [List.map_append]
            exact mapM_append (mapM_liveAt_bind outs hlv) (mapM_ofOuts env u houts)
          refine ⟨?_, ?_⟩
          · intro env' s' fv hrun hfv
            cases hrun with
            | cons hn' hnode hrest =>
              rw [hn] at hn'
              cases hn'
              obtain ⟨houts, h₁⟩ := hspec₁ hk hctx hlv hnode
              have h₂ := (hspec₂ hk (hctx' (houts _ _ rfl))).1 hrest hfv
              exact WiringDiagram.seq_rel h ha₁ _ _ _ (.pass h₁ h₂)
          · intro hrun
            cases hrun with
            | cons hn' hnode hrest =>
              rw [hn] at hn'
              cases hn'
              obtain ⟨houts, h₁⟩ := hspec₁ hk hctx hlv hnode
              have h₂ := (hspec₂ hk (hctx' (houts _ _ rfl))).2 hrest
              exact WiringDiagram.seq_rel h ha₁ _ _ _ (.pass h₁ h₂)
            | stop hn' hnode =>
              rw [hn] at hn'
              cases hn'
              obtain ⟨_, h₁⟩ := hspec₁ hk hctx hlv hnode
              exact WiringDiagram.seq_rel h ha₁ _ _ _ (.stop h₁)

/-- The outputs of a sequential run of a region have the number of its output references. -/
theorem outLen_runSeqAt (pick : Region S → List NodeId) (d : Nat) :
    OutLen (RunSeqAt sem asBool pick d) := by
  intro r args s outs s' h
  cases d with
  | zero => exact absurd h id
  | succ d =>
    obtain ⟨env, _, hout⟩ := h
    exact mapM_length hout

/-- The simulation of the lowering: the diagram of a region takes the carried values and the
arguments of a sequential run to the carried values and the outputs of the run, and a run that
stops is a run of the diagram that stops. -/
theorem lowerRegion_spec (harity : sem.OutArity) (cfg : LowerCfg S) :
    ∀ (fuel d : Nat),
      LowerSpec sem asBool (RunSeqAt sem asBool cfg.pick d) (lowerRegion cfg fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d K r w h
    cases h
  | succ fuel ih =>
    intro d K r w h
    cases d with
    | zero =>
      obtain ⟨ha, _⟩ := lowerNodes_spec (sem := sem) (asBool := asBool) (ih 0)
        (outLen_runSeqAt cfg.pick 0) harity h
      exact ⟨ha, fun _ _ _ _ _ _ hrun => absurd hrun id⟩
    | succ d =>
      obtain ⟨ha, hspec⟩ := lowerNodes_spec (sem := sem) (asBool := asBool) (ih d)
        (outLen_runSeqAt cfg.pick d) harity h
      refine ⟨ha, ?_⟩
      intro kv args s o hk hargs hrun
      obtain ⟨hok, hstop⟩ := hspec (env := Env.ofArgs args) (s := s) hk (mapM_ofArgs hargs)
      cases o with
      | ok res =>
        obtain ⟨outs, s'⟩ := res
        obtain ⟨env, hnodes, hout⟩ := hrun
        exact hok hnodes hout
      | stop => exact hstop hrun
      | fault => exact absurd hrun id

/-- A sequential run of a region with a result is a run of its diagram to exit `0` with the
same output values and the same state. -/
theorem lowerRegion_runs (harity : sem.OutArity) {cfg : LowerCfg S} {fuel : Nat} {r : Region S}
    {w : WiringDiagram S} (h : lowerRegion cfg fuel [] r = some w) {args outs : List (Tagged Val)}
    {s s' : State Part} (hargs : args.length = r.inVals.length)
    (hrun : RunSeq sem asBool cfg.pick r args s (.ok (outs, s'))) :
    w.Runs sem asBool 0 args s 0 outs s' := by
  obtain ⟨d, hrun⟩ := hrun
  exact ((lowerRegion_spec harity cfg fuel d) [] r w h).2 [] args s _ rfl hargs hrun

/-- A sequential run of a region that stops is a run of its diagram that stops. -/
theorem lowerRegion_stops (harity : sem.OutArity) {cfg : LowerCfg S} {fuel : Nat} {r : Region S}
    {w : WiringDiagram S} (h : lowerRegion cfg fuel [] r = some w) {args : List (Tagged Val)}
    {s : State Part} (hargs : args.length = r.inVals.length)
    (hrun : RunSeq sem asBool cfg.pick r args s .stop) :
    w.Stops sem asBool 0 args s := by
  obtain ⟨d, hrun⟩ := hrun
  exact ((lowerRegion_spec harity cfg fuel d) [] r w h).2 [] args s _ rfl hargs hrun

end Simulation

end Region

end Sonatina
