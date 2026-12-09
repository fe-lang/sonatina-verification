import Sonatina.Lowering

/-!
# Motion of an operation out of a sub-region

Three rewrites of a Layer 1 region move the first operation of a sub-region to the place before
the node of the sub-region. The operation has no effect token and reads arguments of the
sub-region only. Its outputs become new arguments of the sub-region.

- `hoistTheta` moves an operation of a `theta` body whose arguments the loop does not change:
  the loop-invariant code motion of Lawrence, "Optimizing compilation with the Value State
  Dependence Graph", University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4.1.
  The body of a `theta` runs one time at least, so the moved operation runs only in a run
  where the operation of the body runs.
- `rotateTheta` moves an operation of a `theta` body whose arguments the loop changes. The body
  computes the operation for the next round at its end: the loop is one operation ahead of its
  test (software pipelining, §5.4 of the same report). The last round computes the operation
  one more time, so the rewrite needs a result of the operation on each input (`RotSafe`).
- `hoistGamma` moves an operation of the first branch of a `gamma`. A run that takes the other
  branch computes the operation also, so the rewrite needs a result of the operation in each
  run (`SpecSafe`; `specOp?` names the operation and its arguments).

`atBranch` applies a rewrite to one sub-region of a node. Each rewrite gives its input when the
region does not have the form, and each has the sequential runs of its input in the order of
the node table (`tableOrder`), with a result or with a stop: `hoistTheta_runs`,
`rotateTheta_runs`, `hoistGamma_runs`, and `atBranch_runs`.
-/

set_option autoImplicit false

namespace Sonatina

/-- An effect reference with its node number changed by `σ`. -/
def EffRef.mapNode {Eff : Type} (σ : NodeId → NodeId) : EffRef Eff → EffRef Eff
  | .entry e => .entry e
  | .after u e => .after (σ u) e

namespace Region

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-! ### Syntax -/

/-- The schedule of a region in the order of its node table. -/
def tableOrder (r : Region S) : List NodeId := List.range r.nodes.length

/-- A node with its value references changed by `τ` and the node numbers of its effect
references changed by `σ`. -/
def mapRefs (τ : ValRef → ValRef) (σ : NodeId → NodeId) : Node S → Node S
  | .op o vs es => .op o (vs.map τ) (es.map fun p => (p.1, p.2.mapNode σ))
  | .select tys c ts fs => .select tys (τ c) (ts.map τ) (fs.map τ)
  | .gamma c vs es brs => .gamma (τ c) (vs.map τ) (es.map fun p => (p.1, p.2.mapNode σ)) brs
  | .theta vs es body => .theta (vs.map τ) (es.map fun p => (p.1, p.2.mapNode σ)) body

/-- The number of a node after the insertion of a node at `u`. -/
def shiftAt (u j : NodeId) : NodeId := if j < u then j else j + 1

/-- A reference after the insertion of a node at `u`. -/
def shiftRef (u : NodeId) : ValRef → ValRef
  | .arg i => .arg i
  | .res j p => .res (shiftAt u j) p

/-- A reference after the removal of node `0`, whose outputs are the arguments from `n`. -/
def dropRef (n : Nat) : ValRef → ValRef
  | .arg i => .arg i
  | .res 0 p => .arg (n + p)
  | .res (j + 1) p => .res j p

/-- A region without its first node. The outputs of the node are new arguments with the types
`outTys`, after the `n` arguments of the region. The region has the nodes `tail` after its
nodes and the output values `extra` after its output values. -/
def dropFirst (n : Nat) (outTys : List Ty) (tail : List (Node S)) (extra : List ValRef)
    (b : Region S) : Region S :=
  .mk (b.inVals ++ outTys) b.inEffs
    ((b.nodes.drop 1).map (mapRefs (dropRef n) Nat.pred) ++ tail)
    (b.outVals.map (dropRef n) ++ extra)
    (b.outEffs.map fun p => (p.1, p.2.mapNode Nat.pred))

/-- A region with new arguments that it does not read. -/
def addArgs (outTys : List Ty) (b : Region S) : Region S :=
  .mk (b.inVals ++ outTys) b.inEffs b.nodes b.outVals b.outEffs

/-- A node after the insertion of a node at `w`. -/
def shiftNode (w : NodeId) : Node S → Node S := mapRefs (shiftRef w) (shiftAt w)

/-- A region with the node `new` at the place `w` and the node `n'` in the place of its node
`u`, which is at `u + 1` after the insertion. The place `w` is not after `u`. -/
def insertAt (w u : NodeId) (new n' : Node S) (r : Region S) : Region S :=
  .mk r.inVals r.inEffs
    ((r.nodes.take w).map (shiftNode w) ++ new ::
      (((r.nodes.drop w).take (u - w)).map (shiftNode w) ++ n' ::
        (r.nodes.drop (u + 1)).map (shiftNode w)))
    (r.outVals.map (shiftRef w))
    (r.outEffs.map fun p => (p.1, p.2.mapNode (shiftAt w)))

/-- The argument numbers of a list of references, when each one is an argument below `n`. -/
def argIdxs (n : Nat) : List ValRef → Option (List Nat)
  | [] => some []
  | .arg i :: rest =>
      match Nat.blt i n, argIdxs n rest with
      | true, some is => some (i :: is)
      | true, none => none
      | false, _ => none
  | .res _ _ :: _ => none

/-- The operation of a node and its value arguments, when the node is an operation. -/
def op? : Node S → Option (S.Op × List ValRef)
  | .op o vs _ => some (o, vs)
  | .select _ _ _ _ => none
  | .gamma _ _ _ _ => none
  | .theta _ _ _ => none

/-- The first node of a region, when it is an operation without effect tokens whose arguments
are arguments of the region below `n`: the operation and the argument numbers. -/
def firstOp? (n : Nat) (b : Region S) : Option (S.Op × List Nat) :=
  match b.nodes with
  | [] => none
  | node :: _ =>
      match op? node with
      | none => none
      | some (o, as) =>
          match (S.effects o).isEmpty, argIdxs n as with
          | true, some is => some (o, is)
          | true, none => none
          | false, _ => none

/-- The parts of a node that is a `theta`. -/
def theta? : Node S → Option (List ValRef × List (Eff × EffRef Eff) × Region S)
  | .theta vs es b => some (vs, es, b)
  | .op _ _ _ => none
  | .select _ _ _ _ => none
  | .gamma _ _ _ _ => none

/-- The parts of a node that is a `gamma` of two branches. -/
def gamma2? : Node S →
    Option (ValRef × List ValRef × List (Eff × EffRef Eff) × Region S × Region S)
  | .gamma c vs es brs =>
      match brs with
      | [] => none
      | bT :: rest =>
          match rest with
          | [] => none
          | bF :: rest' =>
              match rest' with
              | [] => some (c, vs, es, bT, bF)
              | _ :: _ => none
  | .op _ _ _ => none
  | .select _ _ _ _ => none
  | .theta _ _ _ => none

/-- The node before a sub-region that computes the operation `o` on the values at the places
`is` of the references `vs`. -/
def outerOp (o : S.Op) (vs : List ValRef) (is : List Nat) : Node S :=
  .op o (is.map fun i => nthD vs i (.arg 0)) []

/-- Each argument of `is` is an output value of the body that the loop does not change. -/
def invariantArgs (b : Region S) (is : List Nat) : Bool :=
  is.all fun i => decide (nth? b.outVals (i + 1) = some (.arg i))

/-- The region with the first operation of the body of the `theta` at node `u` before the
`theta`, when the loop does not change the arguments of the operation. -/
def hoistTheta (u : NodeId) (r : Region S) : Region S :=
  match nth? r.nodes u with
  | none => r
  | some node =>
      match theta? node with
      | none => r
      | some (vs, es, b) =>
          match firstOp? vs.length b with
          | none => r
          | some (o, is) =>
              match decide (b.outVals.length = vs.length + 1) && invariantArgs b is with
              | false => r
              | true =>
                  insertAt u u (outerOp o (vs.map (shiftRef u)) is)
                    (.theta (vs.map (shiftRef u) ++ (Ctx.ofOuts u (S.outVals o)).refs)
                      (es.map fun p => (p.1, p.2.mapNode (shiftAt u)))
                      (dropFirst vs.length (S.outVals o) []
                        (Ctx.argsFrom vs.length (S.outVals o)).refs b))
                    r

/-- The body of a `theta` of `n` loop values without its first operation `o`, with the
operation for the next round at its end. -/
def rotBody (n : Nat) (o : S.Op) (is : List Nat) (b : Region S) : Region S :=
  dropFirst n (S.outVals o) [outerOp o ((b.outVals.drop 1).map (dropRef n)) is]
    (Ctx.ofOuts (b.nodes.length - 1) (S.outVals o)).refs b

/-- The region with the first operation of the body of the `theta` at node `u` before the
`theta` and, for the next round, at the end of the body. -/
def rotateTheta (u : NodeId) (r : Region S) : Region S :=
  match nth? r.nodes u with
  | none => r
  | some node =>
      match theta? node with
      | none => r
      | some (vs, es, b) =>
          match firstOp? vs.length b with
          | none => r
          | some (o, is) =>
              match decide (b.outVals.length = vs.length + 1) with
              | false => r
              | true =>
                  insertAt u u (outerOp o (vs.map (shiftRef u)) is)
                    (.theta (vs.map (shiftRef u) ++ (Ctx.ofOuts u (S.outVals o)).refs)
                      (es.map fun p => (p.1, p.2.mapNode (shiftAt u)))
                      (rotBody vs.length o is b))
                    r

/-- The operation that `hoistGamma` moves before the `gamma` at node `u`, with its arguments in
the region. -/
def specOp? (u : NodeId) (r : Region S) : Option (S.Op × List ValRef) :=
  match nth? r.nodes u with
  | none => none
  | some node =>
      match gamma2? node with
      | none => none
      | some (_, vs, _, bT, _) =>
          match firstOp? vs.length bT with
          | none => none
          | some (o, is) => some (o, is.map fun i => nthD vs i (.arg 0))

/-- The region with the first operation of the first branch of the `gamma` at node `u` at the
place `w`, which is not after `u`. -/
def hoistGamma (w u : NodeId) (r : Region S) : Region S :=
  match nth? r.nodes u with
  | none => r
  | some node =>
      match gamma2? node with
      | none => r
      | some (c, vs, es, bT, bF) =>
          match firstOp? vs.length bT with
          | none => r
          | some (o, is) =>
              match Nat.ble w u with
              | false => r
              | true =>
                  insertAt w u (outerOp o (vs.map (shiftRef w)) is)
                    (.gamma (shiftRef w c)
                      (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs)
                      (es.map fun p => (p.1, p.2.mapNode (shiftAt w)))
                      [dropFirst vs.length (S.outVals o) [] [] bT, addArgs (S.outVals o) bF])
                    r

/-- A list with `f` at its place `j`. -/
def mapAt {α : Type} (f : α → α) : Nat → List α → List α
  | _, [] => []
  | 0, x :: xs => f x :: xs
  | j + 1, x :: xs => x :: mapAt f j xs

/-- A node with `f` at its sub-region `j`. -/
def nodeAtBranch (j : Nat) (f : Region S → Region S) : Node S → Node S
  | .op o vs es => .op o vs es
  | .select tys c ts fs => .select tys c ts fs
  | .gamma c vs es brs => .gamma c vs es (mapAt f j brs)
  | .theta vs es b =>
      match j with
      | 0 => .theta vs es (f b)
      | _ + 1 => .theta vs es b

/-- A region with `f` at the sub-region `j` of its node `u`. -/
def atBranch (u : NodeId) (j : Nat) (f : Region S → Region S) (r : Region S) : Region S :=
  .mk r.inVals r.inEffs (mapAt (nodeAtBranch j f) u r.nodes) r.outVals r.outEffs

/-- The sub-region `j` of a node. -/
def branch? (j : Nat) : Node S → Option (Region S)
  | .op _ _ _ => none
  | .select _ _ _ _ => none
  | .gamma _ _ _ brs => nth? brs j
  | .theta _ _ b =>
      match j with
      | 0 => some b
      | _ + 1 => none

/-- The sub-region `j` of the node `u` of a region. -/
def subAt (u : NodeId) (j : Nat) (r : Region S) : Option (Region S) :=
  match nth? r.nodes u with
  | none => none
  | some node => branch? j node

/-! ### Environments under a change of references -/

section Runs

variable {Val : Ty → Type} {Part : Eff → Type}

/-- The environment `env'` has, at the image of each reference, the value of `env`. -/
def Ext (τ : ValRef → ValRef) (env env' : Env Val) : Prop :=
  ∀ ref v, env ref = some v → env' (τ ref) = some v

/-- Each place of `outs` has its value in `outs'`. -/
def Pre (outs outs' : List (Tagged Val)) : Prop :=
  ∀ (p : Nat) (x : Tagged Val), outs[p]? = some x → outs'[p]? = some x

theorem Pre.refl (outs : List (Tagged Val)) : Pre outs outs := fun _ _ h => h

theorem Pre.append (outs ys : List (Tagged Val)) : Pre outs (outs ++ ys) := by
  intro p x h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
  exact h

theorem mapM_ext {τ : ValRef → ValRef} {env env' : Env Val} (h : Ext τ env env') :
    ∀ {vs : List ValRef} {vals : List (Tagged Val)}, vs.mapM env = some vals →
      (vs.map τ).mapM env' = some vals := by
  intro vs
  induction vs with
  | nil => intro vals hv; simpa using hv
  | cons x xs ih =>
    intro vals hv
    obtain ⟨y, ys, hy, hys, rfl⟩ := mapM_cons_some.mp hv
    rw [List.map_cons]
    exact mapM_cons_some.mpr ⟨y, ys, h _ _ hy, ih hys, rfl⟩

theorem mapM_mono {env env' : Env Val} (h : Ext id env env') {vs : List ValRef}
    {vals : List (Tagged Val)} (hv : vs.mapM env = some vals) : vs.mapM env' = some vals := by
  have := mapM_ext h hv
  rwa [List.map_id] at this

theorem bind_ne (env : Env Val) {w : NodeId} (outs : List (Tagged Val)) {ref : ValRef}
    (h : ∀ q, ref ≠ .res w q) : env.bind w outs ref = env ref := by
  cases ref with
  | arg i => rfl
  | res u p =>
    have hne : u ≠ w := fun heq => h p (by rw [heq])
    simp [Env.bind, hne]

theorem Ext.bind {τ : ValRef → ValRef} {σ : NodeId → NodeId} {u : NodeId} {env env' : Env Val}
    {outs outs' : List (Tagged Val)} (h : Ext τ env env') (hp : Pre outs outs')
    (hu : ∀ p, τ (.res u p) = .res (σ u) p)
    (hne : ∀ ref, (∀ p, ref ≠ .res u p) → ∀ q, τ ref ≠ .res (σ u) q) :
    Ext τ (env.bind u outs) (env'.bind (σ u) outs') := by
  intro ref v hv
  by_cases hr : ∃ p, ref = .res u p
  · obtain ⟨p, rfl⟩ := hr
    rw [hu]
    rw [Env.bind_self] at hv ⊢
    exact hp _ _ hv
  · have hr' : ∀ p, ref ≠ .res u p := fun p heq => hr ⟨p, heq⟩
    rw [bind_ne env outs hr'] at hv
    rw [bind_ne env' outs' (hne ref hr')]
    exact h _ _ hv

theorem Ext.bind_fresh {τ : ValRef → ValRef} {env env' : Env Val} (h : Ext τ env env')
    {w : NodeId} (outs : List (Tagged Val)) (hw : ∀ ref q, τ ref ≠ .res w q) :
    Ext τ env (env'.bind w outs) := by
  intro ref v hv
  rw [bind_ne env' outs (hw ref)]
  exact h _ _ hv

variable [DecidableEq Eff]

/-- Node `n'` under an extension of the environment has the runs of node `n`, with outputs
that extend the outputs of `n`. -/
def NodeSim (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (sub sub' : Region S → StepRel Val Part) (τ : ValRef → ValRef) (n n' : Node S) : Prop :=
  ∀ (env env' : Env Val) (s : State Part), Ext τ env env' →
    (∀ outs s₁, NodeRun sem asBool sub env n s (.ok (outs, s₁)) →
      ∃ outs', NodeRun sem asBool sub' env' n' s (.ok (outs', s₁)) ∧ Pre outs outs') ∧
    (NodeRun sem asBool sub env n s .stop → NodeRun sem asBool sub' env' n' s .stop)

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

theorem NodeRun.rename {sub : Region S → StepRel Val Part} {τ : ValRef → ValRef}
    (σ : NodeId → NodeId) {env env' : Env Val} (h : Ext τ env env') {n : Node S}
    {s : State Part} {o : Outcome (List (Tagged Val) × State Part)}
    (hrun : NodeRun sem asBool sub env n s o) :
    NodeRun sem asBool sub env' (mapRefs τ σ n) s o := by
  cases hrun with
  | op ha hs => exact .op (mapM_ext h ha) hs
  | opStop ha hs => exact .opStop (mapM_ext h ha) hs
  | @select _ _ _ _ _ b _ _ hc hb ho =>
    have ho' := mapM_ext h ho
    cases b with
    | true => exact .select (b := true) (h _ _ hc) hb ho'
    | false => exact .select (b := false) (h _ _ hc) hb ho'
  | gamma hc hb hbr ha hsub => exact .gamma (h _ _ hc) hb hbr (mapM_ext h ha) hsub
  | theta ha hloop => exact .theta (mapM_ext h ha) hloop

theorem NodeRun.weaken {sub : Region S → StepRel Val Part} {env env' : Env Val}
    (h : Ext id env env') {n : Node S} {s : State Part}
    {o : Outcome (List (Tagged Val) × State Part)} (hrun : NodeRun sem asBool sub env n s o) :
    NodeRun sem asBool sub env' n s o := by
  cases hrun with
  | op ha hs => exact .op (mapM_mono h ha) hs
  | opStop ha hs => exact .opStop (mapM_mono h ha) hs
  | select hc hb ho => exact .select (h _ _ hc) hb (mapM_mono h ho)
  | gamma hc hb hbr ha hsub => exact .gamma (h _ _ hc) hb hbr (mapM_mono h ha) hsub
  | theta ha hloop => exact .theta (mapM_mono h ha) hloop

theorem NodeSim.rename (sub : Region S → StepRel Val Part) (τ : ValRef → ValRef)
    (σ : NodeId → NodeId) (n : Node S) : NodeSim sem asBool sub sub τ n (mapRefs τ σ n) :=
  fun _ _ _ h => ⟨fun outs _ hr => ⟨outs, hr.rename σ h, Pre.refl outs⟩, fun hr => hr.rename σ h⟩

theorem NodeSim.weaken (sub : Region S → StepRel Val Part) (n : Node S) :
    NodeSim sem asBool sub sub id n n :=
  fun _ _ _ h => ⟨fun outs _ hr => ⟨outs, hr.weaken h, Pre.refl outs⟩, fun hr => hr.weaken h⟩

/-- A list of nodes with a result, in a region that has a simulating node at the image of each
node number. -/
theorem NodesRun.sim_ok {sub sub' : Region S → StepRel Val Part} {r r' : Region S}
    {τ : ValRef → ValRef} {σ : NodeId → NodeId} :
    ∀ {us : List NodeId} {env env' : Env Val} {s : State Part} {env₂ : Env Val}
      {s₂ : State Part},
      (∀ u ∈ us, ∀ n, r.nodes[u]? = some n →
        ∃ n', r'.nodes[σ u]? = some n' ∧ NodeSim sem asBool sub sub' τ n n') →
      (∀ u ∈ us, ∀ (e e' : Env Val) (outs outs' : List (Tagged Val)), Ext τ e e' →
        Pre outs outs' → Ext τ (e.bind u outs) (e'.bind (σ u) outs')) →
      Ext τ env env' → NodesRun sem asBool sub r us env s (.ok (env₂, s₂)) →
      ∃ env₂', NodesRun sem asBool sub' r' (us.map σ) env' s (.ok (env₂', s₂)) ∧
        Ext τ env₂ env₂' := by
  intro us
  induction us with
  | nil =>
    intro env env' s env₂ s₂ _ _ hext hrun
    cases hrun
    exact ⟨env', .nil, hext⟩
  | cons u us ih =>
    intro env env' s env₂ s₂ hnode hbind hext hrun
    cases hrun with
    | cons hn hrunn hrest =>
      obtain ⟨n', hn', hsim⟩ := hnode u (List.mem_cons_self ..) _ hn
      obtain ⟨outs', hrunn', hpre⟩ := (hsim _ _ _ hext).1 _ _ hrunn
      obtain ⟨env₂', hrest', hext₂⟩ := ih (fun u' hu' => hnode u' (List.mem_cons_of_mem _ hu'))
        (fun u' hu' => hbind u' (List.mem_cons_of_mem _ hu'))
        (hbind u (List.mem_cons_self ..) _ _ _ _ hext hpre) hrest
      exact ⟨env₂', .cons hn' hrunn' hrest', hext₂⟩

/-- A list of nodes with a stop, in a region that has a simulating node at the image of each
node number. -/
theorem NodesRun.sim_stop {sub sub' : Region S → StepRel Val Part} {r r' : Region S}
    {τ : ValRef → ValRef} {σ : NodeId → NodeId} :
    ∀ {us : List NodeId} {env env' : Env Val} {s : State Part},
      (∀ u ∈ us, ∀ n, r.nodes[u]? = some n →
        ∃ n', r'.nodes[σ u]? = some n' ∧ NodeSim sem asBool sub sub' τ n n') →
      (∀ u ∈ us, ∀ (e e' : Env Val) (outs outs' : List (Tagged Val)), Ext τ e e' →
        Pre outs outs' → Ext τ (e.bind u outs) (e'.bind (σ u) outs')) →
      Ext τ env env' → NodesRun sem asBool sub r us env s .stop →
      NodesRun sem asBool sub' r' (us.map σ) env' s .stop := by
  intro us
  induction us with
  | nil =>
    intro env env' s _ _ _ hrun
    cases hrun
  | cons u us ih =>
    intro env env' s hnode hbind hext hrun
    cases hrun with
    | cons hn hrunn hrest =>
      obtain ⟨n', hn', hsim⟩ := hnode u (List.mem_cons_self ..) _ hn
      obtain ⟨outs', hrunn', hpre⟩ := (hsim _ _ _ hext).1 _ _ hrunn
      exact .cons hn' hrunn' (ih (fun u' hu' => hnode u' (List.mem_cons_of_mem _ hu'))
        (fun u' hu' => hbind u' (List.mem_cons_of_mem _ hu'))
        (hbind u (List.mem_cons_self ..) _ _ _ _ hext hpre) hrest)
    | stop hn hrunn =>
      obtain ⟨n', hn', hsim⟩ := hnode u (List.mem_cons_self ..) _ hn
      exact .stop hn' ((hsim _ _ _ hext).2 hrunn)

/-- A list of nodes changes the environment at the outputs of its nodes only. -/
theorem NodesRun.env_eq {sub : Region S → StepRel Val Part} {r : Region S} :
    ∀ {us : List NodeId} {env : Env Val} {s : State Part} {env₂ : Env Val} {s₂ : State Part},
      NodesRun sem asBool sub r us env s (.ok (env₂, s₂)) →
      ∀ ref, (∀ w q, ref = .res w q → w ∉ us) → env₂ ref = env ref := by
  intro us
  induction us with
  | nil =>
    intro env s env₂ s₂ h ref _
    cases h
    rfl
  | cons u us ih =>
    intro env s env₂ s₂ h ref href
    cases h with
    | cons hn hrunn hrest =>
      rw [ih hrest ref fun w q hw hmem => href w q hw (List.mem_cons_of_mem _ hmem)]
      exact bind_ne env _ fun q hq => href u q hq (List.mem_cons_self ..)

/-- An operation without effect tokens leaves the state, and its step is the same in each
state. -/
theorem stepGlobal_pure (hlaw : sem.Lawful) {o : S.Op} (heff : S.effects o = [])
    {args outs : List (Tagged Val)} {s s' : State Part}
    (h : sem.stepGlobal o args s = some (outs, s')) :
    s' = s ∧ ∀ s₂, sem.stepGlobal o args s₂ = some (outs, s₂) := by
  unfold OpSem.stepGlobal at h ⊢
  rw [heff] at h ⊢
  simp only [readFootprint, List.map_nil] at h ⊢
  cases he : sem.eval o args [] with
  | none => rw [he] at h; cases h
  | some res =>
    obtain ⟨outs₁, fp'⟩ := res
    rw [he] at h
    have hfp : fp' = [] := by
      cases fp' with
      | nil => rfl
      | cons p rest =>
        have hmem := hlaw.footprint_sub o args [] outs₁ (p :: rest) he p (List.mem_cons_self ..)
        rw [heff] at hmem
        cases hmem
    subst hfp
    simp only [applyFootprint, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun s₂ => rfl⟩

/-- A step with a result is not a stop. -/
theorem stepGlobal_not_stop {o : S.Op} {args : List (Tagged Val)} {s : State Part}
    {res : List (Tagged Val) × State Part} (h : sem.stepGlobal o args s = some res)
    (hstop : sem.stepOutcome o args s = .stop) : False := by
  rw [(sem.stepGlobal_eq_some_iff o args s res).mp h] at hstop
  cases hstop

/-- The first node of a region in table order, when it is an operation: its result and the
run of the other nodes, or its stop. -/
theorem NodesRun.first_op {sub : Region S → StepRel Val Part} {b : Region S} {o : S.Op}
    {as : List ValRef} {es : List (Eff × EffRef Eff)} {rest : List (Node S)}
    (hb : b.nodes = .op o as es :: rest) {env : Env Val} {s : State Part}
    {out : Outcome (Env Val × State Part)}
    (h : NodesRun sem asBool sub b (tableOrder b) env s out) :
    (∃ av y s₁, as.mapM env = some av ∧ sem.stepGlobal o av s = some (y, s₁) ∧
        NodesRun sem asBool sub b ((List.range rest.length).map Nat.succ) (env.bind 0 y) s₁
          out) ∨
      (∃ av, as.mapM env = some av ∧ sem.stepOutcome o av s = .stop ∧ out = .stop) := by
  unfold tableOrder at h
  rw [hb, List.length_cons, List.range_succ_eq_map] at h
  cases h with
  | cons hn hrunn hrest =>
    rw [hb] at hn
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
    subst hn
    cases hrunn with
    | op ha hs => exact .inl ⟨_, _, _, ha, hs, hrest⟩
  | stop hn hrunn =>
    rw [hb] at hn
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hn
    subst hn
    cases hrunn with
    | opStop ha hs => exact .inr ⟨_, ha, hs, rfl⟩

/-! ### A region without its first node -/

omit [DecidableEq Eff] in
theorem dropFirst_nodes {b : Region S} {n₀ : Node S} {rest : List (Node S)}
    (hb : b.nodes = n₀ :: rest) (n : Nat) (outTys : List Ty) (tail : List (Node S))
    (extra : List ValRef) :
    (dropFirst n outTys tail extra b).nodes =
      rest.map (mapRefs (dropRef n) Nat.pred) ++ tail := by
  show (b.nodes.drop 1).map _ ++ tail = _
  rw [hb]
  rfl

theorem map_pred_succ (l : List Nat) : (l.map Nat.succ).map Nat.pred = l := by
  induction l with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.map_cons, ih, Nat.pred_succ]

theorem dropFirst_ext (v y : List (Tagged Val)) :
    Ext (dropRef v.length) ((Env.ofArgs v).bind 0 y) (Env.ofArgs (v ++ y)) := by
  intro ref x hx
  cases ref with
  | arg i =>
    have hx' : v[i]? = some x := (Env.ofArgs_arg v i).symm.trans hx
    show Env.ofArgs (v ++ y) (.arg i) = some x
    rw [Env.ofArgs_arg, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx').1]
    exact hx'
  | res j p =>
    cases j with
    | zero =>
      have hx' : y[p]? = some x := (Env.bind_self _ 0 y p).symm.trans hx
      show Env.ofArgs (v ++ y) (.arg (v.length + p)) = some x
      rw [Env.ofArgs_arg, List.getElem?_append_right (Nat.le_add_right ..),
        Nat.add_sub_cancel_left]
      exact hx'
    | succ j => simp [Env.bind, Env.ofArgs] at hx

theorem dropFirst_node {sub : Region S → StepRel Val Part} {b : Region S} {n₀ : Node S}
    {rest : List (Node S)} (hb : b.nodes = n₀ :: rest) (n : Nat) (outTys : List Ty)
    (tail : List (Node S)) (extra : List ValRef) :
    ∀ u ∈ (List.range rest.length).map Nat.succ, ∀ nd, b.nodes[u]? = some nd →
      ∃ nd', (dropFirst n outTys tail extra b).nodes[Nat.pred u]? = some nd' ∧
        NodeSim sem asBool sub sub (dropRef n) nd nd' := by
  intro u hu nd hnd
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
  have hj' : j < rest.length := List.mem_range.mp hj
  have hnd' : rest[j]? = some nd := by
    rw [hb] at hnd
    simpa using hnd
  refine ⟨mapRefs (dropRef n) Nat.pred nd, ?_, NodeSim.rename sub _ _ nd⟩
  rw [dropFirst_nodes hb, Nat.pred_succ,
    List.getElem?_append_left (by rw [List.length_map]; exact hj'), List.getElem?_map, hnd']
  rfl

theorem dropFirst_bind (n m : Nat) :
    ∀ u ∈ (List.range m).map Nat.succ, ∀ (e e' : Env Val) (outs outs' : List (Tagged Val)),
      Ext (dropRef n) e e' → Pre outs outs' →
      Ext (dropRef n) (e.bind u outs) (e'.bind (Nat.pred u) outs') := by
  intro u hu e e' outs outs' h hp
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hu
  refine h.bind hp (fun p => rfl) ?_
  intro ref href q heq
  cases ref with
  | arg i =>
    have heq' : ValRef.arg i = ValRef.res j q := heq
    cases heq'
  | res k p =>
    cases k with
    | zero =>
      have heq' : ValRef.arg (n + p) = ValRef.res j q := heq
      cases heq'
    | succ k =>
      have heq' : ValRef.res k p = ValRef.res j q := heq
      injection heq' with hk hq
      subst hk
      exact href p rfl

theorem dropFirst_rest_ok {sub : Region S → StepRel Val Part} {b : Region S} {n₀ : Node S}
    {rest : List (Node S)} (hb : b.nodes = n₀ :: rest) (outTys : List Ty)
    (tail : List (Node S)) (extra : List ValRef) {v y : List (Tagged Val)} {s : State Part}
    {env₂ : Env Val} {s₂ : State Part}
    (h : NodesRun sem asBool sub b ((List.range rest.length).map Nat.succ)
      ((Env.ofArgs v).bind 0 y) s (.ok (env₂, s₂))) :
    ∃ env₂', NodesRun sem asBool sub (dropFirst v.length outTys tail extra b)
        (List.range rest.length) (Env.ofArgs (v ++ y)) s (.ok (env₂', s₂)) ∧
      Ext (dropRef v.length) env₂ env₂' := by
  have := NodesRun.sim_ok (σ := Nat.pred) (dropFirst_node hb v.length outTys tail extra)
    (dropFirst_bind v.length rest.length) (dropFirst_ext v y) h
  rwa [map_pred_succ] at this

theorem dropFirst_rest_stop {sub : Region S → StepRel Val Part} {b : Region S} {n₀ : Node S}
    {rest : List (Node S)} (hb : b.nodes = n₀ :: rest) (outTys : List Ty)
    (tail : List (Node S)) (extra : List ValRef) {v y : List (Tagged Val)} {s : State Part}
    (h : NodesRun sem asBool sub b ((List.range rest.length).map Nat.succ)
      ((Env.ofArgs v).bind 0 y) s .stop) :
    NodesRun sem asBool sub (dropFirst v.length outTys tail extra b)
      (List.range rest.length) (Env.ofArgs (v ++ y)) s .stop := by
  have := NodesRun.sim_stop (σ := Nat.pred) (dropFirst_node hb v.length outTys tail extra)
    (dropFirst_bind v.length rest.length) (dropFirst_ext v y) h
  rwa [map_pred_succ] at this

/-- The run of a region without its first node and with no node after its nodes, on the
arguments of the region and the outputs `y` of the node. -/
theorem dropFirst_run {sub : Region S → StepRel Val Part} {b : Region S} {o : S.Op}
    {as : List ValRef} {es : List (Eff × EffRef Eff)} {rest : List (Node S)}
    (hb : b.nodes = .op o as es :: rest) (outTys : List Ty) (extra : List ValRef)
    {v y av ey : List (Tagged Val)} (hav : as.mapM (Env.ofArgs v) = some av)
    (hy : ∀ s, sem.stepGlobal o av s = some (y, s))
    (hextra : ∀ env : Env Val, (∀ i, env (.arg i) = (v ++ y)[i]?) → extra.mapM env = some ey)
    {s : State Part} {out : Outcome (List (Tagged Val) × State Part)}
    (h : RegionRun sem asBool sub tableOrder b v s out) :
    RegionRun sem asBool sub tableOrder (dropFirst v.length outTys [] extra b) (v ++ y) s
      (out.map fun r => (r.1 ++ ey, r.2)) := by
  have htable : tableOrder (dropFirst v.length outTys [] extra b) = List.range rest.length := by
    unfold tableOrder
    rw [dropFirst_nodes hb, List.append_nil, List.length_map]
  cases out with
  | ok res =>
    obtain ⟨outs, s'⟩ := res
    obtain ⟨env, hrun, hout⟩ := h
    rcases NodesRun.first_op hb hrun with ⟨av', y', s₁, ha, hs, hrest⟩ | ⟨_, _, _, hne⟩
    · rw [hav] at ha
      injection ha with ha
      subst ha
      have hys := (hy s).symm.trans hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hys
      obtain ⟨rfl, rfl⟩ := hys
      obtain ⟨env₂', hrun', hext⟩ := dropFirst_rest_ok hb outTys [] extra hrest
      refine ⟨env₂', by rw [htable]; exact hrun', ?_⟩
      show (b.outVals.map (dropRef v.length) ++ extra).mapM env₂' = some (outs ++ ey)
      refine mapM_append_some.mpr ⟨outs, ey, mapM_ext hext hout, hextra env₂' ?_, rfl⟩
      intro i
      exact (NodesRun.env_eq hrun' (.arg i) (fun w q hw => by cases hw)).trans
        (Env.ofArgs_arg _ _)
    · cases hne
  | stop =>
    rcases NodesRun.first_op hb h with ⟨av', y', s₁, ha, hs, hrest⟩ | ⟨av', ha, hstop, _⟩
    · rw [hav] at ha
      injection ha with ha
      subst ha
      have hys := (hy s).symm.trans hs
      simp only [Option.some.injEq, Prod.mk.injEq] at hys
      obtain ⟨rfl, rfl⟩ := hys
      show NodesRun sem asBool sub _ (tableOrder (dropFirst v.length outTys [] extra b)) _ s .stop
      rw [htable]
      exact dropFirst_rest_stop hb outTys [] extra hrest
    · rw [hav] at ha
      injection ha with ha
      subst ha
      exact (stepGlobal_not_stop (hy s) hstop).elim
  | fault => exact h

theorem argIdxs_spec {n : Nat} :
    ∀ {as : List ValRef} {is : List Nat}, argIdxs n as = some is →
      as = is.map ValRef.arg ∧ ∀ i ∈ is, i < n := by
  intro as
  induction as with
  | nil =>
    intro is h
    simp only [argIdxs, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hi => by cases hi⟩
  | cons a as ih =>
    intro is h
    cases a with
    | res u p => simp [argIdxs] at h
    | arg i =>
      unfold argIdxs at h
      cases hlt : Nat.blt i n with
      | false => simp [hlt] at h
      | true =>
        cases hrest : argIdxs n as with
        | none => simp [hlt, hrest] at h
        | some is' =>
          simp only [hlt, hrest, Option.some.injEq] at h
          subst h
          obtain ⟨has, hbound⟩ := ih hrest
          refine ⟨by rw [has]; rfl, fun j hj => ?_⟩
          cases List.mem_cons.mp hj with
          | inl heq => rw [heq]; simpa using hlt
          | inr hmem => exact hbound j hmem

omit [DecidableEq Eff] in
theorem firstOp?_spec {n : Nat} {b : Region S} {o : S.Op} {is : List Nat}
    (h : firstOp? n b = some (o, is)) :
    ∃ as es rest, b.nodes = .op o as es :: rest ∧ S.effects o = [] ∧ argIdxs n as = some is := by
  unfold firstOp? at h
  cases hn : b.nodes with
  | nil => simp [hn] at h
  | cons node rest =>
    cases node with
    | select _ _ _ _ => simp [hn, op?] at h
    | gamma _ _ _ _ => simp [hn, op?] at h
    | theta _ _ _ => simp [hn, op?] at h
    | op o' as es =>
      cases he : (S.effects o').isEmpty with
      | false => simp [hn, op?, he] at h
      | true =>
        cases ha : argIdxs n as with
        | none => simp [hn, op?, he, ha] at h
        | some is' =>
          simp only [hn, op?, he, ha, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨as, es, rest, rfl, List.isEmpty_iff.mp he, ha⟩

/-- The values of the references at the places `is` of a list of references. -/
theorem mapM_outer {env : Env Val} {L : List ValRef} {v : List (Tagged Val)}
    (hL : L.mapM env = some v) (d : ValRef) :
    ∀ {is : List Nat}, (∀ i ∈ is, i < L.length) →
      (is.map fun i => nthD L i d).mapM env = (is.map ValRef.arg).mapM (Env.ofArgs v) := by
  intro is
  induction is with
  | nil => intro _; rfl
  | cons i is ih =>
    intro hlt
    have hi : i < L.length := hlt i (List.mem_cons_self ..)
    have hx : L[i]? = some L[i] := List.getElem?_eq_getElem hi
    have hhead : env (nthD L i d) = Env.ofArgs v (.arg i) := by
      have hnth : nthD L i d = L[i] := by simp [nthD, hx]
      rw [hnth, Env.ofArgs_arg]
      exact (mapM_getElem? hL hx).symm
    rw [List.map_cons, List.map_cons, List.mapM_cons, List.mapM_cons, hhead,
      ih fun j hj => hlt j (List.mem_cons_of_mem _ hj)]

/-- The loop does not change the arguments that `invariantArgs` accepts. -/
theorem invariant_args {sub : Region S → StepRel Val Part} {b : Region S} {is : List Nat}
    (hinv : invariantArgs b is = true) {v v' : List (Tagged Val)} {s s' : State Part}
    {c : Tagged Val} (h : RegionRun sem asBool sub tableOrder b v s (.ok (c :: v', s'))) :
    ∀ i ∈ is, v'[i]? = v[i]? := by
  obtain ⟨env, hrun, hout⟩ := h
  intro i hi
  have hi' : nth? b.outVals (i + 1) = some (.arg i) := by
    have := List.all_eq_true.mp hinv i hi
    simpa using this
  rw [nth?_eq_getElem?] at hi'
  have hval := mapM_getElem? hout hi'
  rw [List.getElem?_cons_succ] at hval
  rw [hval]
  exact (NodesRun.env_eq hrun (.arg i) (fun w q hw => by cases hw)).trans (Env.ofArgs_arg _ _)

omit [DecidableEq Eff] in
/-- A loop of a body is a loop of a second body on the values with `y`, when each round of
the second body has the round of the body and the rounds keep the condition of `y`. -/
theorem hoist_loop{R R' : StepRel Val Part} {as : List ValRef} {n : Nat}
    {y av : List (Tagged Val)}
    (hbody : ∀ v s out, as.mapM (Env.ofArgs v) = some av → v.length = n → R v s out →
      R' (v ++ y) s (out.map fun r => (r.1 ++ y, r.2)))
    (hinv : ∀ v s c v' s', v.length = n → R v s (.ok (c :: v', s')) →
      v'.length = n ∧ as.mapM (Env.ofArgs v') = as.mapM (Env.ofArgs v))
    {v : List (Tagged Val)} {s : State Part} {out : Outcome (List (Tagged Val) × State Part)}
    (h : ThetaRun asBool R v s out) (hav : as.mapM (Env.ofArgs v) = some av)
    (hlen : v.length = n) :
    ThetaRun asBool R' (v ++ y) s (out.map fun r => (r.1 ++ y, r.2)) := by
  induction h with
  | done hb hc => exact .done (hbody _ _ _ hav hlen hb) hc
  | again hb hc _ ih =>
    obtain ⟨hlen', hav'⟩ := hinv _ _ _ _ _ hlen hb
    exact .again (hbody _ _ _ hav hlen hb) hc (ih (hav'.trans hav) hlen')
  | stop hb => exact .stop (hbody _ _ _ hav hlen hb)

/-! ### The insertion of a node -/

theorem shiftAt_lt {w j : NodeId} (h : j < w) : shiftAt w j = j := by simp [shiftAt, h]

theorem shiftAt_ge {w j : NodeId} (h : w ≤ j) : shiftAt w j = j + 1 := by
  simp [shiftAt, Nat.not_lt.mpr h]

theorem shiftAt_ne (w j : NodeId) : shiftAt w j ≠ w := by
  cases Nat.lt_or_ge j w with
  | inl h => rw [shiftAt_lt h]; exact Nat.ne_of_lt h
  | inr h => rw [shiftAt_ge h]; exact Nat.ne_of_gt (Nat.lt_succ_of_le h)

theorem shiftAt_inj {w a b : Nat} (h : shiftAt w a = shiftAt w b) : a = b := by
  cases Nat.lt_or_ge a w with
  | inl ha =>
    cases Nat.lt_or_ge b w with
    | inl hb => rwa [shiftAt_lt ha, shiftAt_lt hb] at h
    | inr hb =>
      rw [shiftAt_lt ha, shiftAt_ge hb] at h
      have heq : a = b + 1 := h
      omega
  | inr ha =>
    cases Nat.lt_or_ge b w with
    | inl hb =>
      rw [shiftAt_ge ha, shiftAt_lt hb] at h
      have heq : a + 1 = b := h
      omega
    | inr hb =>
      rw [shiftAt_ge ha, shiftAt_ge hb] at h
      exact Nat.succ.inj h

theorem shiftRef_ne (w : NodeId) (ref : ValRef) (q : Nat) : shiftRef w ref ≠ .res w q := by
  intro heq
  cases ref with
  | arg i =>
    have heq' : ValRef.arg i = ValRef.res w q := heq
    cases heq'
  | res k p =>
    have heq' : ValRef.res (shiftAt w k) p = ValRef.res w q := heq
    injection heq' with hk _
    exact shiftAt_ne w k hk

theorem shiftRef_bind (w u : NodeId) (e e' : Env Val) (outs outs' : List (Tagged Val))
    (h : Ext (shiftRef w) e e') (hp : Pre outs outs') :
    Ext (shiftRef w) (e.bind u outs) (e'.bind (shiftAt w u) outs') := by
  refine h.bind hp (fun p => rfl) ?_
  intro ref href q heq
  cases ref with
  | arg i =>
    have heq' : ValRef.arg i = ValRef.res (shiftAt w u) q := heq
    cases heq'
  | res k p =>
    have heq' : ValRef.res (shiftAt w k) p = ValRef.res (shiftAt w u) q := heq
    injection heq' with hk _
    exact href p (by rw [shiftAt_inj hk])

theorem shiftRef_ofArgs (w : NodeId) (args : List (Tagged Val)) :
    Ext (shiftRef w) (Env.ofArgs args) (Env.ofArgs args) := by
  intro ref x hx
  cases ref with
  | arg i => exact hx
  | res k p =>
    have hx' : (none : Option (Tagged Val)) = some x := hx
    cases hx'

theorem map_shiftAt_range (w : NodeId) : (List.range w).map (shiftAt w) = List.range w := by
  have h : ∀ j ∈ List.range w, shiftAt w j = id j := fun j hj =>
    shiftAt_lt (List.mem_range.mp hj)
  rw [List.map_congr_left h, List.map_id]

theorem map_shiftAt_seg {w a b : Nat} (h : w ≤ a) (hb : b = a + 1) (k : Nat) :
    ((List.range k).map (a + ·)).map (shiftAt w) = (List.range k).map (b + ·) := by
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  have hle : w ≤ a + i := Nat.le_trans h (Nat.le_add_right a i)
  show shiftAt w (a + i) = b + i
  rw [shiftAt_ge hle, hb, Nat.add_right_comm]

theorem range_three (w m q : Nat) :
    List.range (w + m + 1 + q) =
      List.range w ++ ((List.range m).map (w + ·) ++
        (w + m) :: (List.range q).map (w + m + 1 + ·)) := by
  rw [List.range_add, List.range_succ, List.range_add]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

section Parts

variable {α : Type} (A B C : List α) (x y : α)

theorem split_get_pre {j : Nat} (h : j < A.length) : (A ++ B ++ x :: C)[j]? = A[j]? := by
  rw [List.append_assoc, List.getElem?_append_left h]

theorem split_get_mid {i : Nat} (h : i < B.length) :
    (A ++ B ++ x :: C)[A.length + i]? = B[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, List.getElem?_append_left h]

theorem split_get_at : (A ++ B ++ x :: C)[A.length + B.length]? = some x := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem split_get_post (i : Nat) :
    (A ++ B ++ x :: C)[A.length + B.length + 1 + i]? = C[i]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by omega)]
  have h : A.length + B.length + 1 + i - A.length - B.length = i + 1 := by omega
  rw [h, List.getElem?_cons_succ]

theorem ins_get_pre {j : Nat} (h : j < A.length) : (A ++ y :: (B ++ x :: C))[j]? = A[j]? :=
  List.getElem?_append_left h

theorem ins_get_new : (A ++ y :: (B ++ x :: C))[A.length]? = some y := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem ins_get_mid {i : Nat} (h : i < B.length) :
    (A ++ y :: (B ++ x :: C))[A.length + 1 + i]? = B[i]? := by
  rw [List.getElem?_append_right (by omega)]
  have h' : A.length + 1 + i - A.length = i + 1 := by omega
  rw [h', List.getElem?_cons_succ, List.getElem?_append_left h]

theorem ins_get_upd : (A ++ y :: (B ++ x :: C))[A.length + 1 + B.length]? = some x := by
  rw [List.getElem?_append_right (by omega)]
  have h' : A.length + 1 + B.length - A.length = B.length + 1 := by omega
  rw [h', List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

theorem ins_get_post (i : Nat) :
    (A ++ y :: (B ++ x :: C))[A.length + 1 + B.length + 1 + i]? = C[i]? := by
  rw [List.getElem?_append_right (by omega)]
  have h' : A.length + 1 + B.length + 1 + i - A.length = B.length + 1 + i + 1 := by omega
  rw [h', List.getElem?_cons_succ, List.getElem?_append_right (by omega)]
  have h'' : B.length + 1 + i - B.length = i + 1 := by omega
  rw [h'', List.getElem?_cons_succ]

end Parts

omit [DecidableEq Eff] in
theorem insertAt_nodes {r : Region S} {pre mid post : List (Node S)} {n : Node S}
    (hr : r.nodes = pre ++ mid ++ n :: post) (new n' : Node S) :
    (insertAt pre.length (pre.length + mid.length) new n' r).nodes =
      pre.map (shiftNode pre.length) ++ new ::
        (mid.map (shiftNode pre.length) ++ n' :: post.map (shiftNode pre.length)) := by
  show (r.nodes.take pre.length).map _ ++ new ::
    (((r.nodes.drop pre.length).take (pre.length + mid.length - pre.length)).map _ ++ n' ::
      (r.nodes.drop (pre.length + mid.length + 1)).map _) = _
  have h₁ : r.nodes.take pre.length = pre := by
    rw [hr, List.append_assoc, List.take_left']
    rfl
  have h₂ : (r.nodes.drop pre.length).take (pre.length + mid.length - pre.length) = mid := by
    rw [hr, List.append_assoc, List.drop_left', Nat.add_sub_cancel_left, List.take_left']
    · rfl
    · rfl
  have h₃ : r.nodes.drop (pre.length + mid.length + 1) = post := by
    have hsplit : pre ++ mid ++ n :: post = (pre ++ mid ++ [n]) ++ post := by simp
    rw [hr, hsplit, List.drop_left']
    rw [List.length_append, List.length_append]
    rfl
  rw [h₁, h₂, h₃]

/-- The run of the node `n'` for a run of the node in whose place it is. -/
def Upd (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (sub : Region S → StepRel Val Part) (env' : Env Val) (n' : Node S) (s : State Part) :
    Outcome (List (Tagged Val) × State Part) → Prop
  | .ok (outs, s₁) => ∃ outs', NodeRun sem asBool sub env' n' s (.ok (outs', s₁)) ∧ Pre outs outs'
  | .stop => NodeRun sem asBool sub env' n' s .stop
  | .fault => True

/-- The run of a region with the node `new` at the place `pre.length` and the node `n'` in the
place of its node `n`. After the nodes before the place, the node `new` has a result `y`, and
the node `n'` then has the runs of `n` in each environment with `y` at the outputs of `new`;
or the node `new` stops and the other nodes of the region stop. -/
theorem insertAt_run {sub : Region S → StepRel Val Part} {r : Region S}
    {pre mid post : List (Node S)} {n new n' : Node S} (hr : r.nodes = pre ++ mid ++ n :: post)
    {args : List (Tagged Val)} {s₀ : State Part}
    (hnew : ∀ (envA envA' : Env Val) (sA : State Part) (out' : Outcome (Env Val × State Part)),
      NodesRun sem asBool sub r (List.range pre.length) (Env.ofArgs args) s₀ (.ok (envA, sA)) →
      Ext (shiftRef pre.length) envA envA' →
      NodesRun sem asBool sub r ((List.range mid.length).map (pre.length + ·) ++
        (pre.length + mid.length) ::
          (List.range post.length).map (pre.length + mid.length + 1 + ·)) envA sA out' →
      (∃ y, NodeRun sem asBool sub envA' new sA (.ok (y, sA)) ∧
        ∀ (envB envB' : Env Val) (sB : State Part)
          (out : Outcome (List (Tagged Val) × State Part)),
          NodesRun sem asBool sub r ((List.range mid.length).map (pre.length + ·)) envA sA
            (.ok (envB, sB)) →
          Ext (shiftRef pre.length) envB envB' → (∀ p, envB' (.res pre.length p) = y[p]?) →
          NodeRun sem asBool sub envB n sB out → Upd sem asBool sub envB' n' sB out) ∨
      (NodeRun sem asBool sub envA' new sA .stop ∧ out' = .stop))
    {out : Outcome (List (Tagged Val) × State Part)}
    (h : RegionRun sem asBool sub tableOrder r args s₀ out) :
    RegionRun sem asBool sub tableOrder
      (insertAt pre.length (pre.length + mid.length) new n' r) args s₀ out := by
  have hnodes := insertAt_nodes hr new n'
  have houtV : (insertAt pre.length (pre.length + mid.length) new n' r).outVals =
      r.outVals.map (shiftRef pre.length) := rfl
  generalize insertAt pre.length (pre.length + mid.length) new n' r = r' at hnodes houtV ⊢
  have hlen : (pre.map (shiftNode pre.length)).length = pre.length := List.length_map ..
  have hlenM : (mid.map (shiftNode pre.length)).length = mid.length := List.length_map ..
  have htab : tableOrder r = List.range pre.length ++
      ((List.range mid.length).map (pre.length + ·) ++ (pre.length + mid.length) ::
        (List.range post.length).map (pre.length + mid.length + 1 + ·)) := by
    have hl : r.nodes.length = pre.length + mid.length + 1 + post.length := by
      rw [hr]
      simp only [List.length_append, List.length_cons]
      omega
    unfold tableOrder
    rw [hl, range_three]
  have htab' : tableOrder r' = List.range pre.length ++ pre.length ::
      ((List.range mid.length).map (pre.length + 1 + ·) ++ (pre.length + 1 + mid.length) ::
        (List.range post.length).map (pre.length + 1 + mid.length + 1 + ·)) := by
    have hl : r'.nodes.length = pre.length + 1 + mid.length + 1 + post.length := by
      rw [hnodes]
      simp only [List.length_append, List.length_cons, List.length_map]
      omega
    unfold tableOrder
    rw [hl, range_three (pre.length + 1) mid.length post.length, List.range_succ,
      List.append_assoc]
    rfl
  have hU : r.nodes[pre.length + mid.length]? = some n := by
    rw [hr]
    exact split_get_at _ _ _ _
  have hN' : r'.nodes[pre.length]? = some new := by
    have := ins_get_new (pre.map (shiftNode pre.length)) (mid.map (shiftNode pre.length))
      (post.map (shiftNode pre.length)) n' new
    rw [hnodes]
    rwa [hlen] at this
  have hU' : r'.nodes[pre.length + 1 + mid.length]? = some n' := by
    have := ins_get_upd (pre.map (shiftNode pre.length)) (mid.map (shiftNode pre.length))
      (post.map (shiftNode pre.length)) n' new
    rw [hnodes]
    rwa [hlen, hlenM] at this
  have nodeA : ∀ u ∈ List.range pre.length, ∀ nd, r.nodes[u]? = some nd →
      ∃ nd', r'.nodes[shiftAt pre.length u]? = some nd' ∧
        NodeSim sem asBool sub sub (shiftRef pre.length) nd nd' := by
    intro u hu nd hnd
    have hj : u < pre.length := List.mem_range.mp hu
    rw [hr, split_get_pre _ _ _ _ hj] at hnd
    refine ⟨shiftNode pre.length nd, ?_, NodeSim.rename sub _ _ nd⟩
    rw [shiftAt_lt hj, hnodes, ins_get_pre _ _ _ _ _ (by rw [hlen]; exact hj),
      List.getElem?_map, hnd]
    rfl
  have nodeM : ∀ u ∈ (List.range mid.length).map (pre.length + ·), ∀ nd,
      r.nodes[u]? = some nd → ∃ nd', r'.nodes[shiftAt pre.length u]? = some nd' ∧
        NodeSim sem asBool sub sub (shiftRef pre.length) nd nd' := by
    intro u hu nd hnd
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    have hi' : i < mid.length := List.mem_range.mp hi
    rw [hr, split_get_mid _ _ _ _ hi'] at hnd
    refine ⟨shiftNode pre.length nd, ?_, NodeSim.rename sub _ _ nd⟩
    have hs : shiftAt pre.length (pre.length + i) =
        (pre.map (shiftNode pre.length)).length + 1 + i := by
      rw [shiftAt_ge (Nat.le_add_right ..), hlen, Nat.add_right_comm]
    rw [hs, hnodes, ins_get_mid _ _ _ _ _ (by rw [hlenM]; exact hi'), List.getElem?_map, hnd]
    rfl
  have nodeP : ∀ u ∈ (List.range post.length).map (pre.length + mid.length + 1 + ·), ∀ nd,
      r.nodes[u]? = some nd → ∃ nd', r'.nodes[shiftAt pre.length u]? = some nd' ∧
        NodeSim sem asBool sub sub (shiftRef pre.length) nd nd' := by
    intro u hu nd hnd
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    rw [hr, split_get_post] at hnd
    refine ⟨shiftNode pre.length nd, ?_, NodeSim.rename sub _ _ nd⟩
    have hs : shiftAt pre.length (pre.length + mid.length + 1 + i) =
        (pre.map (shiftNode pre.length)).length + 1 +
          (mid.map (shiftNode pre.length)).length + 1 + i := by
      rw [shiftAt_ge (Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans (Nat.le_add_right ..)
        (Nat.le_add_right ..))), hlen, hlenM, Nat.add_right_comm _ i 1,
        Nat.add_right_comm _ mid.length 1]
    rw [hs, hnodes, ins_get_post, List.getElem?_map, hnd]
    rfl
  have bindAll : ∀ (us : List NodeId), ∀ u ∈ us, ∀ (e e' : Env Val)
      (outs outs' : List (Tagged Val)), Ext (shiftRef pre.length) e e' → Pre outs outs' →
      Ext (shiftRef pre.length) (e.bind u outs) (e'.bind (shiftAt pre.length u) outs') :=
    fun _ u _ e e' outs outs' => shiftRef_bind pre.length u e e' outs outs'
  have mapM' : ((List.range mid.length).map (pre.length + ·)).map (shiftAt pre.length) =
      (List.range mid.length).map (pre.length + 1 + ·) :=
    map_shiftAt_seg (Nat.le_refl _) rfl mid.length
  have mapP' : ((List.range post.length).map (pre.length + mid.length + 1 + ·)).map
      (shiftAt pre.length) = (List.range post.length).map (pre.length + 1 + mid.length + 1 + ·) :=
    map_shiftAt_seg (by omega) (by omega) post.length
  have hshiftU : shiftAt pre.length (pre.length + mid.length) = pre.length + 1 + mid.length := by
    rw [shiftAt_ge (Nat.le_add_right ..), Nat.add_right_comm]
  have hext0 := shiftRef_ofArgs pre.length args
  have hresOf : ∀ (envA' envB' : Env Val) (y : List (Tagged Val)) (sA sB : State Part),
      NodesRun sem asBool sub r' ((List.range mid.length).map (pre.length + 1 + ·))
        (envA'.bind pre.length y) sA (.ok (envB', sB)) →
      ∀ p, envB' (.res pre.length p) = y[p]? := by
    intro envA' envB' y sA sB hmid' p
    rw [NodesRun.env_eq hmid' (.res pre.length p) ?_]
    · simp [Env.bind]
    · intro w q hw hmem
      injection hw with hw _
      subst hw
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hmem
      have hne : pre.length + 1 + i ≠ pre.length := Nat.ne_of_gt (by omega)
      exact hne hi
  have cont_ok : ∀ (envA : Env Val) (sA : State Part) (envC : Env Val) (sC : State Part),
      NodesRun sem asBool sub r (List.range pre.length) (Env.ofArgs args) s₀ (.ok (envA, sA)) →
      NodesRun sem asBool sub r ((List.range mid.length).map (pre.length + ·) ++
        (pre.length + mid.length) ::
          (List.range post.length).map (pre.length + mid.length + 1 + ·)) envA sA
        (.ok (envC, sC)) →
      ∃ envC', NodesRun sem asBool sub r' (List.range pre.length ++ pre.length ::
          ((List.range mid.length).map (pre.length + 1 + ·) ++ (pre.length + 1 + mid.length) ::
            (List.range post.length).map (pre.length + 1 + mid.length + 1 + ·)))
          (Env.ofArgs args) s₀ (.ok (envC', sC)) ∧ Ext (shiftRef pre.length) envC envC' := by
    intro envA sA envC sC hpre hcont
    obtain ⟨envA', hpre', hextA⟩ := NodesRun.sim_ok nodeA (bindAll _) hext0 hpre
    rw [map_shiftAt_range] at hpre'
    rcases hnew envA envA' sA _ hpre hextA hcont with ⟨y, hnewrun, hupd⟩ | ⟨_, habs⟩
    · rcases NodesRun.of_append hcont with ⟨envB, sB, hmid, hrest⟩ | ⟨habs, _⟩
      · obtain ⟨envB', hmid', hextB⟩ := NodesRun.sim_ok nodeM (bindAll _)
          (hextA.bind_fresh y (shiftRef_ne pre.length)) hmid
        rw [mapM'] at hmid'
        have hres := hresOf envA' envB' y sA sB hmid'
        cases hrest with
        | cons hn hrunn hpost =>
          rw [hU] at hn
          injection hn with hn
          subst hn
          obtain ⟨outs', hrunn', hpre_outs⟩ := hupd envB envB' sB _ hmid hextB hres hrunn
          have hextU := shiftRef_bind pre.length (pre.length + mid.length) _ _ _ _ hextB
            hpre_outs
          rw [hshiftU] at hextU
          obtain ⟨envC', hpost', hextC⟩ := NodesRun.sim_ok nodeP (bindAll _) hextU hpost
          rw [mapP'] at hpost'
          exact ⟨envC', hpre'.append (.cons hN' hnewrun (hmid'.append
            (.cons hU' hrunn' hpost'))), hextC⟩
      · cases habs
    · cases habs
  have cont_stop : ∀ (envA : Env Val) (sA : State Part),
      NodesRun sem asBool sub r (List.range pre.length) (Env.ofArgs args) s₀ (.ok (envA, sA)) →
      NodesRun sem asBool sub r ((List.range mid.length).map (pre.length + ·) ++
        (pre.length + mid.length) ::
          (List.range post.length).map (pre.length + mid.length + 1 + ·)) envA sA .stop →
      NodesRun sem asBool sub r' (List.range pre.length ++ pre.length ::
          ((List.range mid.length).map (pre.length + 1 + ·) ++ (pre.length + 1 + mid.length) ::
            (List.range post.length).map (pre.length + 1 + mid.length + 1 + ·)))
          (Env.ofArgs args) s₀ .stop := by
    intro envA sA hpre hcont
    obtain ⟨envA', hpre', hextA⟩ := NodesRun.sim_ok nodeA (bindAll _) hext0 hpre
    rw [map_shiftAt_range] at hpre'
    rcases hnew envA envA' sA _ hpre hextA hcont with ⟨y, hnewrun, hupd⟩ | ⟨hnewstop, _⟩
    · have hextA' := hextA.bind_fresh y (shiftRef_ne pre.length)
      rcases NodesRun.of_append hcont with ⟨envB, sB, hmid, hrest⟩ | ⟨_, hmidstop⟩
      · obtain ⟨envB', hmid', hextB⟩ := NodesRun.sim_ok nodeM (bindAll _) hextA' hmid
        rw [mapM'] at hmid'
        have hres := hresOf envA' envB' y sA sB hmid'
        cases hrest with
        | cons hn hrunn hpost =>
          rw [hU] at hn
          injection hn with hn
          subst hn
          obtain ⟨outs', hrunn', hpre_outs⟩ := hupd envB envB' sB _ hmid hextB hres hrunn
          have hextU := shiftRef_bind pre.length (pre.length + mid.length) _ _ _ _ hextB
            hpre_outs
          rw [hshiftU] at hextU
          have hpost' := NodesRun.sim_stop nodeP (bindAll _) hextU hpost
          rw [mapP'] at hpost'
          exact hpre'.append (.cons hN' hnewrun (hmid'.append (.cons hU' hrunn' hpost')))
        | stop hn hrunn =>
          rw [hU] at hn
          injection hn with hn
          subst hn
          exact hpre'.append (.cons hN' hnewrun (hmid'.append
            (.stop hU' (hupd envB envB' sB _ hmid hextB hres hrunn))))
      · have hmid' := NodesRun.sim_stop nodeM (bindAll _) hextA' hmidstop
        rw [mapM'] at hmid'
        exact hpre'.append (.cons hN' hnewrun (hmid'.stop_append _))
    · exact hpre'.append (.stop hN' hnewstop)
  cases out with
  | ok res =>
    obtain ⟨outs, s'⟩ := res
    obtain ⟨envC, hrun, hout⟩ := h
    rw [htab] at hrun
    rcases NodesRun.of_append hrun with ⟨envA, sA, hpre, hcont⟩ | ⟨habs, _⟩
    · obtain ⟨envC', hrun', hextC⟩ := cont_ok envA sA envC s' hpre hcont
      refine ⟨envC', by rw [htab']; exact hrun', ?_⟩
      rw [houtV]
      exact mapM_ext hextC hout
    · cases habs
  | stop =>
    have h' : NodesRun sem asBool sub r (tableOrder r) (Env.ofArgs args) s₀ .stop := h
    rw [htab] at h'
    show NodesRun sem asBool sub r' (tableOrder r') (Env.ofArgs args) s₀ .stop
    rw [htab']
    rcases NodesRun.of_append h' with ⟨envA, sA, hpre, hcont⟩ | ⟨_, hprestop⟩
    · exact cont_stop envA sA hpre hcont
    · have hpre' := NodesRun.sim_stop nodeA (bindAll _) hext0 hprestop
      rw [map_shiftAt_range] at hpre'
      exact hpre'.stop_append _
  | fault => exact h

/-! ### The first operation of a sub-region -/

theorem nodes_split {α : Type} {l : List α} {u : Nat} {x : α} (h : l[u]? = some x) :
    ∃ pre post, l = pre ++ x :: post ∧ pre.length = u := by
  obtain ⟨hu, hx⟩ := List.getElem?_eq_some_iff.mp h
  refine ⟨l.take u, l.drop (u + 1), ?_, List.length_take_of_le (Nat.le_of_lt hu)⟩
  rw [← hx, ← List.drop_eq_getElem_cons hu, List.take_append_drop]

theorem mem_argsFrom_refs :
    ∀ {tys : List Ty} {k : Nat} {ref : ValRef}, ref ∈ (Ctx.argsFrom k tys).refs →
      ∃ i, ref = .arg i := by
  intro tys
  induction tys with
  | nil =>
    intro k ref h
    have h' : ref ∈ ([] : List ValRef) := h
    cases h'
  | cons ty tys ih =>
    intro k ref h
    have h' : ref ∈ ValRef.arg k :: (Ctx.argsFrom (k + 1) tys).refs := h
    cases List.mem_cons.mp h' with
    | inl heq => exact ⟨k, heq⟩
    | inr hmem => exact ih hmem

theorem mem_resFrom_refs {u : NodeId} :
    ∀ {tys : List Ty} {p : Nat} {ref : ValRef}, ref ∈ (Ctx.resFrom u p tys).refs →
      ∃ q, ref = .res u q := by
  intro tys
  induction tys with
  | nil =>
    intro p ref h
    have h' : ref ∈ ([] : List ValRef) := h
    cases h'
  | cons ty tys ih =>
    intro p ref h
    have h' : ref ∈ ValRef.res u p :: (Ctx.resFrom u (p + 1) tys).refs := h
    cases List.mem_cons.mp h' with
    | inl heq => exact ⟨p, heq⟩
    | inr hmem => exact ih hmem

/-- The new arguments of a region without its first node have the values `y`. -/
theorem mapM_argsFrom_of {v y : List (Tagged Val)} {tys : List Ty} (hlen : y.length = tys.length)
    {env : Env Val} (henv : ∀ i, env (.arg i) = (v ++ y)[i]?) :
    (Ctx.argsFrom v.length tys).refs.mapM env = some y := by
  rw [← mapM_argsFrom (pre := v) hlen]
  refine mapM_congr fun ref href => ?_
  obtain ⟨i, rfl⟩ := mem_argsFrom_refs href
  rw [Env.ofArgs_arg]
  exact henv i

/-- The outputs of node `w` have the values `y` in an environment with `y` at the node. -/
theorem mapM_ofOuts_of {w : NodeId} {y : List (Tagged Val)} {tys : List Ty}
    (hlen : y.length = tys.length) {env : Env Val} (hres : ∀ p, env (.res w p) = y[p]?) :
    (Ctx.ofOuts w tys).refs.mapM env = some y := by
  rw [← mapM_ofOuts env w hlen]
  refine mapM_congr fun ref href => ?_
  obtain ⟨q, rfl⟩ := mem_resFrom_refs href
  rw [hres]
  simp [Env.bind]

theorem nthD_map {α β : Type} (f : α → β) (L : List α) (i : Nat) (d : α) :
    nthD (L.map f) i (f d) = f (nthD L i d) := by
  simp only [nthD, nth?_eq_getElem?, List.getElem?_map]
  cases L[i]? <;> rfl

omit [DecidableEq Eff] in
/-- The first round of a loop: a stop of the round is a stop of the loop. -/
theorem _root_.Sonatina.ThetaRun.first {R : StepRel Val Part} {v : List (Tagged Val)}
    {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} (h : ThetaRun asBool R v s out) :
    ∃ o₁, R v s o₁ ∧ (o₁ = .stop → out = .stop) := by
  cases h with
  | done hb hc => exact ⟨_, hb, fun h => by cases h⟩
  | again hb hc _ => exact ⟨_, hb, fun h => by cases h⟩
  | stop hb => exact ⟨_, hb, fun _ => rfl⟩

/-- The first node of a region in a run in table order, when it is an operation. -/
theorem RegionRun.first_op {sub : Region S → StepRel Val Part} {b : Region S} {o : S.Op}
    {as : List ValRef} {es : List (Eff × EffRef Eff)} {rest : List (Node S)}
    (hb : b.nodes = .op o as es :: rest) {v : List (Tagged Val)} {s : State Part}
    {o₁ : Outcome (List (Tagged Val) × State Part)}
    (h : RegionRun sem asBool sub tableOrder b v s o₁) :
    (∃ av y s₁, as.mapM (Env.ofArgs v) = some av ∧ sem.stepGlobal o av s = some (y, s₁)) ∨
      (∃ av, as.mapM (Env.ofArgs v) = some av ∧ sem.stepOutcome o av s = .stop ∧
        o₁ = .stop) := by
  cases o₁ with
  | ok res =>
    obtain ⟨outs, s'⟩ := res
    obtain ⟨env, hrun, _⟩ := h
    rcases NodesRun.first_op hb hrun with ⟨av, y, s₁, ha, hs, _⟩ | ⟨_, _, _, habs⟩
    · exact .inl ⟨av, y, s₁, ha, hs⟩
    · cases habs
  | stop =>
    rcases NodesRun.first_op hb h with ⟨av, y, s₁, ha, hs, _⟩ | ⟨av, ha, hs, _⟩
    · exact .inl ⟨av, y, s₁, ha, hs⟩
    · exact .inr ⟨av, ha, hs, rfl⟩
  | fault => exact h.elim

/-- The first operation of the body of a `theta`, in a run of a list of nodes from the
`theta`. -/
theorem theta_first_op {d : Nat} {r : Region S} {u : NodeId} {us : List NodeId}
    {vs : List ValRef} {es : List (Eff × EffRef Eff)} {b : Region S} {o : S.Op}
    {as : List ValRef} {es₀ : List (Eff × EffRef Eff)} {rest : List (Node S)}
    (hat : r.nodes[u]? = some (.theta vs es b)) (hb : b.nodes = .op o as es₀ :: rest)
    {env : Env Val} {s : State Part} {out' : Outcome (Env Val × State Part)}
    (h : NodesRun sem asBool (RunSeqAt sem asBool tableOrder d) r (u :: us) env s out') :
    ∃ v, vs.mapM env = some v ∧
      ((∃ av y s₁, as.mapM (Env.ofArgs v) = some av ∧ sem.stepGlobal o av s = some (y, s₁)) ∨
        (∃ av, as.mapM (Env.ofArgs v) = some av ∧ sem.stepOutcome o av s = .stop ∧
          out' = .stop)) := by
  have key : ∀ {v : List (Tagged Val)} {out : Outcome (List (Tagged Val) × State Part)},
      ThetaRun asBool (RunSeqAt sem asBool tableOrder d b) v s out →
      (∃ av y s₁, as.mapM (Env.ofArgs v) = some av ∧ sem.stepGlobal o av s = some (y, s₁)) ∨
        (∃ av, as.mapM (Env.ofArgs v) = some av ∧ sem.stepOutcome o av s = .stop ∧
          out = .stop) := by
    intro v out hloop
    obtain ⟨o₁, hR, himp⟩ := ThetaRun.first hloop
    cases d with
    | zero => exact hR.elim
    | succ d =>
      rcases RegionRun.first_op hb hR with hok | ⟨av, ha, hs, ho₁⟩
      · exact .inl hok
      · exact .inr ⟨av, ha, hs, himp ho₁⟩
  cases h with
  | cons hn hrunn _ =>
    rw [hat] at hn
    injection hn with hn
    subst hn
    cases hrunn with
    | theta ha hloop =>
      refine ⟨_, ha, ?_⟩
      rcases key hloop with hok | ⟨_, _, _, habs⟩
      · exact .inl hok
      · cases habs
  | stop hn hrunn =>
    rw [hat] at hn
    injection hn with hn
    subst hn
    cases hrunn with
    | theta ha hloop =>
      refine ⟨_, ha, ?_⟩
      rcases key hloop with hok | ⟨av, hav, hs, _⟩
      · exact .inl hok
      · exact .inr ⟨av, hav, hs, rfl⟩

/-- The arguments of the operation before a sub-region have the values of the arguments of the
operation in the sub-region. -/
theorem outerOp_args {env env' : Env Val} {w : NodeId} {vs : List ValRef}
    {v : List (Tagged Val)} (hext : Ext (shiftRef w) env env') (hvs : vs.mapM env = some v)
    {is : List Nat} (his : ∀ i ∈ is, i < vs.length) :
    (is.map fun i => nthD (vs.map (shiftRef w)) i (.arg 0)).mapM env' =
      (is.map ValRef.arg).mapM (Env.ofArgs v) :=
  mapM_outer (mapM_ext hext hvs) (.arg 0) fun i hi => by
    rw [List.length_map]
    exact his i hi

/-! ### The motion out of a `theta` of an operation with arguments that the loop keeps -/

omit [DecidableEq Eff] in
theorem hoistTheta_spec (u : NodeId) (r : Region S) :
    hoistTheta u r = r ∨ ∃ vs es b o is, r.nodes[u]? = some (.theta vs es b) ∧
      firstOp? vs.length b = some (o, is) ∧ b.outVals.length = vs.length + 1 ∧
      invariantArgs b is = true ∧
      hoistTheta u r = insertAt u u (outerOp o (vs.map (shiftRef u)) is)
        (.theta (vs.map (shiftRef u) ++ (Ctx.ofOuts u (S.outVals o)).refs)
          (es.map fun p => (p.1, p.2.mapNode (shiftAt u)))
          (dropFirst vs.length (S.outVals o) []
            (Ctx.argsFrom vs.length (S.outVals o)).refs b)) r := by
  cases hn : nth? r.nodes u with
  | none => exact .inl (by simp only [hoistTheta, hn])
  | some node =>
    cases ht : theta? node with
    | none => exact .inl (by simp only [hoistTheta, hn, ht])
    | some t =>
      obtain ⟨vs, es, b⟩ := t
      have hnode : node = .theta vs es b := by
        cases node with
        | theta vs' es' b' =>
          simp only [theta?, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl⟩ := ht
          rfl
        | op _ _ _ => simp [theta?] at ht
        | select _ _ _ _ => simp [theta?] at ht
        | gamma _ _ _ _ => simp [theta?] at ht
      cases hf : firstOp? vs.length b with
      | none => exact .inl (by simp only [hoistTheta, hn, ht, hf])
      | some f =>
        obtain ⟨o, is⟩ := f
        cases hc : (decide (b.outVals.length = vs.length + 1) && invariantArgs b is) with
        | false => exact .inl (by simp only [hoistTheta, hn, ht, hf, hc])
        | true =>
          have hc' := hc
          rw [Bool.and_eq_true, decide_eq_true_eq] at hc'
          refine .inr ⟨vs, es, b, o, is, by rw [← nth?_eq_getElem?, hn, hnode], hf, hc'.1,
            hc'.2, ?_⟩
          simp only [hoistTheta, hn, ht, hf, hc]

/-- The `theta` with the outputs of its first operation as new loop values has the runs of the
`theta`, in an environment with the outputs `y` of the operation at node `w`. -/
theorem hoistTheta_upd (harity : sem.OutArity) {d : Nat} {vs : List ValRef}
    {es es' : List (Eff × EffRef Eff)} {b : Region S} {o : S.Op} {as : List ValRef}
    {es₀ : List (Eff × EffRef Eff)} {rest : List (Node S)} {is : List Nat}
    (hb : b.nodes = .op o as es₀ :: rest) (has : as = is.map ValRef.arg)
    (hlenOut : b.outVals.length = vs.length + 1) (hinv : invariantArgs b is = true)
    {w : NodeId} {env env' : Env Val} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} {y av v : List (Tagged Val)}
    (hext : Ext (shiftRef w) env env') (hres : ∀ p, env' (.res w p) = y[p]?)
    (hvs : vs.mapM env = some v) (hav : as.mapM (Env.ofArgs v) = some av)
    (hy : ∀ s, sem.stepGlobal o av s = some (y, s))
    (hrun : NodeRun sem asBool (RunSeqAt sem asBool tableOrder d) env (.theta vs es b) s out) :
    Upd sem asBool (RunSeqAt sem asBool tableOrder d) env'
      (.theta (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs) es'
        (dropFirst vs.length (S.outVals o) [] (Ctx.argsFrom vs.length (S.outVals o)).refs b))
      s out := by
  have hylen : y.length = (S.outVals o).length := outArity_stepGlobal harity (hy s)
  cases hrun with
  | theta ha hloop =>
    rw [hvs] at ha
    injection ha with ha
    subst ha
    have hvlen : v.length = vs.length := mapM_length hvs
    have hargs : (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs).mapM env' =
        some (v ++ y) :=
      mapM_append_some.mpr ⟨v, y, mapM_ext hext hvs, mapM_ofOuts_of hylen hres, rfl⟩
    have hbody : ∀ (v : List (Tagged Val)) (s : State Part)
        (out : Outcome (List (Tagged Val) × State Part)),
        as.mapM (Env.ofArgs v) = some av → v.length = vs.length →
        RunSeqAt sem asBool tableOrder d b v s out →
        RunSeqAt sem asBool tableOrder d
          (dropFirst vs.length (S.outVals o) [] (Ctx.argsFrom vs.length (S.outVals o)).refs b)
          (v ++ y) s (out.map fun r => (r.1 ++ y, r.2)) := by
      intro v s out hav' hlen hR
      cases d with
      | zero => exact hR.elim
      | succ d =>
        rw [← hlen]
        exact dropFirst_run hb _ _ hav' hy (fun env henv => mapM_argsFrom_of hylen henv) hR
    have hkeep : ∀ (v : List (Tagged Val)) (s : State Part) (c : Tagged Val)
        (v' : List (Tagged Val)) (s' : State Part), v.length = vs.length →
        RunSeqAt sem asBool tableOrder d b v s (.ok (c :: v', s')) →
        v'.length = vs.length ∧ as.mapM (Env.ofArgs v') = as.mapM (Env.ofArgs v) := by
      intro v s c v' s' _ hR
      cases d with
      | zero => exact hR.elim
      | succ d =>
        have hinv' := invariant_args hinv hR
        obtain ⟨env₂, _, hout⟩ := hR
        have hl := mapM_length hout
        rw [hlenOut, List.length_cons] at hl
        refine ⟨Nat.succ.inj hl, ?_⟩
        rw [has]
        refine mapM_congr fun ref href => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp href
        rw [Env.ofArgs_arg, Env.ofArgs_arg]
        exact hinv' i hi
    have hloop' := hoist_loop hbody hkeep hloop hav hvlen
    cases out with
    | ok res =>
      obtain ⟨outs, s₁⟩ := res
      exact ⟨outs ++ y, .theta hargs hloop', Pre.append outs y⟩
    | stop => exact .theta hargs hloop'
    | fault => trivial

/-- The motion of a loop-invariant operation out of a `theta` keeps the sequential runs of the
region in table order. -/
theorem hoistTheta_runs (hlaw : sem.Lawful) (harity : sem.OutArity) (u : NodeId) {d : Nat}
    {r : Region S} {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)}
    (h : RunSeqAt sem asBool tableOrder d r args s out) :
    RunSeqAt sem asBool tableOrder d (hoistTheta u r) args s out := by
  rcases hoistTheta_spec u r with heq | ⟨vs, es, b, o, is, hat, hf, hlenOut, hinv, heq⟩
  · rw [heq]
    exact h
  · rw [heq]
    obtain ⟨as, es₀, rest, hb, heff, hidx⟩ := firstOp?_spec hf
    obtain ⟨has, hbound⟩ := argIdxs_spec hidx
    obtain ⟨pre, post, hr, hu⟩ := nodes_split hat
    subst hu
    cases d with
    | zero => exact h.elim
    | succ d =>
      have hr' : r.nodes = pre ++ [] ++ Node.theta vs es b :: post := by
        rw [hr, List.append_nil]
      refine insertAt_run (mid := []) hr' ?_ h
      intro envA envA' sA out' _ hextA hcont
      have hcont' : NodesRun sem asBool (RunSeqAt sem asBool tableOrder d) r
          (pre.length :: (List.range post.length).map (pre.length + 0 + 1 + ·)) envA sA out' :=
        hcont
      obtain ⟨v, hvs, hfirst⟩ := theta_first_op hat hb hcont'
      have hnewargs : (is.map fun i => nthD (vs.map (shiftRef pre.length)) i (.arg 0)).mapM
          envA' = as.mapM (Env.ofArgs v) := by
        rw [has]
        exact outerOp_args hextA hvs hbound
      rcases hfirst with ⟨av, y, s₁, hav, hstep⟩ | ⟨av, hav, hstop, hout'⟩
      · obtain ⟨rfl, hy⟩ := stepGlobal_pure hlaw heff hstep
        refine .inl ⟨y, .op (hnewargs.trans hav) (hy _), ?_⟩
        intro envB envB' sB out hmid hextB hres hrunn
        cases hmid
        exact hoistTheta_upd harity hb has hlenOut hinv hextB hres hvs hav hy hrunn
      · exact .inr ⟨.opStop (hnewargs.trans hav) hstop, hout'⟩

/-! ### The motion out of a `theta` of an operation with arguments that the loop changes -/

theorem mapM_args_some {v : List (Tagged Val)} {is : List Nat} (h : ∀ i ∈ is, i < v.length) :
    ∃ av, (is.map ValRef.arg).mapM (Env.ofArgs v) = some av := by
  refine mapM_some_of_forall fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  simp [Env.ofArgs, List.getElem?_eq_getElem (h i hi)]

/-- One round of the body with its first operation at its end: the operation at the end has
the result or the stop of the operation at the start of the next round. -/
theorem rotate_round (harity : sem.OutArity) {sub : Region S → StepRel Val Part} {b : Region S}
    {o : S.Op} {as : List ValRef} {es₀ : List (Eff × EffRef Eff)} {rest : List (Node S)}
    {is : List Nat} {n : Nat} (hb : b.nodes = .op o as es₀ :: rest)
    (has : as = is.map ValRef.arg) (hbound : ∀ i ∈ is, i < n)
    (hlenOut : b.outVals.length = n + 1) {v y av : List (Tagged Val)} (hvlen : v.length = n)
    (hav : as.mapM (Env.ofArgs v) = some av) (hy : ∀ s, sem.stepGlobal o av s = some (y, s))
    {s s₂ : State Part} {c : Tagged Val} {v' : List (Tagged Val)}
    (h : RegionRun sem asBool sub tableOrder b v s (.ok (c :: v', s₂))) :
    v'.length = n ∧ (∃ av₂, as.mapM (Env.ofArgs v') = some av₂) ∧
      (∀ av₂ y₂, as.mapM (Env.ofArgs v') = some av₂ →
        sem.stepGlobal o av₂ s₂ = some (y₂, s₂) →
        RegionRun sem asBool sub tableOrder (rotBody n o is b) (v ++ y) s
          (.ok (c :: (v' ++ y₂), s₂))) ∧
      (∀ av₂, as.mapM (Env.ofArgs v') = some av₂ → sem.stepOutcome o av₂ s₂ = .stop →
        RegionRun sem asBool sub tableOrder (rotBody n o is b) (v ++ y) s .stop) := by
  subst hvlen
  obtain ⟨env, hrun, hout⟩ := h
  have hl := mapM_length hout
  rw [hlenOut, List.length_cons] at hl
  have hv'len : v'.length = v.length := Nat.succ.inj hl
  obtain ⟨av₂, hav₂⟩ : ∃ av₂, as.mapM (Env.ofArgs v') = some av₂ := by
    rw [has]
    exact mapM_args_some fun i hi => by rw [hv'len]; exact hbound i hi
  refine ⟨hv'len, ⟨av₂, hav₂⟩, ?_⟩
  rcases NodesRun.first_op hb hrun with ⟨av', y', s₁, ha, hs, hrest⟩ | ⟨_, _, _, habs⟩
  · rw [hav] at ha
    injection ha with ha
    subst ha
    have hys := (hy s).symm.trans hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hys
    obtain ⟨rfl, rfl⟩ := hys
    obtain ⟨env₂', hrun', hext⟩ := dropFirst_rest_ok hb (S.outVals o)
      [outerOp o ((b.outVals.drop 1).map (dropRef v.length)) is]
      (Ctx.ofOuts (b.nodes.length - 1) (S.outVals o)).refs hrest
    have hm : b.nodes.length - 1 = rest.length := by
      rw [hb]
      rfl
    have hnodes' := dropFirst_nodes hb v.length (S.outVals o)
      [outerOp o ((b.outVals.drop 1).map (dropRef v.length)) is]
      (Ctx.ofOuts (b.nodes.length - 1) (S.outVals o)).refs
    have htable : tableOrder (rotBody v.length o is b) =
        List.range rest.length ++ [rest.length] := by
      unfold tableOrder rotBody
      rw [hnodes', List.length_append, List.length_map]
      exact List.range_succ
    have hlook : (rotBody v.length o is b).nodes[rest.length]? =
        some (outerOp o ((b.outVals.drop 1).map (dropRef v.length)) is) := by
      unfold rotBody
      rw [hnodes', List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_refl _),
        List.length_map, Nat.sub_self]
      rfl
    have htl : (b.outVals.drop 1).mapM env = some v' := by
      cases hov : b.outVals with
      | nil =>
        rw [hov] at hlenOut
        simp at hlenOut
      | cons x tl =>
        rw [hov] at hout
        obtain ⟨y0, ys, _, hys, heq⟩ := mapM_cons_some.mp hout
        injection heq with _ heq
        rw [heq]
        exact hys
    have htargs : (is.map fun i => nthD ((b.outVals.drop 1).map (dropRef v.length)) i
        (.arg 0)).mapM env₂' = some av₂ := by
      rw [← hav₂, has]
      refine mapM_outer (mapM_ext hext htl) (.arg 0) fun i hi => ?_
      rw [List.length_map, List.length_drop, hlenOut, Nat.add_sub_cancel]
      exact hbound i hi
    refine ⟨fun av₃ y₂ hav₃ hstep₂ => ?_, fun av₃ hav₃ hstop₂ => ?_⟩
    · rw [hav₂] at hav₃
      injection hav₃ with hav₃
      subst hav₃
      have hy₂len : y₂.length = (S.outVals o).length := outArity_stepGlobal harity hstep₂
      have hnode : NodeRun sem asBool sub env₂'
          (outerOp o ((b.outVals.drop 1).map (dropRef v.length)) is) s₂ (.ok (y₂, s₂)) :=
        .op htargs hstep₂
      have hext' : Ext (dropRef v.length) env (env₂'.bind rest.length y₂) := by
        intro ref x hx
        have hne : ∀ q, dropRef v.length ref ≠ .res rest.length q := by
          intro q heq
          cases ref with
          | arg i =>
            have heq' : ValRef.arg i = ValRef.res rest.length q := heq
            cases heq'
          | res k p =>
            cases k with
            | zero =>
              have heq' : ValRef.arg (v.length + p) = ValRef.res rest.length q := heq
              cases heq'
            | succ k =>
              have heq' : ValRef.res k p = ValRef.res rest.length q := heq
              injection heq' with hk _
              subst hk
              have hnone := NodesRun.env_eq hrest (.res (rest.length + 1) p) (fun w q' hw hmem => by
                injection hw with hw _
                subst hw
                obtain ⟨i, hi, hieq⟩ := List.mem_map.mp hmem
                exact absurd (Nat.succ.inj hieq) (Nat.ne_of_lt (List.mem_range.mp hi)))
              rw [hnone] at hx
              simp [Env.bind, Env.ofArgs] at hx
        rw [bind_ne env₂' y₂ hne]
        exact hext _ _ hx
      refine ⟨env₂'.bind rest.length y₂, ?_, ?_⟩
      · rw [htable]
        exact hrun'.append (.cons hlook hnode .nil)
      · show (b.outVals.map (dropRef v.length) ++
            (Ctx.ofOuts (b.nodes.length - 1) (S.outVals o)).refs).mapM
            (env₂'.bind rest.length y₂) = some ((c :: v') ++ y₂)
        rw [hm]
        exact mapM_append_some.mpr ⟨c :: v', y₂, mapM_ext hext' hout,
          mapM_ofOuts _ _ hy₂len, rfl⟩
    · rw [hav₂] at hav₃
      injection hav₃ with hav₃
      subst hav₃
      show NodesRun sem asBool sub _ (tableOrder (rotBody v.length o is b))
        (Env.ofArgs (v ++ y)) s .stop
      rw [htable]
      exact hrun'.append (.stop hlook (.opStop htargs hstop₂))
  · cases habs

/-- A stop of the body is a stop of the body with its first operation at its end. -/
theorem rotate_stop {sub : Region S → StepRel Val Part} {b : Region S} {o : S.Op}
    {as : List ValRef} {es₀ : List (Eff × EffRef Eff)} {rest : List (Node S)} (is : List Nat)
    {n : Nat} (hb : b.nodes = .op o as es₀ :: rest) {v y av : List (Tagged Val)}
    (hvlen : v.length = n) (hav : as.mapM (Env.ofArgs v) = some av)
    (hy : ∀ s, sem.stepGlobal o av s = some (y, s)) {s : State Part}
    (h : RegionRun sem asBool sub tableOrder b v s .stop) :
    RegionRun sem asBool sub tableOrder (rotBody n o is b) (v ++ y) s .stop := by
  subst hvlen
  have hnodes' := dropFirst_nodes hb v.length (S.outVals o)
    [outerOp o ((b.outVals.drop 1).map (dropRef v.length)) is]
    (Ctx.ofOuts (b.nodes.length - 1) (S.outVals o)).refs
  have htable : tableOrder (rotBody v.length o is b) =
      List.range rest.length ++ [rest.length] := by
    unfold tableOrder rotBody
    rw [hnodes', List.length_append, List.length_map]
    exact List.range_succ
  rcases NodesRun.first_op hb h with ⟨av', y', s₁, ha, hs, hrest⟩ | ⟨av', ha, hstop, _⟩
  · rw [hav] at ha
    injection ha with ha
    subst ha
    have hys := (hy s).symm.trans hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hys
    obtain ⟨rfl, rfl⟩ := hys
    show NodesRun sem asBool sub _ (tableOrder (rotBody v.length o is b))
      (Env.ofArgs (v ++ y)) s .stop
    rw [htable]
    exact (dropFirst_rest_stop hb _ _ _ hrest).stop_append _
  · rw [hav] at ha
    injection ha with ha
    subst ha
    exact (stepGlobal_not_stop (hy s) hstop).elim

/-- The loop of a body on the values with more values at their end, for an outcome of the
loop. -/
def LoopExt (asBool : Tagged Val → Option Bool) (R' : StepRel Val Part)
    (v : List (Tagged Val)) (s : State Part) :
    Outcome (List (Tagged Val) × State Part) → Prop
  | .ok (outs, s₁) => ∃ ys, ThetaRun asBool R' v s (.ok (outs ++ ys, s₁))
  | .stop => ThetaRun asBool R' v s .stop
  | .fault => True

/-- A loop of a body is a loop of the body with its first operation at its end, on the values
with the outputs of the operation. -/
theorem rotate_loop {R R' : StepRel Val Part} {o : S.Op} {as : List ValRef} {n : Nat}
    (hfirst : ∀ v s out, R v s out →
      (∃ av y s₁, as.mapM (Env.ofArgs v) = some av ∧ sem.stepGlobal o av s = some (y, s₁)) ∨
        (∃ av, as.mapM (Env.ofArgs v) = some av ∧ sem.stepOutcome o av s = .stop ∧
          out = .stop))
    (hpure : ∀ av y s s₁, sem.stepGlobal o av s = some (y, s₁) →
      s₁ = s ∧ ∀ s₂, sem.stepGlobal o av s₂ = some (y, s₂))
    (hspec : ∀ (av : List (Tagged Val)) (s : State Part), av.length = as.length →
      ∃ y, sem.stepGlobal o av s = some (y, s))
    (hround : ∀ v y av s c v' s₂, v.length = n → as.mapM (Env.ofArgs v) = some av →
      (∀ s, sem.stepGlobal o av s = some (y, s)) → R v s (.ok (c :: v', s₂)) →
      v'.length = n ∧ (∃ av₂, as.mapM (Env.ofArgs v') = some av₂) ∧
        (∀ av₂ y₂, as.mapM (Env.ofArgs v') = some av₂ →
          sem.stepGlobal o av₂ s₂ = some (y₂, s₂) → R' (v ++ y) s (.ok (c :: (v' ++ y₂), s₂))) ∧
        (∀ av₂, as.mapM (Env.ofArgs v') = some av₂ → sem.stepOutcome o av₂ s₂ = .stop →
          R' (v ++ y) s .stop))
    (hstop : ∀ v y av s, v.length = n → as.mapM (Env.ofArgs v) = some av →
      (∀ s, sem.stepGlobal o av s = some (y, s)) → R v s .stop → R' (v ++ y) s .stop)
    {v : List (Tagged Val)} {s : State Part} {out : Outcome (List (Tagged Val) × State Part)}
    (h : ThetaRun asBool R v s out) :
    ∀ y av, v.length = n → as.mapM (Env.ofArgs v) = some av →
      (∀ s, sem.stepGlobal o av s = some (y, s)) → LoopExt asBool R' (v ++ y) s out := by
  induction h with
  | done hb hc =>
    intro y av hlen hav hy
    obtain ⟨_, ⟨av₂, hav₂⟩, hok, _⟩ := hround _ _ _ _ _ _ _ hlen hav hy hb
    obtain ⟨y₂, hstep₂⟩ := hspec av₂ _ (mapM_length hav₂)
    exact ⟨y₂, .done (hok av₂ y₂ hav₂ hstep₂) hc⟩
  | @again v v₁ s s₁ c o' hb hc hrest ih =>
    intro y av hlen hav hy
    obtain ⟨hlen₁, ⟨av₂, hav₂⟩, hok, hstop'⟩ := hround _ _ _ _ _ _ _ hlen hav hy hb
    obtain ⟨o₁, hR₁, himp⟩ := ThetaRun.first hrest
    rcases hfirst _ _ _ hR₁ with ⟨av', y₂, s₁', hav', hs⟩ | ⟨av', hav', hstop₂, ho₁⟩
    · rw [hav₂] at hav'
      injection hav' with hav'
      subst hav'
      obtain ⟨rfl, hy₂⟩ := hpure _ _ _ _ hs
      have hbody := hok av₂ y₂ hav₂ (hy₂ _)
      have hloop := ih y₂ av₂ hlen₁ hav₂ hy₂
      cases o' with
      | ok res =>
        obtain ⟨outs, s₂⟩ := res
        obtain ⟨ys, hloop'⟩ := hloop
        exact ⟨ys, .again hbody hc hloop'⟩
      | stop => exact .again hbody hc hloop
      | fault => trivial
    · rw [hav₂] at hav'
      injection hav' with hav'
      subst hav'
      rw [himp ho₁]
      exact .stop (hstop' av₂ hav₂ hstop₂)
  | stop hb =>
    intro y av hlen hav hy
    exact .stop (hstop _ _ _ _ hlen hav hy hb)

omit [DecidableEq Eff] in
theorem rotateTheta_spec (u : NodeId) (r : Region S) :
    rotateTheta u r = r ∨ ∃ vs es b o is, r.nodes[u]? = some (.theta vs es b) ∧
      firstOp? vs.length b = some (o, is) ∧ b.outVals.length = vs.length + 1 ∧
      rotateTheta u r = insertAt u u (outerOp o (vs.map (shiftRef u)) is)
        (.theta (vs.map (shiftRef u) ++ (Ctx.ofOuts u (S.outVals o)).refs)
          (es.map fun p => (p.1, p.2.mapNode (shiftAt u))) (rotBody vs.length o is b)) r := by
  cases hn : nth? r.nodes u with
  | none => exact .inl (by simp only [rotateTheta, hn])
  | some node =>
    cases ht : theta? node with
    | none => exact .inl (by simp only [rotateTheta, hn, ht])
    | some t =>
      obtain ⟨vs, es, b⟩ := t
      have hnode : node = .theta vs es b := by
        cases node with
        | theta vs' es' b' =>
          simp only [theta?, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl⟩ := ht
          rfl
        | op _ _ _ => simp [theta?] at ht
        | select _ _ _ _ => simp [theta?] at ht
        | gamma _ _ _ _ => simp [theta?] at ht
      cases hf : firstOp? vs.length b with
      | none => exact .inl (by simp only [rotateTheta, hn, ht, hf])
      | some f =>
        obtain ⟨o, is⟩ := f
        cases hc : decide (b.outVals.length = vs.length + 1) with
        | false => exact .inl (by simp only [rotateTheta, hn, ht, hf, hc])
        | true =>
          refine .inr ⟨vs, es, b, o, is, by rw [← nth?_eq_getElem?, hn, hnode], hf,
            of_decide_eq_true hc, ?_⟩
          simp only [rotateTheta, hn, ht, hf, hc]

/-- The `theta` with its first operation at the end of its body has the runs of the `theta`,
in an environment with the outputs `y` of the operation at node `w`. -/
theorem rotateTheta_upd (hlaw : sem.Lawful) (harity : sem.OutArity) {d : Nat}
    {vs : List ValRef} {es es' : List (Eff × EffRef Eff)} {b : Region S} {o : S.Op}
    {as : List ValRef} {es₀ : List (Eff × EffRef Eff)} {rest : List (Node S)} {is : List Nat}
    (hb : b.nodes = .op o as es₀ :: rest) (heff : S.effects o = [])
    (has : as = is.map ValRef.arg) (hbound : ∀ i ∈ is, i < vs.length)
    (hlenOut : b.outVals.length = vs.length + 1)
    (hspec : ∀ (av : List (Tagged Val)) (s : State Part), av.length = as.length →
      ∃ y, sem.stepGlobal o av s = some (y, s))
    {w : NodeId} {env env' : Env Val} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} {y av v : List (Tagged Val)}
    (hext : Ext (shiftRef w) env env') (hres : ∀ p, env' (.res w p) = y[p]?)
    (hvs : vs.mapM env = some v) (hav : as.mapM (Env.ofArgs v) = some av)
    (hy : ∀ s, sem.stepGlobal o av s = some (y, s))
    (hrun : NodeRun sem asBool (RunSeqAt sem asBool tableOrder d) env (.theta vs es b) s out) :
    Upd sem asBool (RunSeqAt sem asBool tableOrder d) env'
      (.theta (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs) es'
        (rotBody vs.length o is b)) s out := by
  have hylen : y.length = (S.outVals o).length := outArity_stepGlobal harity (hy s)
  cases hrun with
  | theta ha hloop =>
    rw [hvs] at ha
    injection ha with ha
    subst ha
    have hvlen : v.length = vs.length := mapM_length hvs
    have hargs : (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs).mapM env' =
        some (v ++ y) :=
      mapM_append_some.mpr ⟨v, y, mapM_ext hext hvs, mapM_ofOuts_of hylen hres, rfl⟩
    have hloop' : LoopExt asBool (RunSeqAt sem asBool tableOrder d (rotBody vs.length o is b))
        (v ++ y) s out := by
      refine rotate_loop (R := RunSeqAt sem asBool tableOrder d b) (n := vs.length) ?_
        (fun _ _ _ _ hs => stepGlobal_pure hlaw heff hs) hspec ?_ ?_ hloop y av hvlen hav hy
      · intro v s out hR
        cases d with
        | zero => exact hR.elim
        | succ d => exact RegionRun.first_op hb hR
      · intro v y av s c v' s₂ hlen hav' hy' hR
        cases d with
        | zero => exact hR.elim
        | succ d => exact rotate_round harity hb has hbound hlenOut hlen hav' hy' hR
      · intro v y av s hlen hav' hy' hR
        cases d with
        | zero => exact hR.elim
        | succ d => exact rotate_stop is hb hlen hav' hy' hR
    cases out with
    | ok res =>
      obtain ⟨outs, s₁⟩ := res
      obtain ⟨ys, hloop''⟩ := hloop'
      exact ⟨outs ++ ys, .theta hargs hloop'', Pre.append outs ys⟩
    | stop => exact .theta hargs hloop'
    | fault => trivial

/-- The operation that `rotateTheta u` moves has a result, with the same state, on each list of
input values of its number. -/
def RotSafe (sem : OpSem S Val Part) (u : NodeId) (r : Region S) : Prop :=
  ∀ vs es b o is, r.nodes[u]? = some (.theta vs es b) → firstOp? vs.length b = some (o, is) →
    ∀ (av : List (Tagged Val)) (s : State Part), av.length = is.length →
      ∃ y, sem.stepGlobal o av s = some (y, s)

/-- The motion of the first operation of a `theta` body to the place before the `theta` and to
the end of the body keeps the sequential runs of the region in table order, when the operation
has a result on each list of input values of its number. -/
theorem rotateTheta_runs (hlaw : sem.Lawful) (harity : sem.OutArity) (u : NodeId)
    {r : Region S} (hspec : RotSafe sem u r)
    {d : Nat} {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)}
    (h : RunSeqAt sem asBool tableOrder d r args s out) :
    RunSeqAt sem asBool tableOrder d (rotateTheta u r) args s out := by
  rcases rotateTheta_spec u r with heq | ⟨vs, es, b, o, is, hat, hf, hlenOut, heq⟩
  · rw [heq]
    exact h
  · rw [heq]
    have hspec' := hspec vs es b o is hat hf
    obtain ⟨as, es₀, rest, hb, heff, hidx⟩ := firstOp?_spec hf
    obtain ⟨has, hbound⟩ := argIdxs_spec hidx
    obtain ⟨pre, post, hr, hu⟩ := nodes_split hat
    subst hu
    cases d with
    | zero => exact h.elim
    | succ d =>
      have hr' : r.nodes = pre ++ [] ++ Node.theta vs es b :: post := by
        rw [hr, List.append_nil]
      refine insertAt_run (mid := []) hr' ?_ h
      intro envA envA' sA out' _ hextA hcont
      have hcont' : NodesRun sem asBool (RunSeqAt sem asBool tableOrder d) r
          (pre.length :: (List.range post.length).map (pre.length + 0 + 1 + ·)) envA sA out' :=
        hcont
      obtain ⟨v, hvs, hfirst⟩ := theta_first_op hat hb hcont'
      have hnewargs : (is.map fun i => nthD (vs.map (shiftRef pre.length)) i (.arg 0)).mapM
          envA' = as.mapM (Env.ofArgs v) := by
        rw [has]
        exact outerOp_args hextA hvs hbound
      rcases hfirst with ⟨av, y, s₁, hav, hstep⟩ | ⟨av, hav, hstop, hout'⟩
      · obtain ⟨rfl, hy⟩ := stepGlobal_pure hlaw heff hstep
        refine .inl ⟨y, .op (hnewargs.trans hav) (hy _), ?_⟩
        intro envB envB' sB out hmid hextB hres hrunn
        cases hmid
        refine rotateTheta_upd hlaw harity hb heff has hbound hlenOut ?_ hextB hres hvs hav hy
          hrunn
        intro av' s' hlen'
        exact hspec' av' s' (by rw [hlen', has, List.length_map])
      · exact .inr ⟨.opStop (hnewargs.trans hav) hstop, hout'⟩

/-! ### The motion out of a `gamma` -/

theorem nodes_split3 {α : Type} {l : List α} {w u : Nat} {x : α} (h : l[u]? = some x)
    (hle : w ≤ u) :
    ∃ pre mid post, l = pre ++ mid ++ x :: post ∧ pre.length = w ∧
      pre.length + mid.length = u := by
  obtain ⟨pre₀, post, hl, hu⟩ := nodes_split h
  refine ⟨pre₀.take w, pre₀.drop w, post, by rw [List.take_append_drop]; exact hl,
    List.length_take_of_le (by rw [hu]; exact hle), ?_⟩
  rw [← List.length_append, List.take_append_drop]
  exact hu

omit [DecidableEq Eff] in
theorem map_append_nil (out : Outcome (List (Tagged Val) × State Part)) :
    (out.map fun r => (r.1 ++ [], r.2)) = out := by
  cases out with
  | ok res =>
    obtain ⟨outs, s⟩ := res
    show Outcome.ok (outs ++ [], s) = Outcome.ok (outs, s)
    rw [List.append_nil]
  | stop => rfl
  | fault => rfl

/-- A region with new arguments that it does not read has the runs of the region. -/
theorem addArgs_run {sub : Region S → StepRel Val Part} {b : Region S} (outTys : List Ty)
    {v : List (Tagged Val)} (y : List (Tagged Val)) {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)}
    (h : RegionRun sem asBool sub tableOrder b v s out) :
    RegionRun sem asBool sub tableOrder (addArgs outTys b) (v ++ y) s out := by
  have hext0 : Ext id (Env.ofArgs v) (Env.ofArgs (v ++ y)) := by
    intro ref x hx
    cases ref with
    | arg i =>
      have hx' : v[i]? = some x := (Env.ofArgs_arg v i).symm.trans hx
      show Env.ofArgs (v ++ y) (.arg i) = some x
      rw [Env.ofArgs_arg, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx').1]
      exact hx'
    | res k p =>
      have hx' : (none : Option (Tagged Val)) = some x := hx
      cases hx'
  have hnode : ∀ u ∈ tableOrder b, ∀ n, b.nodes[u]? = some n →
      ∃ n', (addArgs outTys b).nodes[id u]? = some n' ∧ NodeSim sem asBool sub sub id n n' :=
    fun u _ n hn => ⟨n, hn, NodeSim.weaken sub n⟩
  have hbind : ∀ u ∈ tableOrder b, ∀ (e e' : Env Val) (outs outs' : List (Tagged Val)),
      Ext id e e' → Pre outs outs' → Ext id (e.bind u outs) (e'.bind (id u) outs') :=
    fun u _ e e' outs outs' h hp =>
      h.bind (σ := id) hp (fun _ => rfl) (fun ref href q heq => href q heq)
  cases out with
  | ok res =>
    obtain ⟨outs, s'⟩ := res
    obtain ⟨env, hrun, hout⟩ := h
    obtain ⟨env', hrun', hext⟩ := NodesRun.sim_ok hnode hbind hext0 hrun
    rw [List.map_id] at hrun'
    exact ⟨env', hrun', mapM_mono hext hout⟩
  | stop =>
    have hrun' := NodesRun.sim_stop hnode hbind hext0 h
    rw [List.map_id] at hrun'
    exact hrun'
  | fault => exact h

/-- The values that the environment has after the nodes before `w` stay in a run of nodes
from `w`. -/
theorem NodesRun.persist {sub : Region S → StepRel Val Part} {r : Region S} {w : Nat}
    {args : List (Tagged Val)} {s₀ : State Part} {envA : Env Val} {sA : State Part}
    (hpre : NodesRun sem asBool sub r (List.range w) (Env.ofArgs args) s₀ (.ok (envA, sA)))
    {us : List NodeId} {envB : Env Val} {sB : State Part}
    (hmid : NodesRun sem asBool sub r us envA sA (.ok (envB, sB)))
    (hus : ∀ j ∈ us, w ≤ j) : Ext id envA envB := by
  intro ref x hx
  show envB ref = some x
  rw [NodesRun.env_eq hmid ref ?_]
  · exact hx
  · intro j q hj hmem
    subst hj
    have hnone := NodesRun.env_eq hpre (.res j q) (fun j' q' hj' hmem' => by
      injection hj' with hj' _
      subst hj'
      exact Nat.not_le.mpr (List.mem_range.mp hmem') (hus j hmem))
    rw [hnone] at hx
    have hx' : (none : Option (Tagged Val)) = some x := hx
    cases hx'

omit [DecidableEq Eff] in
theorem gamma2?_spec {node : Node S} {c : ValRef} {vs : List ValRef}
    {es : List (Eff × EffRef Eff)} {bT bF : Region S}
    (h : gamma2? node = some (c, vs, es, bT, bF)) : node = .gamma c vs es [bT, bF] := by
  cases node with
  | gamma c' vs' es' brs =>
    cases brs with
    | nil => simp [gamma2?] at h
    | cons bT' rest =>
      cases rest with
      | nil => simp [gamma2?] at h
      | cons bF' rest' =>
        cases rest' with
        | nil =>
          simp only [gamma2?, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          rfl
        | cons _ _ => simp [gamma2?] at h
  | op _ _ _ => simp [gamma2?] at h
  | select _ _ _ _ => simp [gamma2?] at h
  | theta _ _ _ => simp [gamma2?] at h

omit [DecidableEq Eff] in
theorem hoistGamma_spec (w u : NodeId) (r : Region S) :
    hoistGamma w u r = r ∨ ∃ c vs es bT bF o is,
      r.nodes[u]? = some (.gamma c vs es [bT, bF]) ∧ firstOp? vs.length bT = some (o, is) ∧
      w ≤ u ∧ specOp? u r = some (o, is.map fun i => nthD vs i (.arg 0)) ∧
      hoistGamma w u r = insertAt w u (outerOp o (vs.map (shiftRef w)) is)
        (.gamma (shiftRef w c) (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs)
          (es.map fun p => (p.1, p.2.mapNode (shiftAt w)))
          [dropFirst vs.length (S.outVals o) [] [] bT, addArgs (S.outVals o) bF]) r := by
  cases hn : nth? r.nodes u with
  | none => exact .inl (by simp only [hoistGamma, hn])
  | some node =>
    cases hg : gamma2? node with
    | none => exact .inl (by simp only [hoistGamma, hn, hg])
    | some t =>
      obtain ⟨c, vs, es, bT, bF⟩ := t
      have hnode : node = .gamma c vs es [bT, bF] := gamma2?_spec hg
      cases hf : firstOp? vs.length bT with
      | none => exact .inl (by simp only [hoistGamma, hn, hg, hf])
      | some f =>
        obtain ⟨o, is⟩ := f
        cases hle : Nat.ble w u with
        | false => exact .inl (by simp only [hoistGamma, hn, hg, hf, hle])
        | true =>
          refine .inr ⟨c, vs, es, bT, bF, o, is, by rw [← nth?_eq_getElem?, hn, hnode], hf,
            Nat.le_of_ble_eq_true hle, by simp only [specOp?, hn, hg, hf], ?_⟩
          simp only [hoistGamma, hn, hg, hf, hle]

/-- The `gamma` with the outputs of the first operation of its first branch as new arguments
has the runs of the `gamma`, in an environment with the outputs `y` of the operation at node
`w`. -/
theorem hoistGamma_upd (harity : sem.OutArity) {d : Nat} {c : ValRef} {vs : List ValRef}
    {es es' : List (Eff × EffRef Eff)} {bT bF : Region S} {o : S.Op} {as : List ValRef}
    {es₀ : List (Eff × EffRef Eff)} {rest : List (Node S)} {is : List Nat}
    (hb : bT.nodes = .op o as es₀ :: rest) (has : as = is.map ValRef.arg)
    (hbound : ∀ i ∈ is, i < vs.length) {w : NodeId} {env env' : Env Val} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} {y av : List (Tagged Val)}
    (hext : Ext (shiftRef w) env env') (hres : ∀ p, env' (.res w p) = y[p]?)
    (hav : (is.map fun i => nthD vs i (.arg 0)).mapM env = some av)
    (hy : ∀ s, sem.stepGlobal o av s = some (y, s))
    (hrun : NodeRun sem asBool (RunSeqAt sem asBool tableOrder d) env
      (.gamma c vs es [bT, bF]) s out) :
    Upd sem asBool (RunSeqAt sem asBool tableOrder d) env'
      (.gamma (shiftRef w c) (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs) es'
        [dropFirst vs.length (S.outVals o) [] [] bT, addArgs (S.outVals o) bF]) s out := by
  have hylen : y.length = (S.outVals o).length := outArity_stepGlobal harity (hy s)
  cases hrun with
  | @gamma _ _ _ _ flag b br v _ _ hc hb' hbr hvs hsub =>
    have hvlen : v.length = vs.length := mapM_length hvs
    have hargs : (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs).mapM env' =
        some (v ++ y) :=
      mapM_append_some.mpr ⟨v, y, mapM_ext hext hvs, mapM_ofOuts_of hylen hres, rfl⟩
    have hav' : as.mapM (Env.ofArgs v) = some av := by
      rw [has, ← mapM_outer hvs (.arg 0) hbound]
      exact hav
    have hrun' : RunSeqAt sem asBool tableOrder d
        (if b then dropFirst vs.length (S.outVals o) [] [] bT else addArgs (S.outVals o) bF)
        (v ++ y) s out := by
      cases b with
      | true =>
        have hbr' : bT = br := by simpa using hbr
        subst hbr'
        cases d with
        | zero => exact hsub.elim
        | succ d =>
          have hdrop := dropFirst_run hb (S.outVals o) [] hav' hy (ey := [])
            (fun _ _ => rfl) hsub
          rw [map_append_nil, hvlen] at hdrop
          exact hdrop
      | false =>
        have hbr' : bF = br := by simpa using hbr
        subst hbr'
        cases d with
        | zero => exact hsub.elim
        | succ d => exact addArgs_run (S.outVals o) y hsub
    have hnode : NodeRun sem asBool (RunSeqAt sem asBool tableOrder d) env'
        (.gamma (shiftRef w c) (vs.map (shiftRef w) ++ (Ctx.ofOuts w (S.outVals o)).refs) es'
          [dropFirst vs.length (S.outVals o) [] [] bT, addArgs (S.outVals o) bF]) s out :=
      .gamma (b := b) (hext _ _ hc) hb' (by cases b <;> rfl) hargs hrun'
    cases out with
    | ok res =>
      obtain ⟨outs, s₁⟩ := res
      exact ⟨outs, hnode, Pre.refl outs⟩
    | stop => exact hnode
    | fault => trivial

omit [DecidableEq Eff] in
theorem specOp?_spec {u : NodeId} {r : Region S} {o : S.Op} {newArgs : List ValRef}
    (h : specOp? u r = some (o, newArgs)) :
    ∃ c vs es bT bF is, r.nodes[u]? = some (.gamma c vs es [bT, bF]) ∧
      firstOp? vs.length bT = some (o, is) ∧ newArgs = is.map fun i => nthD vs i (.arg 0) := by
  cases hn : nth? r.nodes u with
  | none =>
    simp only [specOp?, hn] at h
    cases h
  | some node =>
    cases hg : gamma2? node with
    | none =>
      simp only [specOp?, hn, hg] at h
      cases h
    | some t =>
      obtain ⟨c, vs, es, bT, bF⟩ := t
      cases hf : firstOp? vs.length bT with
      | none =>
        simp only [specOp?, hn, hg, hf] at h
        cases h
      | some f =>
        obtain ⟨o', is⟩ := f
        simp only [specOp?, hn, hg, hf, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨c, vs, es, bT, bF, is, by rw [← nth?_eq_getElem?, hn, gamma2?_spec hg], hf, rfl⟩

/-- The operation that `hoistGamma w u` moves has a result, with the same state, in the run of
the region on `args` from `s`, on the values of its arguments after the nodes before `w`. -/
def SpecSafe (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (w u : NodeId)
    (r : Region S) (args : List (Tagged Val)) (s : State Part) : Prop :=
  ∀ o newArgs, specOp? u r = some (o, newArgs) →
    ∀ (d : Nat) (envA : Env Val) (sA : State Part),
      NodesRun sem asBool (RunSeqAt sem asBool tableOrder d) r (List.range w)
        (Env.ofArgs args) s (.ok (envA, sA)) →
      ∃ av y, newArgs.mapM envA = some av ∧ sem.stepGlobal o av sA = some (y, sA)

/-- The motion of the first operation of the first branch of a `gamma` to the place `w` keeps
the sequential runs of the region in table order, in a run where the operation has a result on
the values of its arguments after the nodes before `w`. -/
theorem hoistGamma_runs (hlaw : sem.Lawful) (harity : sem.OutArity) (w u : NodeId)
    {r : Region S} {args : List (Tagged Val)} {s : State Part}
    (hspec : SpecSafe sem asBool w u r args s) {d : Nat}
    {out : Outcome (List (Tagged Val) × State Part)}
    (h : RunSeqAt sem asBool tableOrder d r args s out) :
    RunSeqAt sem asBool tableOrder d (hoistGamma w u r) args s out := by
  rcases hoistGamma_spec w u r with heq | ⟨c, vs, es, bT, bF, o, is, hat, hf, hle, hsp, heq⟩
  · rw [heq]
    exact h
  · rw [heq]
    have hspec' := hspec o _ hsp
    obtain ⟨as, es₀, rest, hb, heff, hidx⟩ := firstOp?_spec hf
    obtain ⟨has, hbound⟩ := argIdxs_spec hidx
    obtain ⟨pre, mid, post, hr, hw, hu⟩ := nodes_split3 hat hle
    subst hw
    subst hu
    cases d with
    | zero => exact h.elim
    | succ d =>
    refine insertAt_run hr ?_ h
    intro envA envA' sA out' hpre hextA hcont
    obtain ⟨av, y, hav, hstep⟩ := hspec' d envA sA hpre
    obtain ⟨_, hy⟩ := stepGlobal_pure hlaw heff hstep
    refine .inl ⟨y, .op ?_ (hy sA), ?_⟩
    · have hmap : (is.map fun i => nthD (vs.map (shiftRef pre.length)) i (.arg 0)) =
          (is.map fun i => nthD vs i (.arg 0)).map (shiftRef pre.length) := by
        rw [List.map_map]
        exact List.map_congr_left fun i _ => nthD_map (shiftRef pre.length) vs i (.arg 0)
      rw [hmap]
      exact mapM_ext hextA hav
    · intro envB envB' sB out hmid hextB hres hrunn
      have hpersist := NodesRun.persist hpre hmid (fun j hj => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hj
        exact Nat.le_add_right ..)
      exact hoistGamma_upd harity hb has hbound hextB hres (mapM_mono hpersist hav) hy hrunn

/-! ### A rewrite of a sub-region -/

theorem getElem?_mapAt {α : Type} (f : α → α) :
    ∀ (j : Nat) (l : List α) (i : Nat),
      (mapAt f j l)[i]? = if i = j then (l[i]?).map f else l[i]? := by
  intro j l
  induction l generalizing j with
  | nil => intro i; cases j <;> simp [mapAt]
  | cons x xs ih =>
    intro i
    cases j with
    | zero => cases i <;> simp [mapAt]
    | succ j => cases i <;> simp [mapAt, ih]

theorem length_mapAt {α : Type} (f : α → α) :
    ∀ (j : Nat) (l : List α), (mapAt f j l).length = l.length := by
  intro j l
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons x xs ih => cases j <;> simp [mapAt, ih]

/-- A node with a rewrite of a sub-region has the runs of the node, when the rewrite keeps
the runs of the sub-region. -/
theorem nodeAtBranch_sim {sub : Region S → StepRel Val Part} {j : Nat}
    {f : Region S → Region S} (n : Node S)
    (hf : ∀ b, branch? j n = some b → ∀ v s o, sub b v s o → sub (f b) v s o) :
    NodeSim sem asBool sub sub id n (nodeAtBranch j f n) := by
  intro env env' s hext
  have key : ∀ o, NodeRun sem asBool sub env n s o →
      NodeRun sem asBool sub env' (nodeAtBranch j f n) s o := by
    intro o hrun
    cases hrun with
    | op ha hs => exact .op (mapM_mono hext ha) hs
    | opStop ha hs => exact .opStop (mapM_mono hext ha) hs
    | select hc hb ho => exact .select (hext _ _ hc) hb (mapM_mono hext ho)
    | @gamma c vs es brs flag b br args _ _ hc hb hbr ha hsub =>
      have hlook := getElem?_mapAt f j brs (if b then 0 else 1)
      rw [hbr] at hlook
      by_cases hidx : (if b then 0 else 1) = j
      · rw [if_pos hidx] at hlook
        have hlook' : (mapAt f j brs)[if b then 0 else 1]? = some (f br) := hlook
        have hbranch : branch? j (Node.gamma c vs es brs) = some br := by
          show nth? brs j = some br
          rw [nth?_eq_getElem?, ← hidx]
          exact hbr
        exact .gamma (hext _ _ hc) hb hlook' (mapM_mono hext ha) (hf br hbranch _ _ _ hsub)
      · rw [if_neg hidx] at hlook
        exact .gamma (hext _ _ hc) hb hlook (mapM_mono hext ha) hsub
    | @theta vs es body args _ _ ha hloop =>
      cases j with
      | zero => exact .theta (mapM_mono hext ha) (hloop.mono (hf body rfl))
      | succ j => exact .theta (mapM_mono hext ha) hloop
  exact ⟨fun outs s₁ hr => ⟨outs, key _ hr, Pre.refl outs⟩, key _⟩

/-- A rewrite of a sub-region keeps the sequential runs of the region in table order, when it
keeps the runs of the sub-region. -/
theorem atBranch_runs (u : NodeId) (j : Nat) {f : Region S → Region S} {r : Region S}
    (hf : ∀ b, subAt u j r = some b → ∀ d v s o, RunSeqAt sem asBool tableOrder d b v s o →
      RunSeqAt sem asBool tableOrder d (f b) v s o)
    {d : Nat} {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)}
    (h : RunSeqAt sem asBool tableOrder d r args s out) :
    RunSeqAt sem asBool tableOrder d (atBranch u j f r) args s out := by
  cases d with
  | zero => exact h.elim
  | succ d =>
    have hnode : ∀ w ∈ tableOrder r, ∀ n, r.nodes[w]? = some n →
        ∃ n', (atBranch u j f r).nodes[id w]? = some n' ∧
          NodeSim sem asBool (RunSeqAt sem asBool tableOrder d)
            (RunSeqAt sem asBool tableOrder d) id n n' := by
      intro w _ n hn
      have hlook : (atBranch u j f r).nodes[w]? =
          if w = u then (r.nodes[w]?).map (nodeAtBranch j f) else r.nodes[w]? :=
        getElem?_mapAt _ u r.nodes w
      rw [hn] at hlook
      by_cases hw : w = u
      · rw [if_pos hw] at hlook
        refine ⟨_, hlook, nodeAtBranch_sim n fun b hb => hf b ?_ d⟩
        unfold subAt
        rw [nth?_eq_getElem?, ← hw, hn]
        exact hb
      · rw [if_neg hw] at hlook
        exact ⟨n, hlook, NodeSim.weaken _ n⟩
    have hbind : ∀ w ∈ tableOrder r, ∀ (e e' : Env Val) (outs outs' : List (Tagged Val)),
        Ext id e e' → Pre outs outs' → Ext id (e.bind w outs) (e'.bind (id w) outs') :=
      fun w _ e e' outs outs' h hp =>
        h.bind (σ := id) hp (fun _ => rfl) (fun ref href q heq => href q heq)
    have htab : tableOrder (atBranch u j f r) = tableOrder r := by
      unfold tableOrder
      show List.range (mapAt (nodeAtBranch j f) u r.nodes).length = _
      rw [length_mapAt]
    have hext0 : Ext id (Env.ofArgs args) (Env.ofArgs args) := fun _ _ h => h
    cases out with
    | ok res =>
      obtain ⟨outs, s'⟩ := res
      obtain ⟨env, hrun, hout⟩ := h
      obtain ⟨env', hrun', hext⟩ := NodesRun.sim_ok hnode hbind hext0 hrun
      rw [List.map_id] at hrun'
      exact ⟨env', by rw [htab]; exact hrun', mapM_mono hext hout⟩
    | stop =>
      have hrun' := NodesRun.sim_stop hnode hbind hext0 h
      rw [List.map_id] at hrun'
      show NodesRun sem asBool _ (atBranch u j f r) (tableOrder (atBranch u j f r)) _ s .stop
      rw [htab]
      exact hrun'
    | fault => exact h

/-! ### The form of a region after a motion -/

omit [DecidableEq Eff] in
theorem hoistTheta_inVals (u : NodeId) (r : Region S) : (hoistTheta u r).inVals = r.inVals := by
  rcases hoistTheta_spec u r with h | ⟨_, _, _, _, _, _, _, _, _, h⟩ <;> rw [h] <;> rfl

omit [DecidableEq Eff] in
theorem rotateTheta_inVals (u : NodeId) (r : Region S) :
    (rotateTheta u r).inVals = r.inVals := by
  rcases rotateTheta_spec u r with h | ⟨_, _, _, _, _, _, _, _, h⟩ <;> rw [h] <;> rfl

omit [DecidableEq Eff] in
theorem hoistGamma_inVals (w u : NodeId) (r : Region S) :
    (hoistGamma w u r).inVals = r.inVals := by
  rcases hoistGamma_spec w u r with h | ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ <;> rw [h] <;> rfl

omit [DecidableEq Eff] in
/-- The first operation of a region with an `outerOp` as its first node. -/
theorem firstOp?_outer {n : Nat} {b : Region S} {o o' : S.Op} {vs : List ValRef}
    {is is' : List Nat} {n' : Node S}
    (h : firstOp? n (insertAt 0 0 (outerOp o' vs is') n' b) = some (o, is)) :
    o = o' ∧ argIdxs n (is'.map fun i => nthD vs i (.arg 0)) = some is := by
  obtain ⟨as, es, rest, hb, _, hidx⟩ := firstOp?_spec h
  have hb' : Node.op o' (is'.map fun i => nthD vs i (.arg 0)) [] :: _ = Node.op o as es :: rest :=
    hb
  injection hb' with hnode _
  injection hnode with ho has _
  subst ho
  subst has
  exact ⟨rfl, hidx⟩

omit [DecidableEq Eff] in
/-- The first operation of a region after `hoistTheta 0`: the first operation of the region, or
the first operation of the body of the `theta` at node `0`. -/
theorem firstOp?_hoistTheta_zero {n : Nat} {b : Region S} {o : S.Op} {is : List Nat}
    (h : firstOp? n (hoistTheta 0 b) = some (o, is)) :
    firstOp? n b = some (o, is) ∨ ∃ vs es body is', b.nodes[0]? = some (.theta vs es body) ∧
      firstOp? vs.length body = some (o, is') ∧
      argIdxs n (is'.map fun i => nthD (vs.map (shiftRef 0)) i (.arg 0)) = some is := by
  rcases hoistTheta_spec 0 b with heq | ⟨vs, es, body, o', is', hat, hf, _, _, heq⟩
  · rw [heq] at h
    exact .inl h
  · rw [heq] at h
    obtain ⟨rfl, hidx⟩ := firstOp?_outer h
    exact .inr ⟨vs, es, body, is', hat, hf, hidx⟩

omit [DecidableEq Eff] in
/-- The first operation of a region after `rotateTheta 0`: the first operation of the region,
or the first operation of the body of the `theta` at node `0`. -/
theorem firstOp?_rotateTheta_zero {n : Nat} {b : Region S} {o : S.Op} {is : List Nat}
    (h : firstOp? n (rotateTheta 0 b) = some (o, is)) :
    firstOp? n b = some (o, is) ∨ ∃ vs es body is', b.nodes[0]? = some (.theta vs es body) ∧
      firstOp? vs.length body = some (o, is') ∧
      argIdxs n (is'.map fun i => nthD (vs.map (shiftRef 0)) i (.arg 0)) = some is := by
  rcases rotateTheta_spec 0 b with heq | ⟨vs, es, body, o', is', hat, hf, _, heq⟩
  · rw [heq] at h
    exact .inl h
  · rw [heq] at h
    obtain ⟨rfl, hidx⟩ := firstOp?_outer h
    exact .inr ⟨vs, es, body, is', hat, hf, hidx⟩

end Runs

end Region

end Sonatina
