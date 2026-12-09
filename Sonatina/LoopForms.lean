import Sonatina.Motion
import Sonatina.Sharing

/-!
# Forms of a loop

`Region.realize` takes a Layer 1 region to a Layer 2 wiring diagram in three steps:

1. a motion of an operation out of a guarded loop (`Region.Motion`), a rewrite of the region;
2. the diagram of the region in the order of its node table (`Region.lowerRegion`), with its
   boxes shared (`WiringDiagram.share`);
3. an unfolding of the loops of the diagram (`Region.Unfolding`). Each loop has its own
   unfolding. A loop is a set of box numbers of the diagram of step 2, and the unfoldings of
   two loops compose (`Unfolding.andThen`): `WiringDiagram.unpeel` and `WiringDiagram.unroll2`
   put the second copy of a loop after the boxes of the diagram, so each box of the diagram
   keeps its number.

A guarded loop is a `gamma` at a node `u` whose first branch starts with a `theta`: the form of
`while (c) { … }`, with the test before the `gamma` and at the end of the `theta` body.

`Region.realize_rel` is the soundness of each choice: a sequential run of the region in table
order, with a result or with a stop, is a run of the diagram. A motion that computes an
operation in a run where the region does not compute it has the condition `Motion.Safe` on the
run.

The loop realizations of Lawrence, "Optimizing compilation with the Value State Dependence
Graph", University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4, are choices of
the motion and the unfolding on two regions.

| region               | motion          | unfolding   | form                                        |
|----------------------|-----------------|-------------|---------------------------------------------|
| `whileLoop1Region`   | `keep`          | `rolled`    | one test for entry and repeat (Fig. 5.8)    |
| `whileLoop1Region`   | `keep`          | `unpeeled`  | the first round outside the loop            |
| `whileLoop1Region`   | `keep`          | `unrolled2` | two rounds for a back edge (Fig. 5.9(b))    |
| `whileLoop1Region`   | `pipelined 1`   | `rolled`    | the body ahead of the test (Fig. 5.9(a))    |
| `whileLoopInvRegion` | `keep`          | `rolled`    | the invariant in the loop (Fig. 5.10(b))    |
| `whileLoopInvRegion` | `hoisted 0 1`   | `rolled`    | the invariant before the test (Fig. 5.10(a)) |
| `whileLoopInvRegion` | `peelGuarded 1` | `rolled`    | the invariant under the test (§5.4.1)       |

The loop of `whileLoop1Region` has each box of its diagram, so the two unfoldings of the table
select each box.

`Motion.Safe` is `True` for `keep` and `peelGuarded`. `whileLoop1_pipelined_safe` and
`whileLoopInv_hoisted_safe` give it for the two other motions of the table from a result of
the moved operation.
-/

set_option autoImplicit false

namespace Sonatina

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-! ### Two regions with a guarded loop -/

/-- The body of the loop of `whileLoop1Region`: `x := body x`, then the test of `x`. -/
def whileLoop1Body (valTy : Ty) (tstOp bodyOp : S.Op) : Region S :=
  .mk [valTy] [] [.op bodyOp [.arg 0] [], .op tstOp [.res 0 0] []] [.res 1 0, .res 0 0] []

/-- The branch of `whileLoop1Region` for a true test: the loop. -/
def whileLoop1Then (valTy : Ty) (tstOp bodyOp : S.Op) : Region S :=
  .mk [valTy] [] [.theta [.arg 0] [] (whileLoop1Body valTy tstOp bodyOp)] [.res 0 0] []

/-- The branch of `whileLoop1Region` for a false test: the value. -/
def whileLoop1Else (valTy : Ty) : Region S :=
  .mk [valTy] [] [] [.arg 0] []

/-- The region of `while (tst x) { x := body x }` with the result `x`. -/
def whileLoop1Region (valTy : Ty) (tstOp bodyOp : S.Op) : Region S :=
  .mk [valTy] []
    [.op tstOp [.arg 0] [],
     .gamma (.res 0 0) [.arg 0] []
       [whileLoop1Then valTy tstOp bodyOp, whileLoop1Else valTy]]
    [.res 1 0] []

/-- The body of the loop of `whileLoopInvRegion`: `c := inv k`, `x := step x c`, then the test
of `x`. The loop keeps `k`. -/
def whileLoopInvBody (valTy : Ty) (tstOp invOp stepOp : S.Op) : Region S :=
  .mk [valTy, valTy] []
    [.op invOp [.arg 1] [], .op stepOp [.arg 0, .res 0 0] [], .op tstOp [.res 1 0] []]
    [.res 2 0, .res 1 0, .arg 1] []

/-- The branch of `whileLoopInvRegion` for a true test: the loop. -/
def whileLoopInvThen (valTy : Ty) (tstOp invOp stepOp : S.Op) : Region S :=
  .mk [valTy, valTy] []
    [.theta [.arg 0, .arg 1] [] (whileLoopInvBody valTy tstOp invOp stepOp)] [.res 0 0] []

/-- The branch of `whileLoopInvRegion` for a false test: the value. -/
def whileLoopInvElse (valTy : Ty) : Region S :=
  .mk [valTy, valTy] [] [] [.arg 0] []

/-- The region of `while (tst x) { x := step x (inv k) }` on `x` and `k` with the result `x`. -/
def whileLoopInvRegion (valTy : Ty) (tstOp invOp stepOp : S.Op) : Region S :=
  .mk [valTy, valTy] []
    [.op tstOp [.arg 0] [],
     .gamma (.res 0 0) [.arg 0, .arg 1] []
       [whileLoopInvThen valTy tstOp invOp stepOp, whileLoopInvElse valTy]]
    [.res 1 0] []

namespace Region

/-! ### The realization of a region -/

/-- A motion of the first operation of the loop body of the guarded loop at node `u`. -/
inductive Motion where
  /-- The region with no change. -/
  | keep
  /-- An operation whose arguments the loop keeps, at the place before the loop in the branch of
  the guard. -/
  | peelGuarded (u : NodeId)
  /-- An operation whose arguments the loop keeps, at the place `w` of the region before the
  guard. -/
  | hoisted (w u : NodeId)
  /-- The operation at the place of the guard and, for the next round, at the end of the loop
  body. -/
  | pipelined (u : NodeId)
  deriving DecidableEq, Repr

/-- The region after a motion. -/
def Motion.apply : Motion → Region S → Region S
  | .keep, r => r
  | .peelGuarded u, r => atBranch u 0 (hoistTheta 0) r
  | .hoisted w u, r => hoistGamma w u (atBranch u 0 (hoistTheta 0) r)
  | .pipelined u, r => hoistGamma u u (atBranch u 0 (rotateTheta 0) r)

/-- An unfolding of the loops of a diagram. A loop is a set `inLoop` of box numbers of the
diagram. -/
inductive Unfolding where
  /-- The diagram with no change. -/
  | rolled
  /-- The first round of the loop `inLoop` outside the loop. -/
  | unpeeled (inLoop : Nat → Bool)
  /-- Two rounds of the loop `inLoop` for each back edge. -/
  | unrolled2 (inLoop : Nat → Bool)
  /-- The unfolding `c₁`, then the unfolding `c₂` of the result. A box of a diagram keeps its
  number in each unfolding of the diagram. -/
  | andThen (c₁ c₂ : Unfolding)

/-- The lowering of a region in the order of its node table. -/
def tableCfg (boolTy : Ty) : LowerCfg S :=
  { boolTy := boolTy, pick := tableOrder }

section Realize

variable [DecidableEq Ty] [DecidableEq S.Op]

/-- The diagram after an unfolding. -/
def Unfolding.apply : Unfolding → WiringDiagram S → WiringDiagram S
  | .rolled, w => w
  | .unpeeled inLoop, w => w.unpeel inLoop
  | .unrolled2 inLoop, w => w.unroll2 inLoop
  | .andThen c₁ c₂, w => c₂.apply (c₁.apply w)

/-- The diagram of a region after the motion `m`, with shared boxes and the unfolding `c`. The
flags have the type `boolTy`, and `fuel` is a bound of the depth of the sub-regions. -/
def realize (boolTy : Ty) (fuel : Nat) (m : Motion) (c : Unfolding) (r : Region S) :
    Option (WiringDiagram S) :=
  match lowerRegion (tableCfg boolTy) fuel [] (m.apply r) with
  | none => none
  | some w => some (c.apply (w.share w.boxes.length))

end Realize

/-! ### Soundness -/

section Soundness

variable {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]

/-- The condition of a motion in the run of a region on `args` from `s`: each operation that
the motion computes in a run where the region does not compute it has a result. -/
def Motion.Safe (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) :
    Motion → Region S → List (Tagged Val) → State Part → Prop
  | .keep, _, _, _ => True
  | .peelGuarded _, _, _, _ => True
  | .hoisted w u, r, args, s => SpecSafe sem asBool w u (atBranch u 0 (hoistTheta 0) r) args s
  | .pipelined u, r, args, s =>
      (∀ b, subAt u 0 r = some b → RotSafe sem 0 b) ∧
        SpecSafe sem asBool u u (atBranch u 0 (rotateTheta 0) r) args s

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

omit [DecidableEq Eff] in
theorem Motion.apply_inVals (m : Motion) (r : Region S) : (m.apply r).inVals = r.inVals := by
  cases m with
  | keep => rfl
  | peelGuarded u => rfl
  | hoisted w u => exact hoistGamma_inVals w u _
  | pipelined u => exact hoistGamma_inVals u u _

/-- A motion keeps the sequential runs of a region in table order. -/
theorem Motion.apply_runs (hlaw : sem.Lawful) (harity : sem.OutArity) (m : Motion)
    {r : Region S} {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} (hsafe : m.Safe sem asBool r args s)
    (h : RunSeq sem asBool tableOrder r args s out) :
    RunSeq sem asBool tableOrder (m.apply r) args s out := by
  obtain ⟨d, h⟩ := h
  refine ⟨d, ?_⟩
  cases m with
  | keep => exact h
  | peelGuarded u =>
    exact atBranch_runs u 0 (fun _ _ _ _ _ _ hb => hoistTheta_runs hlaw harity 0 hb) h
  | hoisted w u =>
    exact hoistGamma_runs hlaw harity w u hsafe
      (atBranch_runs u 0 (fun _ _ _ _ _ _ hb => hoistTheta_runs hlaw harity 0 hb) h)
  | pipelined u =>
    exact hoistGamma_runs hlaw harity u u hsafe.2
      (atBranch_runs u 0
        (fun b hb _ _ _ _ hrun => rotateTheta_runs hlaw harity 0 (hsafe.1 b hb) hrun) h)

variable [DecidableEq Ty] [DecidableEq S.Op]

/-- An unfolding keeps the runs of a diagram. -/
theorem Unfolding.apply_rel (c : Unfolding) (w : WiringDiagram S) :
    w.rel sem asBool ≤ (c.apply w).rel sem asBool := by
  induction c generalizing w with
  | rolled => exact ExitRel.le_refl _
  | unpeeled inLoop => exact WiringDiagram.unpeel_rel inLoop w
  | unrolled2 inLoop => exact WiringDiagram.unroll2_rel inLoop w
  | andThen c₁ c₂ ih₁ ih₂ => exact ExitRel.le_trans (ih₁ w) (ih₂ _)

/-- A sequential run of a region in table order, with a result or with a stop, is a run of each
realization of the region whose motion is safe in the run. -/
theorem realize_rel (hlaw : sem.Lawful) (harity : sem.OutArity) {boolTy : Ty} {fuel : Nat}
    {m : Motion} {c : Unfolding} {r : Region S} {w : WiringDiagram S}
    (h : realize boolTy fuel m c r = some w) {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} (hargs : args.length = r.inVals.length)
    (hsafe : m.Safe sem asBool r args s) (hrun : RunSeq sem asBool tableOrder r args s out) :
    w.rel sem asBool args s (out.map fun res => (0, res.1, res.2)) := by
  unfold realize at h
  cases hl : lowerRegion (tableCfg boolTy) fuel [] (m.apply r) with
  | none =>
    rw [hl] at h
    cases h
  | some w₀ =>
    rw [hl] at h
    injection h with h
    subst h
    obtain ⟨d, hrun'⟩ := m.apply_runs hlaw harity hsafe hrun
    have hlow := ((lowerRegion_spec (sem := sem) (asBool := asBool) harity (tableCfg boolTy)
      fuel d) [] (m.apply r) w₀ hl).2 [] args s out rfl
      (by rw [m.apply_inVals]; exact hargs) hrun'
    exact c.apply_rel _ _ _ _ (WiringDiagram.share_rel _ _ _ _ _ hlow)

end Soundness

/-! ### The motions of the two regions -/

section Canonical

variable {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
  {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}

/-- The pipelined form of `whileLoop1Region` is safe when the body operation has a result on
each value. -/
theorem whileLoop1_pipelined_safe {valTy : Ty} {tstOp bodyOp : S.Op}
    {args : List (Tagged Val)} {s : State Part} (hargs : args.length = 1)
    (hbody : ∀ (av : List (Tagged Val)) (s : State Part), av.length = 1 →
      ∃ y, sem.stepGlobal bodyOp av s = some (y, s)) :
    (Motion.pipelined 1).Safe sem asBool (whileLoop1Region valTy tstOp bodyOp) args s := by
  have hop : ∀ {o : S.Op} {is : List Nat},
      firstOp? 1 (whileLoop1Body valTy tstOp bodyOp) = some (o, is) → bodyOp = o ∧ [0] = is := by
    intro o is hf
    obtain ⟨as, es₀, rest, hbn, _, hidx⟩ := firstOp?_spec hf
    have hbn' : Node.op bodyOp [.arg 0] [] :: [Node.op tstOp [.res 0 0] []] =
        Node.op o as es₀ :: rest := hbn
    injection hbn' with hnode _
    injection hnode with ho has _
    subst ho
    subst has
    have hidx' : some [0] = some is := hidx
    injection hidx' with hidx'
    exact ⟨rfl, hidx'⟩
  refine ⟨?_, ?_⟩
  · intro b hb vs es body o is hat hf av s' hlen
    have hb' : some (whileLoop1Then valTy tstOp bodyOp) = some b := hb
    injection hb' with hb'
    subst hb'
    have hat' : some (Node.theta [.arg 0] [] (whileLoop1Body valTy tstOp bodyOp)) =
        some (Node.theta vs es body) := hat
    injection hat' with hat'
    injection hat' with hvs _ hbody'
    subst hvs
    subst hbody'
    obtain ⟨rfl, rfl⟩ := hop hf
    exact hbody av s' hlen
  · intro o newArgs hsp d envA sA hpre
    obtain ⟨c, vs, es, bT, bF, is, hat, hf, rfl⟩ := specOp?_spec hsp
    have hat' : some (Node.gamma (.res 0 0) [.arg 0] []
        [rotateTheta 0 (whileLoop1Then valTy tstOp bodyOp), whileLoop1Else valTy]) =
        some (Node.gamma c vs es [bT, bF]) := hat
    injection hat' with hat'
    injection hat' with _ hvs _ hbrs
    subst hvs
    injection hbrs with hbT _
    subst hbT
    rcases firstOp?_rotateTheta_zero hf with h0 | ⟨vs', es', body, is', hat₂, hf', hidx⟩
    · have h0' : (none : Option (S.Op × List Nat)) = some (o, is) := h0
      cases h0'
    · have hat₂' : some (Node.theta [.arg 0] [] (whileLoop1Body valTy tstOp bodyOp)) =
          some (Node.theta vs' es' body) := hat₂
      injection hat₂' with hat₂'
      injection hat₂' with hvs' _ hbody'
      subst hvs'
      subst hbody'
      obtain ⟨rfl, rfl⟩ := hop hf'
      have hidx' : some [0] = some is := hidx
      injection hidx' with hidx'
      subst hidx'
      have hpre' : NodesRun sem asBool (RunSeqAt sem asBool tableOrder d)
          (atBranch 1 0 (rotateTheta 0) (whileLoop1Region valTy tstOp bodyOp)) [0]
          (Env.ofArgs args) s (.ok (envA, sA)) := hpre
      cases hpre' with
      | cons hn hrun hrest =>
        cases hrest
        obtain ⟨a, ha⟩ : ∃ a, args[0]? = some a :=
          ⟨args[0]'(by rw [hargs]; exact Nat.zero_lt_one), List.getElem?_eq_getElem _⟩
        obtain ⟨y, hy⟩ := hbody [a] sA rfl
        exact ⟨[a], y, mapM_cons_some.mpr ⟨a, [], (Env.ofArgs_arg args 0).trans ha, rfl, rfl⟩,
          hy⟩

/-- The hoisted form of `whileLoopInvRegion` is safe in a run where the invariant operation
has a result on the second argument. -/
theorem whileLoopInv_hoisted_safe {valTy : Ty} {tstOp invOp stepOp : S.Op}
    {args : List (Tagged Val)} {s : State Part} (hargs : args.length = 2)
    (hinv : ∀ k, args[1]? = some k → ∃ y, sem.stepGlobal invOp [k] s = some (y, s)) :
    (Motion.hoisted 0 1).Safe sem asBool (whileLoopInvRegion valTy tstOp invOp stepOp) args s := by
  intro o newArgs hsp d envA sA hpre
  have hpre' : NodesRun sem asBool (RunSeqAt sem asBool tableOrder d)
      (atBranch 1 0 (hoistTheta 0) (whileLoopInvRegion valTy tstOp invOp stepOp)) []
      (Env.ofArgs args) s (.ok (envA, sA)) := hpre
  cases hpre'
  obtain ⟨c, vs, es, bT, bF, is, hat, hf, rfl⟩ := specOp?_spec hsp
  have hat' : some (Node.gamma (.res 0 0) [.arg 0, .arg 1] []
      [hoistTheta 0 (whileLoopInvThen valTy tstOp invOp stepOp), whileLoopInvElse valTy]) =
      some (Node.gamma c vs es [bT, bF]) := hat
  injection hat' with hat'
  injection hat' with _ hvs _ hbrs
  subst hvs
  injection hbrs with hbT _
  subst hbT
  rcases firstOp?_hoistTheta_zero hf with h0 | ⟨vs', es', body, is', hat₂, hf', hidx⟩
  · have h0' : (none : Option (S.Op × List Nat)) = some (o, is) := h0
    cases h0'
  · have hat₂' : some (Node.theta [.arg 0, .arg 1] []
        (whileLoopInvBody valTy tstOp invOp stepOp)) = some (Node.theta vs' es' body) := hat₂
    injection hat₂' with hat₂'
    injection hat₂' with hvs' _ hbody'
    subst hvs'
    subst hbody'
    obtain ⟨as, es₀, rest, hbn, _, hidx₀⟩ := firstOp?_spec hf'
    have hbn' : Node.op invOp [.arg 1] [] ::
        [Node.op stepOp [.arg 0, .res 0 0] [], Node.op tstOp [.res 1 0] []] =
        Node.op o as es₀ :: rest := hbn
    injection hbn' with hnode _
    injection hnode with ho has _
    subst ho
    subst has
    have hidx₀' : some [1] = some is' := hidx₀
    injection hidx₀' with hidx₀'
    subst hidx₀'
    have hidx' : some [1] = some is := hidx
    injection hidx' with hidx'
    subst hidx'
    obtain ⟨k, hk⟩ : ∃ k, args[1]? = some k :=
      ⟨args[1]'(by rw [hargs]; exact Nat.one_lt_two), List.getElem?_eq_getElem _⟩
    obtain ⟨y, hy⟩ := hinv k hk
    exact ⟨[k], y, mapM_cons_some.mpr ⟨k, [], (Env.ofArgs_arg args 1).trans hk, rfl, rfl⟩, hy⟩

end Canonical

end Region

end Sonatina
