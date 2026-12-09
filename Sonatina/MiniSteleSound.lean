import Sonatina.MiniSteleCompile
import Sonatina.Motion

/-!
# The soundness of the compilation of MiniStele

`compile_sound` is the simulation of the big-step semantics of MiniStele by the sequential runs
of the compiled region in the order of its table:

- a statement with a result gives a run of the region with the local variables and the storage
  of the result;
- a statement that reverts gives a run of the region that stops.

The state of a run is the storage (`stateOf`), and the arguments and the output values of the
region are the local variables as words. The theorem has no condition on the statement.
-/

set_option autoImplicit false

namespace Sonatina.MiniStele

open Sonatina.Region

/-- The total state of a storage. -/
def stateOf (σ : Store) : State EvmPart
  | .slot k => σ.slot k
  | .array base len => σ.arr base len
  | .exit => ()

/-- The outcome of a result of a statement: a revert is a stop of the run. -/
def outcomeOf : Option (List Nat × Store) → Outcome (List (Tagged EvmVal) × State EvmPart)
  | some (env, σ) => .ok (env.map word, stateOf σ)
  | none => .stop

/-- The outcome of a value of an expression in the state `s`. -/
def valueOutcome (s : State EvmPart) : Option Nat → Outcome (List (Tagged EvmVal) × State EvmPart)
  | some x => .ok ([word x], s)
  | none => .stop

/-- The value of the operation of an operator at a pair of words. -/
def SBinOp.val : SBinOp → Nat → Nat → Nat
  | .add, a, b => wrap256 (a + b)
  | .sub, a, b => wrap256 (a + wordMod - b)
  | .mul, a, b => wrap256 (a * b)
  | .div, a, b => a / b
  | .mod, a, b => if b = 0 then 0 else a % b
  | .eq, a, b => if a = b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0
  | .gt, a, b => if b < a then 1 else 0

/-! ### States -/

theorem set_self (s : State EvmPart) (e : EvmEff) : s.set e (s e) = s := by
  funext e'
  by_cases h : e' = e
  · subst h
    exact State.set_same s e' (s e')
  · exact State.set_other s h (s e)

theorem set_exit (s : State EvmPart) : s.set EvmEff.exit () = s := set_self s EvmEff.exit

theorem stateOf_setSlot (σ : Store) (k v : Nat) :
    (stateOf σ).set (EvmEff.slot k) v = stateOf (σ.setSlot k v) := by
  funext e
  by_cases h : e = EvmEff.slot k
  · subst h
    rw [State.set_same]
    show v = if k = k then v else σ.slot k
    rw [if_pos rfl]
  · rw [State.set_other _ h]
    cases e with
    | slot j =>
      show σ.slot j = if j = k then v else σ.slot j
      rw [if_neg fun hj => h (congrArg EvmEff.slot hj)]
    | array _ _ => rfl
    | exit => rfl

theorem stateOf_setArr (σ : Store) (base len i v : Nat) :
    (stateOf σ).set (EvmEff.array base len) (setIndex (σ.arr base len) i v) =
      stateOf (σ.setArr base len i v) := by
  funext e
  by_cases h : e = EvmEff.array base len
  · subst h
    rw [State.set_same]
    show setIndex (σ.arr base len) i v =
      if base = base ∧ len = len then fun j => if j = i then v else σ.arr base len j
      else σ.arr base len
    rw [if_pos ⟨rfl, rfl⟩]
    rfl
  · rw [State.set_other _ h]
    cases e with
    | slot _ => rfl
    | array b n =>
      show σ.arr b n =
        if b = base ∧ n = len then fun j => if j = i then v else σ.arr base len j
        else σ.arr b n
      rw [if_neg fun hb => h (by rw [hb.1, hb.2])]
    | exit => rfl

/-! ### The steps of the operations -/

section Steps

variable {cv : Nat}

theorem stepGlobal_of_eval {o : EvmOp} {args : List (Tagged EvmVal)} {s : State EvmPart}
    {outs : List (Tagged EvmVal)} {fp' : Footprint EvmPart}
    (he : (evmOpSem cv).eval o args (readFootprint s (evmSig.effects o)) = some (outs, fp')) :
    (evmOpSem cv).stepGlobal o args s = some (outs, applyFootprint s fp') := by
  unfold OpSem.stepGlobal
  rw [he]

theorem stepOutcome_stop {o : EvmOp} {args : List (Tagged EvmVal)} {s : State EvmPart}
    (he : (evmOpSem cv).eval o args (readFootprint s (evmSig.effects o)) = none)
    (hs : (evmOpSem cv).stopsOn o args (readFootprint s (evmSig.effects o)) = true) :
    (evmOpSem cv).stepOutcome o args s = .stop := by
  unfold OpSem.stepOutcome OpSem.outcome
  rw [he, hs]

theorem step_const (n : Nat) (s : State EvmPart) :
    (evmOpSem cv).stepGlobal (EvmOp.const n) [] s = some ([word (wrap256 n)], s) := rfl

theorem step_callvalue (s : State EvmPart) :
    (evmOpSem cv).stepGlobal EvmOp.callvalue [] s = some ([word (wrap256 cv)], s) := rfl

theorem step_bin (op : SBinOp) (a b : Nat) (s : State EvmPart) :
    (evmOpSem cv).stepGlobal op.op [word a, word b] s = some ([word (op.val a b)], s) := by
  cases op <;> rfl

theorem step_sload (k : Nat) (s : State EvmPart) :
    (evmOpSem cv).stepGlobal (EvmOp.sload k) [] s = some ([word (s (EvmEff.slot k))], s) := by
  rw [stepGlobal_of_eval (outs := [word (s (EvmEff.slot k))])
    (fp' := [⟨EvmEff.slot k, s (EvmEff.slot k)⟩]) rfl]
  show some (_, s.set (EvmEff.slot k) (s (EvmEff.slot k))) = _
  rw [set_self]

theorem step_sstore (k v : Nat) (σ : Store) :
    (evmOpSem cv).stepGlobal (EvmOp.sstore k) [word v] (stateOf σ) =
      some ([], stateOf (σ.setSlot k v)) := by
  rw [stepGlobal_of_eval (outs := []) (fp' := [⟨EvmEff.slot k, v⟩]) rfl]
  show some (_, (stateOf σ).set (EvmEff.slot k) v) = _
  rw [stateOf_setSlot]

theorem step_assert {c : Nat} (hc : c ≠ 0) (s : State EvmPart) :
    (evmOpSem cv).stepGlobal EvmOp.assertNonZero [word c] s = some ([], s) := by
  have he : (evmOpSem cv).eval EvmOp.assertNonZero [word c]
      (readFootprint s (evmSig.effects EvmOp.assertNonZero)) =
      some ([], [⟨EvmEff.exit, ()⟩]) := by
    show (if c = 0 then none
      else some (([], [⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)) = _
    rw [if_neg hc]
  rw [stepGlobal_of_eval he]
  show some (_, s.set EvmEff.exit ()) = _
  rw [set_exit]

theorem step_assert_stop (s : State EvmPart) :
    (evmOpSem cv).stepOutcome EvmOp.assertNonZero [word 0] s = .stop := rfl

theorem step_aload {base len i : Nat} (hi : i < len) (s : State EvmPart) :
    (evmOpSem cv).stepGlobal (EvmOp.aload base len) [word i] s =
      some ([word (s (EvmEff.array base len) i)], s) := by
  have he : (evmOpSem cv).eval (EvmOp.aload base len) [word i]
      (readFootprint s (evmSig.effects (EvmOp.aload base len))) =
      some ([word (s (EvmEff.array base len) i)],
        [⟨EvmEff.array base len, s (EvmEff.array base len)⟩, ⟨EvmEff.exit, ()⟩]) := by
    show (if i < len then
        some (([word (s (EvmEff.array base len) i)],
          [⟨EvmEff.array base len, s (EvmEff.array base len)⟩, ⟨EvmEff.exit, ()⟩]) :
          List (Tagged EvmVal) × Footprint EvmPart)
      else none) = _
    rw [if_pos hi]
  rw [stepGlobal_of_eval he]
  show some (_, (s.set (EvmEff.array base len) (s (EvmEff.array base len))).set
    EvmEff.exit ()) = _
  rw [set_exit, set_self]

theorem step_aload_stop {base len i : Nat} (hi : ¬ i < len) (s : State EvmPart) :
    (evmOpSem cv).stepOutcome (EvmOp.aload base len) [word i] s = .stop := by
  refine stepOutcome_stop ?_ ?_
  · show (if i < len then
        some (([word (s (EvmEff.array base len) i)],
          [⟨EvmEff.array base len, s (EvmEff.array base len)⟩, ⟨EvmEff.exit, ()⟩]) :
          List (Tagged EvmVal) × Footprint EvmPart)
      else none) = _
    rw [if_neg hi]
  · show decide (len ≤ i) = true
    exact decide_eq_true (Nat.le_of_not_lt hi)

theorem step_astore {base len i : Nat} (hi : i < len) (v : Nat) (σ : Store) :
    (evmOpSem cv).stepGlobal (EvmOp.astore base len) [word i, word v] (stateOf σ) =
      some ([], stateOf (σ.setArr base len i v)) := by
  have he : (evmOpSem cv).eval (EvmOp.astore base len) [word i, word v]
      (readFootprint (stateOf σ) (evmSig.effects (EvmOp.astore base len))) =
      some ([], [⟨EvmEff.array base len, setIndex (σ.arr base len) i v⟩,
        ⟨EvmEff.exit, ()⟩]) := by
    show (if i < len then
        some (([], [⟨EvmEff.array base len, setIndex (σ.arr base len) i v⟩,
          ⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)
      else none) = _
    rw [if_pos hi]
  rw [stepGlobal_of_eval he]
  show some (_, ((stateOf σ).set (EvmEff.array base len)
    (setIndex (σ.arr base len) i v)).set EvmEff.exit ()) = _
  rw [set_exit, stateOf_setArr]

theorem step_astore_stop {base len i : Nat} (hi : ¬ i < len) (v : Nat) (s : State EvmPart) :
    (evmOpSem cv).stepOutcome (EvmOp.astore base len) [word i, word v] s = .stop := by
  refine stepOutcome_stop ?_ ?_
  · show (if i < len then
        some (([], [⟨EvmEff.array base len, setIndex (s (EvmEff.array base len)) i v⟩,
          ⟨EvmEff.exit, ()⟩]) : List (Tagged EvmVal) × Footprint EvmPart)
      else none) = _
    rw [if_neg hi]
  · show decide (len ≤ i) = true
    exact decide_eq_true (Nat.le_of_not_lt hi)

end Steps

/-! ### The values of the syntax -/

theorem evalSBinOp_total {op : SBinOp} (h : op.isTotal = true) (a b : Nat) :
    evalSBinOp op a b = some (op.val a b) := by
  cases op <;> first | rfl | cases h

theorem evalSBinOp_nonzero {op : SBinOp} (h : op.isTotal = false) (a : Nat) {b : Nat}
    (hb : b ≠ 0) : evalSBinOp op a b = some (op.val a b) := by
  cases op with
  | div =>
    show (if b = 0 then none else some (a / b)) = _
    rw [if_neg hb]
    rfl
  | mod =>
    show (if b = 0 then none else some (a % b)) = some (if b = 0 then 0 else a % b)
    rw [if_neg hb, if_neg hb]
  | _ => cases h

theorem evalSBinOp_zero {op : SBinOp} (h : op.isTotal = false) (a : Nat) :
    evalSBinOp op a 0 = none := by
  cases op <;> first | rfl | cases h

section Eval

variable {cv : Nat} {σ : Store} {env : List Nat}

theorem evalSExpr_bin_left {op : SBinOp} {l r : SExpr} (hl : evalSExpr cv σ env l = none) :
    evalSExpr cv σ env (.bin op l r) = none := by
  simp only [evalSExpr, hl]

theorem evalSExpr_bin_right {op : SBinOp} {l r : SExpr} {a : Nat}
    (hl : evalSExpr cv σ env l = some a) (hr : evalSExpr cv σ env r = none) :
    evalSExpr cv σ env (.bin op l r) = none := by
  simp only [evalSExpr, hl, hr]

theorem evalSExpr_bin {op : SBinOp} {l r : SExpr} {a b : Nat}
    (hl : evalSExpr cv σ env l = some a) (hr : evalSExpr cv σ env r = some b) :
    evalSExpr cv σ env (.bin op l r) = evalSBinOp op a b := by
  simp only [evalSExpr, hl, hr]

theorem evalSExpr_ite_cond {c t f : SExpr} (hc : evalSExpr cv σ env c = none) :
    evalSExpr cv σ env (.ite c t f) = none := by
  simp only [evalSExpr, hc]

theorem evalSExpr_ite {c t f : SExpr} {x : Nat} (hc : evalSExpr cv σ env c = some x) :
    evalSExpr cv σ env (.ite c t f) =
      if x = 0 then evalSExpr cv σ env f else evalSExpr cv σ env t := by
  simp only [evalSExpr, hc]

theorem evalSExpr_aload_idx {base len : Nat} {idx : SExpr}
    (hi : evalSExpr cv σ env idx = none) : evalSExpr cv σ env (.aload base len idx) = none := by
  simp only [evalSExpr, hi]

theorem evalSExpr_aload {base len : Nat} {idx : SExpr} {i : Nat}
    (hi : evalSExpr cv σ env idx = some i) :
    evalSExpr cv σ env (.aload base len idx) =
      if i < len then some (σ.arr base len i) else none := by
  simp only [evalSExpr, hi]

/-- An expression that reads no token has a value. -/
theorem isPure_total : ∀ e : SExpr, e.isPure = true → ∃ x, evalSExpr cv σ env e = some x
  | .lit _, _ => ⟨_, rfl⟩
  | .var _, _ => ⟨_, rfl⟩
  | .bin op l r, h => by
    have h' : (op.isTotal && l.isPure && r.isPure) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨ho, hl⟩, hr⟩ := h'
    obtain ⟨a, ha⟩ := isPure_total l hl
    obtain ⟨b, hb⟩ := isPure_total r hr
    exact ⟨op.val a b, (evalSExpr_bin ha hb).trans (evalSBinOp_total ho a b)⟩
  | .ite c t f, h => by
    have h' : (c.isPure && t.isPure && f.isPure) = true := h
    simp only [Bool.and_eq_true] at h'
    obtain ⟨⟨hc, ht⟩, hf⟩ := h'
    obtain ⟨x, hx⟩ := isPure_total c hc
    obtain ⟨tx, htx⟩ := isPure_total t ht
    obtain ⟨fx, hfx⟩ := isPure_total f hf
    refine ⟨if x = 0 then fx else tx, ?_⟩
    rw [evalSExpr_ite hx]
    by_cases hx0 : x = 0
    · rw [if_pos hx0, if_pos hx0, hfx]
    · rw [if_neg hx0, if_neg hx0, htx]
  | .callvalue, _ => ⟨_, rfl⟩
  | .sload _, h => by cases h
  | .aload _ _ _, h => by cases h

end Eval

/-! ### Environments -/

/-- A reference to an argument or to an output of a node below `k`. -/
def Below (k : Nat) : ValRef → Prop
  | .arg _ => True
  | .res u _ => u < k

theorem Below.mono {k k' : Nat} (h : k ≤ k') : ∀ {ref : ValRef}, Below k ref → Below k' ref
  | .arg _, _ => trivial
  | .res _ _, hu => Nat.lt_of_lt_of_le hu h

/-- Two environments with the same values at the references below `k`. -/
def Agree (k : Nat) (ρ ρ' : Env EvmVal) : Prop := ∀ ref, Below k ref → ρ' ref = ρ ref

theorem Agree.refl (k : Nat) (ρ : Env EvmVal) : Agree k ρ ρ := fun _ _ => rfl

theorem Agree.trans {k k' : Nat} {ρ ρ' ρ'' : Env EvmVal} (hk : k ≤ k') (h₁ : Agree k ρ ρ')
    (h₂ : Agree k' ρ' ρ'') : Agree k ρ ρ'' :=
  fun ref href => (h₂ ref (href.mono hk)).trans (h₁ ref href)

theorem agree_bind (ρ : Env EvmVal) (u : NodeId) (outs : List (Tagged EvmVal)) :
    Agree u ρ (ρ.bind u outs)
  | .arg _, _ => rfl
  | .res u' p, hu => by
    have hu' : u' < u := hu
    rw [Env.bind_res, if_neg (Nat.ne_of_lt hu')]

/-- The references `vars` are below `k`, and they hold the local variables `env` in `ρ`. -/
def Vars (k : Nat) (ρ : Env EvmVal) : List ValRef → List Nat → Prop
  | [], [] => True
  | ref :: vars, x :: env => (Below k ref ∧ ρ ref = some (word x)) ∧ Vars k ρ vars env
  | [], _ :: _ => False
  | _ :: _, [] => False

namespace Vars

variable {k : Nat} {ρ : Env EvmVal}

theorem mono {k' : Nat} {ρ' : Env EvmVal} (hk : k ≤ k') (ha : Agree k ρ ρ') :
    ∀ {vars : List ValRef} {env : List Nat}, Vars k ρ vars env → Vars k' ρ' vars env
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨⟨h.1.1.mono hk, (ha _ h.1.1).trans h.1.2⟩, mono hk ha h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem length : ∀ {vars : List ValRef} {env : List Nat}, Vars k ρ vars env →
    vars.length = env.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg Nat.succ (length h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem mapM : ∀ {vars : List ValRef} {env : List Nat}, Vars k ρ vars env →
    vars.mapM ρ = some (env.map word)
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => mapM_cons_some.mpr ⟨_, _, h.1.2, mapM h.2, rfl⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem lookup : ∀ {vars : List ValRef} {env : List Nat}, Vars k ρ vars env →
    ∀ {v : Nat} {ref : ValRef}, nth? vars v = some ref →
      Below k ref ∧ ρ ref = some (word (lookup env v))
  | [], [], _, _, _, hv => by cases hv
  | _ :: _, _ :: _, h, 0, _, hv => by
    cases hv
    exact h.1
  | _ :: _, _ :: _, h, _ + 1, _, hv => lookup h.2 hv
  | [], _ :: _, h, _, _, _ => h.elim
  | _ :: _, [], h, _, _, _ => h.elim

theorem lookup_none : ∀ {vars : List ValRef} {env : List Nat}, Vars k ρ vars env →
    ∀ {v : Nat}, nth? vars v = none → MiniStele.lookup env v = 0
  | [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _, 0, hv => by cases hv
  | _ :: _, _ :: _, h, _ + 1, hv => lookup_none h.2 hv
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem update {ref : ValRef} {x : Nat} (hb : Below k ref) (hx : ρ ref = some (word x)) :
    ∀ {vars : List ValRef} {env : List Nat}, Vars k ρ vars env →
      ∀ v : Nat, Vars k ρ (MiniStele.update vars v ref) (MiniStele.update env v x)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, 0 => ⟨⟨hb, hx⟩, h.2⟩
  | _ :: _, _ :: _, h, v + 1 => ⟨h.1, update hb hx h.2 v⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem of_mapM : ∀ {vars : List ValRef} {env : List Nat},
    vars.mapM ρ = some (env.map word) → (∀ ref ∈ vars, Below k ref) → Vars k ρ vars env
  | [], [], _, _ => trivial
  | [], _ :: _, h, _ => by cases h
  | ref :: vars, env, h, hb => by
    obtain ⟨y, ys, hy, hys, heq⟩ := mapM_cons_some.mp h
    cases env with
    | nil => cases heq
    | cons x env =>
      injection heq with h₁ h₂
      subst h₁
      subst h₂
      exact ⟨⟨hb ref (List.mem_cons_self ..), hy⟩,
        of_mapM hys fun r hr => hb r (List.mem_cons_of_mem _ hr)⟩

end Vars

/-- The arguments of a region hold the local variables at its entry. -/
theorem vars_args (env : List Nat) :
    Vars 0 (Env.ofArgs (env.map word)) (argRefs env.length) env :=
  Vars.of_mapM (mapM_ofArgs (by rw [List.length_map, List.length_replicate])) fun ref href => by
    obtain ⟨i, rfl⟩ := mem_argsFrom_refs href
    trivial

/-- The outputs of node `u` hold the local variables after the node binds them. -/
theorem vars_res (ρ : Env EvmVal) (u : NodeId) (env : List Nat) :
    Vars (u + 1) (ρ.bind u (env.map word)) (resRefs u env.length) env :=
  Vars.of_mapM (mapM_ofOuts ρ u (by rw [List.length_map, List.length_replicate]))
    fun ref href => by
      obtain ⟨q, rfl⟩ := mem_resFrom_refs href
      exact Nat.lt_succ_self u

theorem asBool_word (x : Nat) : evmAsBool (word x) = some (x != 0) := rfl

theorem asBool_ne {x : Nat} (h : x ≠ 0) : evmAsBool (word x) = some true := by
  rw [asBool_word]
  simp [h]

theorem mapM_one {ρ : Env EvmVal} {x : ValRef} {a : Tagged EvmVal} (hx : ρ x = some a) :
    [x].mapM ρ = some [a] :=
  mapM_cons_some.mpr ⟨_, _, hx, rfl, rfl⟩

theorem mapM_two {ρ : Env EvmVal} {x y : ValRef} {a c : Tagged EvmVal} (hx : ρ x = some a)
    (hy : ρ y = some c) : [x, y].mapM ρ = some [a, c] :=
  mapM_cons_some.mpr ⟨_, _, hx, mapM_one hy, rfl⟩

/-! ### Segments of a table -/

/-- The runs of the sub-regions: the sequential runs in the order of the tables. -/
abbrev Sub (cv : Nat) : Region evmSig → StepRel EvmVal EvmPart :=
  RunSeq (evmOpSem cv) evmAsBool tableOrder

/-- The run of the nodes `lo`, …, `hi - 1` of a region in order. -/
def Seg (cv : Nat) (r : Region evmSig) (lo hi : Nat) (ρ : Env EvmVal) (s : State EvmPart)
    (o : Outcome (Env EvmVal × State EvmPart)) : Prop :=
  NodesRun (evmOpSem cv) evmAsBool (Sub cv) r (List.range' lo (hi - lo)) ρ s o

section Segments

variable {cv : Nat} {r : Region evmSig}

theorem range'_split {lo mid hi : Nat} (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    List.range' lo (hi - lo) = List.range' lo (mid - lo) ++ List.range' mid (hi - mid) := by
  have hsum : hi - lo = (mid - lo) + (hi - mid) := by omega
  have hmid : lo + (mid - lo) = mid := by omega
  rw [hsum, ← List.range'_append_1, hmid]

theorem Seg.nil {k : Nat} {ρ : Env EvmVal} {s : State EvmPart} : Seg cv r k k ρ s (.ok (ρ, s)) := by
  unfold Seg
  rw [Nat.sub_self]
  exact .nil

theorem Seg.append {lo mid hi : Nat} {ρ ρ₁ : Env EvmVal} {s s₁ : State EvmPart}
    {o : Outcome (Env EvmVal × State EvmPart)} (h₁ : lo ≤ mid) (h₂ : mid ≤ hi)
    (ha : Seg cv r lo mid ρ s (.ok (ρ₁, s₁))) (hb : Seg cv r mid hi ρ₁ s₁ o) :
    Seg cv r lo hi ρ s o := by
  unfold Seg
  rw [range'_split h₁ h₂]
  exact NodesRun.append ha hb

theorem Seg.stop {lo mid hi : Nat} {ρ : Env EvmVal} {s : State EvmPart} (h₁ : lo ≤ mid)
    (h₂ : mid ≤ hi) (ha : Seg cv r lo mid ρ s .stop) : Seg cv r lo hi ρ s .stop := by
  unfold Seg
  rw [range'_split h₁ h₂]
  exact NodesRun.stop_append _ ha

theorem Seg.node {u : NodeId} {n : Node evmSig} {ρ : Env EvmVal} {s s' : State EvmPart}
    {outs : List (Tagged EvmVal)} (hn : r.nodes[u]? = some n)
    (h : NodeRun (evmOpSem cv) evmAsBool (Sub cv) ρ n s (.ok (outs, s'))) :
    Seg cv r u (u + 1) ρ s (.ok (ρ.bind u outs, s')) := by
  unfold Seg
  rw [Nat.add_sub_cancel_left]
  exact .cons hn h .nil

theorem Seg.node_stop {u : NodeId} {n : Node evmSig} {ρ : Env EvmVal} {s : State EvmPart}
    (hn : r.nodes[u]? = some n) (h : NodeRun (evmOpSem cv) evmAsBool (Sub cv) ρ n s .stop) :
    Seg cv r u (u + 1) ρ s .stop := by
  unfold Seg
  rw [Nat.add_sub_cancel_left]
  exact .stop hn h

/-- The run of all the nodes of a region is its run in the order of the table. -/
theorem seg_table {ρ : Env EvmVal} {s : State EvmPart}
    {o : Outcome (Env EvmVal × State EvmPart)} (h : Seg cv r 0 r.nodes.length ρ s o) :
    NodesRun (evmOpSem cv) evmAsBool (Sub cv) r (tableOrder r) ρ s o := by
  unfold Seg at h
  rw [Nat.sub_zero, ← List.range_eq_range'] at h
  exact h

theorem getElem?_of_prefix {α : Type} {xs ys : List α} {x : α} (h : xs ++ [x] <+: ys) :
    ys[xs.length]? = some x := by
  obtain ⟨t, rfl⟩ := h
  simp

end Segments

/-! ### The nodes of a builder -/

section Nodes

variable {cv : Nat} {r : Region evmSig}

theorem emit_length (b : Builder) (es : List EvmEff)
    (node : List (EvmEff × EffRef EvmEff) → Node evmSig) :
    (b.emit es node).nodes.length = b.nodes.length + 1 := by
  show (b.nodes ++ [_]).length = _
  rw [List.length_append]
  rfl

theorem emit_prefix (b : Builder) (es : List EvmEff)
    (node : List (EvmEff × EffRef EvmEff) → Node evmSig) : b.nodes <+: (b.emit es node).nodes :=
  List.prefix_append _ _

theorem emit_ok {b : Builder} {es : List EvmEff}
    {node : List (EvmEff × EffRef EvmEff) → Node evmSig} {ρ : Env EvmVal} {s s' : State EvmPart}
    {outs : List (Tagged EvmVal)} (hr : (b.emit es node).nodes <+: r.nodes)
    (h : NodeRun (evmOpSem cv) evmAsBool (Sub cv) ρ
      (node (es.map fun e => (e, effRef b.effs e))) s (.ok (outs, s'))) :
    Seg cv r b.nodes.length (b.emit es node).nodes.length ρ s
      (.ok (ρ.bind b.nodes.length outs, s')) := by
  rw [emit_length]
  exact Seg.node (getElem?_of_prefix hr) h

theorem emit_stop {b : Builder} {es : List EvmEff}
    {node : List (EvmEff × EffRef EvmEff) → Node evmSig} {ρ : Env EvmVal} {s : State EvmPart}
    (hr : (b.emit es node).nodes <+: r.nodes)
    (h : NodeRun (evmOpSem cv) evmAsBool (Sub cv) ρ
      (node (es.map fun e => (e, effRef b.effs e))) s .stop) :
    Seg cv r b.nodes.length (b.emit es node).nodes.length ρ s .stop := by
  rw [emit_length]
  exact Seg.node_stop (getElem?_of_prefix hr) h

theorem op_prefix (b : Builder) (o : EvmOp) (vs : List ValRef) : b.nodes <+: (b.op o vs).nodes :=
  emit_prefix ..

theorem op_ok {b : Builder} {o : EvmOp} {vs : List ValRef} {ρ : Env EvmVal}
    {args outs : List (Tagged EvmVal)} {s s' : State EvmPart}
    (hr : (b.op o vs).nodes <+: r.nodes) (ha : vs.mapM ρ = some args)
    (hs : (evmOpSem cv).stepGlobal o args s = some (outs, s')) :
    Seg cv r b.nodes.length (b.op o vs).nodes.length ρ s
      (.ok (ρ.bind b.nodes.length outs, s')) :=
  emit_ok hr (.op ha hs)

theorem op_stop {b : Builder} {o : EvmOp} {vs : List ValRef} {ρ : Env EvmVal}
    {args : List (Tagged EvmVal)} {s : State EvmPart} (hr : (b.op o vs).nodes <+: r.nodes)
    (ha : vs.mapM ρ = some args) (hs : (evmOpSem cv).stepOutcome o args s = .stop) :
    Seg cv r b.nodes.length (b.op o vs).nodes.length ρ s .stop :=
  emit_stop hr (.opStop ha hs)

/-- The nodes from `b` to `p.1` run in the state `s` and keep it, and the reference `p.2` has
the value `x` after them. -/
def ExprOk (cv : Nat) (r : Region evmSig) (b : Builder) (p : Builder × ValRef)
    (ρ : Env EvmVal) (s : State EvmPart) (x : Nat) : Prop :=
  ∃ ρ', Seg cv r b.nodes.length p.1.nodes.length ρ s (.ok (ρ', s)) ∧
    Agree b.nodes.length ρ ρ' ∧ Below p.1.nodes.length p.2 ∧ ρ' p.2 = some (word x)

/-- The run of the nodes of an expression from `b` to `p.1`: the reference `p.2` has the value
of the expression, or the run stops when the expression reverts. -/
def ExprRun (cv : Nat) (r : Region evmSig) (b : Builder) (p : Builder × ValRef)
    (ρ : Env EvmVal) (s : State EvmPart) : Option Nat → Prop
  | some x => ExprOk cv r b p ρ s x
  | none => Seg cv r b.nodes.length p.1.nodes.length ρ s .stop

theorem ExprRun.after {b b₁ : Builder} {p : Builder × ValRef} {ρ ρ₁ : Env EvmVal}
    {s : State EvmPart} {res : Option Nat} (h₁ : b.nodes.length ≤ b₁.nodes.length)
    (h₂ : b₁.nodes.length ≤ p.1.nodes.length)
    (hseg : Seg cv r b.nodes.length b₁.nodes.length ρ s (.ok (ρ₁, s)))
    (hag : Agree b.nodes.length ρ ρ₁) (h : ExprRun cv r b₁ p ρ₁ s res) :
    ExprRun cv r b p ρ s res := by
  cases res with
  | some x =>
    obtain ⟨ρ', hseg', hag', hb, hv⟩ := h
    exact ⟨ρ', Seg.append h₁ h₂ hseg hseg', Agree.trans h₁ hag hag', hb, hv⟩
  | none => exact Seg.append h₁ h₂ hseg h

/-- One operation with one output word that keeps the state. -/
theorem opNode_ok {b : Builder} {o : EvmOp} {vs : List ValRef} {ρ : Env EvmVal}
    {args : List (Tagged EvmVal)} {x : Nat} {s : State EvmPart}
    (hr : (b.op o vs).nodes <+: r.nodes) (ha : vs.mapM ρ = some args)
    (hs : (evmOpSem cv).stepGlobal o args s = some ([word x], s)) :
    ExprOk cv r b (b.op o vs, b.next) ρ s x := by
  refine ⟨_, op_ok hr ha hs, agree_bind _ _ _, ?_, ?_⟩
  · show b.nodes.length < (b.op o vs).nodes.length
    rw [show (b.op o vs).nodes.length = b.nodes.length + 1 from emit_length ..]
    exact Nat.lt_succ_self _
  · show (ρ.bind b.nodes.length [word x]) (.res b.nodes.length 0) = _
    rw [Env.bind_self]
    rfl

theorem binNodes_total {op : SBinOp} (h : op.isTotal = true) (x y : ValRef) (b : Builder) :
    binNodes op x y b = (b.op op.op [x, y], b.next) := by
  simp only [binNodes, h, ↓reduceIte]

theorem binNodes_guarded {op : SBinOp} (h : op.isTotal = false) (x y : ValRef) (b : Builder) :
    binNodes op x y b =
      ((b.op .assertNonZero [y]).op op.op [x, y], (b.op .assertNonZero [y]).next) := by
  simp only [binNodes, h, Bool.false_eq_true, ↓reduceIte]

theorem binNodes_prefix (op : SBinOp) (x y : ValRef) (b : Builder) :
    b.nodes <+: (binNodes op x y b).1.nodes := by
  cases h : op.isTotal with
  | true =>
    rw [binNodes_total h]
    exact op_prefix ..
  | false =>
    rw [binNodes_guarded h]
    exact (op_prefix ..).trans (op_prefix ..)

theorem binNodes_vars (op : SBinOp) (x y : ValRef) (b : Builder) :
    (binNodes op x y b).1.vars = b.vars := by
  cases h : op.isTotal with
  | true => rw [binNodes_total h]; rfl
  | false => rw [binNodes_guarded h]; rfl

theorem binNodes_run {op : SBinOp} {x y : ValRef} {b : Builder} {ρ : Env EvmVal} {a c : Nat}
    {s : State EvmPart} (hr : (binNodes op x y b).1.nodes <+: r.nodes)
    (hx : ρ x = some (word a)) (hy : ρ y = some (word c)) (hbx : Below b.nodes.length x)
    (hby : Below b.nodes.length y) :
    ExprRun cv r b (binNodes op x y b) ρ s (evalSBinOp op a c) := by
  cases ht : op.isTotal with
  | true =>
    rw [binNodes_total ht] at hr ⊢
    rw [evalSBinOp_total ht]
    exact opNode_ok hr (mapM_two hx hy) (step_bin op a c s)
  | false =>
    rw [binNodes_guarded ht] at hr ⊢
    have hr₁ : (b.op .assertNonZero [y]).nodes <+: r.nodes := (op_prefix ..).trans hr
    by_cases hc : c = 0
    · subst hc
      rw [evalSBinOp_zero ht]
      exact Seg.stop (op_prefix ..).length_le (op_prefix ..).length_le
        (op_stop hr₁ (mapM_one hy) (step_assert_stop s))
    · rw [evalSBinOp_nonzero ht a hc]
      have hag := agree_bind ρ b.nodes.length []
      exact ExprRun.after (b₁ := b.op .assertNonZero [y]) (res := some (op.val a c))
        (op_prefix ..).length_le (op_prefix ..).length_le
        (op_ok hr₁ (mapM_one hy) (step_assert hc s)) hag
        (opNode_ok hr (mapM_two ((hag x hbx).trans hx) ((hag y hby).trans hy))
          (step_bin op a c s))

/-- A `select` of one word. -/
theorem select_ok {b : Builder} {c t f : ValRef} {ρ : Env EvmVal} {x tx fx : Nat}
    {s : State EvmPart} (hr : (b.select c t f).nodes <+: r.nodes) (hc : ρ c = some (word x))
    (ht : ρ t = some (word tx)) (hf : ρ f = some (word fx)) :
    ExprOk cv r b (b.select c t f, b.next) ρ s (if x = 0 then fx else tx) := by
  have hnode : NodeRun (evmOpSem cv) evmAsBool (Sub cv) ρ (.select [.word] c [t] [f]) s
      (.ok ([word (if x = 0 then fx else tx)], s)) := by
    refine .select hc (asBool_word x) ?_
    by_cases hx : x = 0
    · subst hx
      exact mapM_one hf
    · have hb : (x != 0) = true := by simp [hx]
      rw [hb, if_neg hx]
      exact mapM_one ht
  refine ⟨_, emit_ok hr hnode, agree_bind _ _ _, ?_, ?_⟩
  · show b.nodes.length < (b.select c t f).nodes.length
    rw [show (b.select c t f).nodes.length = b.nodes.length + 1 from emit_length ..]
    exact Nat.lt_succ_self _
  · show (ρ.bind b.nodes.length [word (if x = 0 then fx else tx)]) (.res b.nodes.length 0) = _
    rw [Env.bind_self]
    rfl

theorem gamma_branch (x : Nat) (brT brF : Region evmSig) :
    [brT, brF][if (x != 0) = true then 0 else 1]? = some (if x = 0 then brF else brT) := by
  by_cases hx : x = 0
  · subst hx
    rfl
  · have hb : (x != 0) = true := by simp [hx]
    rw [hb, if_neg hx]
    rfl

/-- A `gamma` on the local variables runs the branch that the word of its flag takes. -/
theorem gamma_node {b : Builder} {c : ValRef} {brT brF : Region evmSig} {ρ : Env EvmVal}
    {env : List Nat} {x : Nat} {s : State EvmPart}
    {o : Outcome (List (Tagged EvmVal) × State EvmPart)}
    (hvars : Vars b.nodes.length ρ b.vars env) (hc : ρ c = some (word x))
    (hsub : Sub cv (if x = 0 then brF else brT) (env.map word) s o)
    (refs : List (EvmEff × EffRef EvmEff)) :
    NodeRun (evmOpSem cv) evmAsBool (Sub cv) ρ (.gamma c b.vars refs [brT, brF]) s o :=
  .gamma hc (asBool_word x) (gamma_branch x brT brF) hvars.mapM hsub

/-- A `gamma` whose branches give the value of an expression. -/
theorem gammaExpr_run {b : Builder} {c : ValRef} {es : List EvmEff} {brT brF : Region evmSig}
    {ρ : Env EvmVal} {env : List Nat} {x : Nat} {s : State EvmPart} {res : Option Nat}
    (hr : (b.gamma c es brT brF).nodes <+: r.nodes) (hvars : Vars b.nodes.length ρ b.vars env)
    (hc : ρ c = some (word x))
    (hsub : Sub cv (if x = 0 then brF else brT) (env.map word) s (valueOutcome s res)) :
    ExprRun cv r b (b.gamma c es brT brF, b.next) ρ s res := by
  cases res with
  | some v =>
    refine ⟨_, emit_ok hr (gamma_node hvars hc hsub _), agree_bind _ _ _, ?_, ?_⟩
    · show b.nodes.length < (b.gamma c es brT brF).nodes.length
      rw [show (b.gamma c es brT brF).nodes.length = b.nodes.length + 1 from emit_length ..]
      exact Nat.lt_succ_self _
    · show (ρ.bind b.nodes.length [word v]) (.res b.nodes.length 0) = _
      rw [Env.bind_self]
      rfl
  | none => exact emit_stop hr (gamma_node hvars hc hsub _)

/-- The region of an expression runs to its value. -/
theorem exprRegion_run {p : Builder × ValRef} {env : List Nat} {s : State EvmPart}
    {res : Option Nat} (es : List EvmEff)
    (h : ExprRun cv (p.1.region env.length es [p.2]) (.init env.length) p
      (Env.ofArgs (env.map word)) s res) :
    Sub cv (p.1.region env.length es [p.2]) (env.map word) s (valueOutcome s res) := by
  cases res with
  | some x =>
    obtain ⟨ρ', hseg, _, _, hv⟩ := h
    exact RunSeq.of_region ⟨ρ', seg_table hseg, mapM_one hv⟩
  | none => exact RunSeq.of_region (seg_table h)

end Nodes

/-! ### Expressions -/

section Expressions

variable {cv : Nat}

theorem compileSExpr_var_some {b : Builder} {v : Nat} {ref : ValRef}
    (h : nth? b.vars v = some ref) : compileSExpr (.var v) b = (b, ref) := by
  simp only [compileSExpr, h]

theorem compileSExpr_var_none {b : Builder} {v : Nat} (h : nth? b.vars v = none) :
    compileSExpr (.var v) b = (b.op (.const 0) [], b.next) := by
  simp only [compileSExpr, h]

theorem compileSExpr_ite_pure {c t f : SExpr} {b : Builder}
    (h : (t.isPure && f.isPure) = true) :
    compileSExpr (.ite c t f) b =
      ((compileSExpr f (compileSExpr t (compileSExpr c b).1).1).1.select (compileSExpr c b).2
          (compileSExpr t (compileSExpr c b).1).2
          (compileSExpr f (compileSExpr t (compileSExpr c b).1).1).2,
        (compileSExpr f (compileSExpr t (compileSExpr c b).1).1).1.next) := by
  simp only [compileSExpr, h, ↓reduceIte]

theorem compileSExpr_ite_gamma {c t f : SExpr} {b : Builder} {n : Nat}
    (h : (t.isPure && f.isPure) = false) (hn : b.vars.length = n) :
    compileSExpr (.ite c t f) b =
      ((compileSExpr c b).1.gamma (compileSExpr c b).2 (unionEffs t.effs f.effs)
          ((compileSExpr t (.init n)).1.region n (unionEffs t.effs f.effs)
            [(compileSExpr t (.init n)).2])
          ((compileSExpr f (.init n)).1.region n (unionEffs t.effs f.effs)
            [(compileSExpr f (.init n)).2]),
        (compileSExpr c b).1.next) := by
  subst hn
  simp only [compileSExpr, h, Bool.false_eq_true, ↓reduceIte]

/-- The nodes of an expression come after the nodes of the builder. -/
theorem compileSExpr_prefix (e : SExpr) : ∀ b : Builder, b.nodes <+: (compileSExpr e b).1.nodes := by
  induction e with
  | lit n => intro b; exact op_prefix ..
  | var v =>
    intro b
    cases h : nth? b.vars v with
    | some ref => rw [compileSExpr_var_some h]; exact List.prefix_refl _
    | none => rw [compileSExpr_var_none h]; exact op_prefix ..
  | bin op l r ihl ihr =>
    intro b
    exact (ihl b).trans ((ihr _).trans (binNodes_prefix ..))
  | ite c t f ihc iht ihf =>
    intro b
    cases h : (t.isPure && f.isPure) with
    | true =>
      rw [compileSExpr_ite_pure h]
      exact (ihc b).trans ((iht _).trans ((ihf _).trans (emit_prefix ..)))
    | false =>
      rw [compileSExpr_ite_gamma h rfl]
      exact (ihc b).trans (emit_prefix ..)
  | callvalue => intro b; exact op_prefix ..
  | sload k => intro b; exact op_prefix ..
  | aload base len idx ih =>
    intro b
    exact (ih b).trans (op_prefix ..)

/-- An expression keeps the references of the local variables. -/
theorem compileSExpr_vars (e : SExpr) : ∀ b : Builder, (compileSExpr e b).1.vars = b.vars := by
  induction e with
  | lit n => intro b; rfl
  | var v =>
    intro b
    cases h : nth? b.vars v with
    | some ref => rw [compileSExpr_var_some h]
    | none => rw [compileSExpr_var_none h]; rfl
  | bin op l r ihl ihr =>
    intro b
    exact (binNodes_vars ..).trans ((ihr _).trans (ihl b))
  | ite c t f ihc iht ihf =>
    intro b
    cases h : (t.isPure && f.isPure) with
    | true =>
      rw [compileSExpr_ite_pure h]
      exact (ihf _).trans ((iht _).trans (ihc b))
    | false =>
      rw [compileSExpr_ite_gamma h rfl]
      exact ihc b
  | callvalue => intro b; rfl
  | sload k => intro b; rfl
  | aload base len idx ih =>
    intro b
    exact ih b

/-- The nodes of an expression run to its value, and the run stops when the expression
reverts. -/
theorem compileSExpr_run (e : SExpr) :
    ∀ (b : Builder) (ρ : Env EvmVal) (env : List Nat) (σ : Store) (r : Region evmSig),
      Vars b.nodes.length ρ b.vars env → (compileSExpr e b).1.nodes <+: r.nodes →
      ExprRun cv r b (compileSExpr e b) ρ (stateOf σ) (evalSExpr cv σ env e) := by
  induction e with
  | lit n =>
    intro b ρ env σ r _ hr
    exact opNode_ok hr rfl (step_const n _)
  | var v =>
    intro b ρ env σ r hvars hr
    cases h : nth? b.vars v with
    | some ref =>
      rw [compileSExpr_var_some h]
      obtain ⟨hb, hv⟩ := hvars.lookup h
      exact ⟨ρ, Seg.nil, Agree.refl _ _, hb, hv⟩
    | none =>
      rw [compileSExpr_var_none h] at hr ⊢
      have hz : evalSExpr cv σ env (.var v) = some (wrap256 0) := by
        show some (lookup env v) = _
        rw [hvars.lookup_none h]
        exact congrArg some (Nat.zero_mod _).symm
      rw [hz]
      exact opNode_ok hr rfl (step_const 0 _)
  | bin op l r ihl ihr =>
    intro b ρ env σ reg hvars hr
    have hp₁ := compileSExpr_prefix l b
    have hp₂ := compileSExpr_prefix r (compileSExpr l b).1
    have hp₃ := binNodes_prefix op (compileSExpr l b).2 (compileSExpr r (compileSExpr l b).1).2
      (compileSExpr r (compileSExpr l b).1).1
    have hr' : (binNodes op (compileSExpr l b).2 (compileSExpr r (compileSExpr l b).1).2
        (compileSExpr r (compileSExpr l b).1).1).1.nodes <+: reg.nodes := hr
    show ExprRun cv reg b (binNodes op (compileSExpr l b).2
      (compileSExpr r (compileSExpr l b).1).2 (compileSExpr r (compileSExpr l b).1).1) ρ
      (stateOf σ) (evalSExpr cv σ env (.bin op l r))
    have hl := ihl b ρ env σ reg hvars ((hp₂.trans hp₃).trans hr')
    cases hel : evalSExpr cv σ env l with
    | none =>
      rw [hel] at hl
      rw [evalSExpr_bin_left hel]
      exact Seg.stop hp₁.length_le (hp₂.trans hp₃).length_le hl
    | some a =>
      rw [hel] at hl
      obtain ⟨ρ₁, hseg₁, hag₁, hb₁, hv₁⟩ := hl
      have hvars₁ : Vars (compileSExpr l b).1.nodes.length ρ₁ (compileSExpr l b).1.vars env := by
        rw [compileSExpr_vars]
        exact hvars.mono hp₁.length_le hag₁
      have hr₂ := ihr _ ρ₁ env σ reg hvars₁ (hp₃.trans hr')
      refine ExprRun.after hp₁.length_le (hp₂.trans hp₃).length_le hseg₁ hag₁ ?_
      cases her : evalSExpr cv σ env r with
      | none =>
        rw [her] at hr₂
        rw [evalSExpr_bin_right hel her]
        exact Seg.stop hp₂.length_le hp₃.length_le hr₂
      | some c =>
        rw [her] at hr₂
        obtain ⟨ρ₂, hseg₂, hag₂, hb₂, hv₂⟩ := hr₂
        rw [evalSExpr_bin hel her]
        exact ExprRun.after hp₂.length_le hp₃.length_le hseg₂ hag₂
          (binNodes_run hr' ((hag₂ _ hb₁).trans hv₁) hv₂ (hb₁.mono hp₂.length_le) hb₂)
  | ite c t f ihc iht ihf =>
    intro b ρ env σ reg hvars hr
    have hp₀ := compileSExpr_prefix c b
    cases hp : (t.isPure && f.isPure) with
    | true =>
      rw [compileSExpr_ite_pure hp] at hr ⊢
      have hp₁ := compileSExpr_prefix t (compileSExpr c b).1
      have hp₂ := compileSExpr_prefix f (compileSExpr t (compileSExpr c b).1).1
      have hp₃ := emit_prefix (compileSExpr f (compileSExpr t (compileSExpr c b).1).1).1 []
        fun _ => .select [.word] (compileSExpr c b).2 [(compileSExpr t (compileSExpr c b).1).2]
          [(compileSExpr f (compileSExpr t (compileSExpr c b).1).1).2]
      have hc := ihc b ρ env σ reg hvars (((hp₁.trans hp₂).trans hp₃).trans hr)
      cases hec : evalSExpr cv σ env c with
      | none =>
        rw [hec] at hc
        rw [evalSExpr_ite_cond hec]
        exact Seg.stop hp₀.length_le ((hp₁.trans hp₂).trans hp₃).length_le hc
      | some x =>
        rw [hec] at hc
        obtain ⟨ρ₀, hseg₀, hag₀, hb₀, hv₀⟩ := hc
        have hpure : t.isPure = true ∧ f.isPure = true := by
          simpa only [Bool.and_eq_true] using hp
        obtain ⟨tx, htx⟩ := isPure_total (cv := cv) (σ := σ) (env := env) t hpure.1
        obtain ⟨fx, hfx⟩ := isPure_total (cv := cv) (σ := σ) (env := env) f hpure.2
        have hvars₀ : Vars (compileSExpr c b).1.nodes.length ρ₀ (compileSExpr c b).1.vars env := by
          rw [compileSExpr_vars]
          exact hvars.mono hp₀.length_le hag₀
        have ht := iht _ ρ₀ env σ reg hvars₀ ((hp₂.trans hp₃).trans hr)
        rw [htx] at ht
        obtain ⟨ρ₁, hseg₁, hag₁, hb₁, hv₁⟩ := ht
        have hvars₁ : Vars (compileSExpr t (compileSExpr c b).1).1.nodes.length ρ₁
            (compileSExpr t (compileSExpr c b).1).1.vars env := by
          rw [compileSExpr_vars]
          exact hvars₀.mono hp₁.length_le hag₁
        have hf := ihf _ ρ₁ env σ reg hvars₁ (hp₃.trans hr)
        rw [hfx] at hf
        obtain ⟨ρ₂, hseg₂, hag₂, hb₂, hv₂⟩ := hf
        have hval : evalSExpr cv σ env (.ite c t f) = some (if x = 0 then fx else tx) := by
          rw [evalSExpr_ite hec]
          by_cases hx : x = 0
          · rw [if_pos hx, if_pos hx, hfx]
          · rw [if_neg hx, if_neg hx, htx]
        rw [hval]
        refine ExprRun.after (res := some _) hp₀.length_le
          ((hp₁.trans hp₂).trans hp₃).length_le hseg₀ hag₀ ?_
        refine ExprRun.after (res := some _) hp₁.length_le (hp₂.trans hp₃).length_le hseg₁
          hag₁ ?_
        refine ExprRun.after (res := some _) hp₂.length_le hp₃.length_le hseg₂ hag₂ ?_
        exact select_ok hr
          ((hag₂ _ (hb₀.mono hp₁.length_le)).trans ((hag₁ _ hb₀).trans hv₀))
          ((hag₂ _ hb₁).trans hv₁) hv₂
    | false =>
      rw [compileSExpr_ite_gamma hp hvars.length] at hr ⊢
      have hp₁ := emit_prefix (compileSExpr c b).1 (unionEffs t.effs f.effs) fun refs =>
        .gamma (compileSExpr c b).2 (compileSExpr c b).1.vars refs
          [(compileSExpr t (.init env.length)).1.region env.length (unionEffs t.effs f.effs)
              [(compileSExpr t (.init env.length)).2],
            (compileSExpr f (.init env.length)).1.region env.length (unionEffs t.effs f.effs)
              [(compileSExpr f (.init env.length)).2]]
      have hc := ihc b ρ env σ reg hvars (hp₁.trans hr)
      cases hec : evalSExpr cv σ env c with
      | none =>
        rw [hec] at hc
        rw [evalSExpr_ite_cond hec]
        exact Seg.stop hp₀.length_le hp₁.length_le hc
      | some x =>
        rw [hec] at hc
        obtain ⟨ρ₀, hseg₀, hag₀, hb₀, hv₀⟩ := hc
        have hvars₀ : Vars (compileSExpr c b).1.nodes.length ρ₀ (compileSExpr c b).1.vars env := by
          rw [compileSExpr_vars]
          exact hvars.mono hp₀.length_le hag₀
        rw [evalSExpr_ite hec]
        refine ExprRun.after hp₀.length_le hp₁.length_le hseg₀ hag₀
          (gammaExpr_run hr hvars₀ hv₀ ?_)
        by_cases hx : x = 0
        · rw [if_pos hx, if_pos hx]
          exact exprRegion_run _ (ihf _ _ env σ _ (vars_args env) (List.prefix_refl _))
        · rw [if_neg hx, if_neg hx]
          exact exprRegion_run _ (iht _ _ env σ _ (vars_args env) (List.prefix_refl _))
  | callvalue =>
    intro b ρ env σ r _ hr
    exact opNode_ok hr rfl (step_callvalue _)
  | sload k =>
    intro b ρ env σ r _ hr
    exact opNode_ok hr rfl (step_sload k _)
  | aload base len idx ih =>
    intro b ρ env σ reg hvars hr
    have hp₀ := compileSExpr_prefix idx b
    have hp₁ := op_prefix (compileSExpr idx b).1 (.aload base len) [(compileSExpr idx b).2]
    have hr' : ((compileSExpr idx b).1.op (.aload base len) [(compileSExpr idx b).2]).nodes <+:
        reg.nodes := hr
    show ExprRun cv reg b ((compileSExpr idx b).1.op (.aload base len) [(compileSExpr idx b).2],
      (compileSExpr idx b).1.next) ρ (stateOf σ) (evalSExpr cv σ env (.aload base len idx))
    have hi := ih b ρ env σ reg hvars (hp₁.trans hr')
    cases hei : evalSExpr cv σ env idx with
    | none =>
      rw [hei] at hi
      rw [evalSExpr_aload_idx hei]
      exact Seg.stop hp₀.length_le hp₁.length_le hi
    | some i =>
      rw [hei] at hi
      obtain ⟨ρ₀, hseg₀, hag₀, hb₀, hv₀⟩ := hi
      rw [evalSExpr_aload hei]
      refine ExprRun.after hp₀.length_le hp₁.length_le hseg₀ hag₀ ?_
      by_cases hlt : i < len
      · rw [if_pos hlt]
        exact opNode_ok hr' (mapM_one hv₀) (step_aload hlt _)
      · rw [if_neg hlt]
        exact op_stop hr' (mapM_one hv₀) (step_aload_stop hlt _)

end Expressions

/-! ### Statements -/

/-- The run of the nodes of a statement from `b` to `b'`: the references of `b'` hold the local
variables of the result and the state is its storage, or the run stops when the statement
reverts. -/
def StmtRun (cv : Nat) (r : Region evmSig) (b b' : Builder) (ρ : Env EvmVal) (σ : Store) :
    Option (List Nat × Store) → Prop
  | some (env', σ') =>
      ∃ ρ', Seg cv r b.nodes.length b'.nodes.length ρ (stateOf σ) (.ok (ρ', stateOf σ')) ∧
        Vars b'.nodes.length ρ' b'.vars env'
  | none => Seg cv r b.nodes.length b'.nodes.length ρ (stateOf σ) .stop

/-- The outcome of one round of a loop with the condition `c`: the flag of the condition and
the local variables after the body. -/
def roundOutcome (cv : Nat) (c : SExpr) :
    Option (List Nat × Store) → Outcome (List (Tagged EvmVal) × State EvmPart)
  | none => .stop
  | some (env₁, σ₁) =>
      match evalSExpr cv σ₁ env₁ c with
      | none => .stop
      | some x => .ok (word x :: env₁.map word, stateOf σ₁)

section Statements

variable {cv : Nat}

theorem roundOutcome_none {c : SExpr} {env₁ : List Nat} {σ₁ : Store}
    (h : evalSExpr cv σ₁ env₁ c = none) : roundOutcome cv c (some (env₁, σ₁)) = .stop := by
  simp only [roundOutcome, h]

theorem roundOutcome_some {c : SExpr} {env₁ : List Nat} {σ₁ : Store} {x : Nat}
    (h : evalSExpr cv σ₁ env₁ c = some x) :
    roundOutcome cv c (some (env₁, σ₁)) = .ok (word x :: env₁.map word, stateOf σ₁) := by
  simp only [roundOutcome, h]

theorem StmtRun.after {r : Region evmSig} {b b₁ b' : Builder} {ρ ρ₁ : Env EvmVal}
    {σ σ₁ : Store} {res : Option (List Nat × Store)} (h₁ : b.nodes.length ≤ b₁.nodes.length)
    (h₂ : b₁.nodes.length ≤ b'.nodes.length)
    (hseg : Seg cv r b.nodes.length b₁.nodes.length ρ (stateOf σ) (.ok (ρ₁, stateOf σ₁)))
    (h : StmtRun cv r b₁ b' ρ₁ σ₁ res) : StmtRun cv r b b' ρ σ res := by
  cases res with
  | some p =>
    obtain ⟨env', σ'⟩ := p
    obtain ⟨ρ', hseg', hvars⟩ := h
    exact ⟨ρ', Seg.append h₁ h₂ hseg hseg', hvars⟩
  | none => exact Seg.append h₁ h₂ hseg h

/-- A `gamma` whose branches give the result of a statement. -/
theorem gammaStmt_run {r : Region evmSig} {b : Builder} {c : ValRef} {es : List EvmEff}
    {brT brF : Region evmSig} {ρ : Env EvmVal} {env : List Nat} {x : Nat} {σ : Store}
    {res : Option (List Nat × Store)} (hr : (b.gamma c es brT brF).nodes <+: r.nodes)
    (hvars : Vars b.nodes.length ρ b.vars env) (hc : ρ c = some (word x))
    (hsub : Sub cv (if x = 0 then brF else brT) (env.map word) (stateOf σ) (outcomeOf res))
    (hlen : ∀ env' σ', res = some (env', σ') → env'.length = env.length) :
    StmtRun cv r b ((b.gamma c es brT brF).withVars (resRefs b.nodes.length env.length)) ρ σ
      res := by
  cases res with
  | some p =>
    obtain ⟨env', σ'⟩ := p
    refine ⟨_, emit_ok hr (gamma_node hvars hc hsub _), ?_⟩
    have hres := vars_res ρ b.nodes.length env'
    rw [hlen env' σ' rfl] at hres
    show Vars (b.gamma c es brT brF).nodes.length _ (resRefs b.nodes.length env.length) env'
    rw [show (b.gamma c es brT brF).nodes.length = b.nodes.length + 1 from emit_length ..]
    exact hres
  | none => exact emit_stop hr (gamma_node hvars hc hsub _)

/-- The region of a statement runs to its result. -/
theorem stmtRegion_run {b' : Builder} {env : List Nat} {σ : Store}
    {res : Option (List Nat × Store)} (es : List EvmEff)
    (h : StmtRun cv (b'.region env.length es b'.vars) (.init env.length) b'
      (Env.ofArgs (env.map word)) σ res) :
    Sub cv (b'.region env.length es b'.vars) (env.map word) (stateOf σ) (outcomeOf res) := by
  cases res with
  | some p =>
    obtain ⟨env', σ'⟩ := p
    obtain ⟨ρ', hseg, hvars⟩ := h
    exact RunSeq.of_region ⟨ρ', seg_table hseg, hvars.mapM⟩
  | none => exact RunSeq.of_region (seg_table h)

/-- The region with no node gives its arguments. -/
theorem skipRegion_run (n : Nat) (es : List EvmEff) {args : List (Tagged EvmVal)}
    (s : State EvmPart) (hargs : args.length = n) :
    Sub cv (skipRegion n es) args s (.ok (args, s)) :=
  RunSeq.of_region
    ⟨Env.ofArgs args, .nil, mapM_ofArgs (by rw [List.length_replicate]; exact hargs)⟩

/-- The region of a loop gives the result of the loop of its round. -/
theorem loopRegion_run {n : Nat} {es : List EvmEff} {round : Region evmSig}
    {args : List (Tagged EvmVal)} {s : State EvmPart} {res : Option (List Nat × Store)}
    (hargs : args.length = n) (hlen : ∀ env' σ', res = some (env', σ') → env'.length = n)
    (h : ThetaRun evmAsBool (Sub cv round) args s (outcomeOf res)) :
    Sub cv (loopRegion n es round) args s (outcomeOf res) := by
  have hn : (loopRegion n es round).nodes[0]? =
      some (.theta (argRefs n) (es.map fun e => (e, .entry e)) round) := rfl
  have ha : (argRefs n).mapM (Env.ofArgs args) = some args :=
    mapM_ofArgs (by rw [List.length_replicate]; exact hargs)
  cases res with
  | some p =>
    obtain ⟨env', σ'⟩ := p
    refine RunSeq.of_region
      ⟨(Env.ofArgs args).bind 0 (env'.map word), .cons hn (.theta ha h) .nil, ?_⟩
    exact mapM_ofOuts _ 0
      (by rw [List.length_map, List.length_replicate]; exact hlen env' σ' rfl)
  | none => exact RunSeq.of_region (.stop hn (.theta ha h))

theorem compileSStmt_ifElse (c : SExpr) (t f : SStmt) (b : Builder) {n : Nat}
    (hn : b.vars.length = n) :
    compileSStmt (.ifElse c t f) b =
      ((compileSExpr c b).1.gamma (compileSExpr c b).2 (unionEffs t.effs f.effs)
        ((compileSStmt t (.init n)).region n (unionEffs t.effs f.effs)
          (compileSStmt t (.init n)).vars)
        ((compileSStmt f (.init n)).region n (unionEffs t.effs f.effs)
          (compileSStmt f (.init n)).vars)).withVars
        (resRefs (compileSExpr c b).1.nodes.length n) := by
  subst hn
  rfl

theorem compileSStmt_while (c : SExpr) (body : SStmt) (b : Builder) {n : Nat}
    (hn : b.vars.length = n) :
    compileSStmt (.whileLoop c body) b =
      ((compileSExpr c b).1.gamma (compileSExpr c b).2 (unionEffs c.effs body.effs)
        (loopRegion n (unionEffs c.effs body.effs)
          ((compileSExpr c (compileSStmt body (.init n))).1.region n
            (unionEffs c.effs body.effs)
            ((compileSExpr c (compileSStmt body (.init n))).2 ::
              (compileSExpr c (compileSStmt body (.init n))).1.vars)))
        (skipRegion n (unionEffs c.effs body.effs))).withVars
        (resRefs (compileSExpr c b).1.nodes.length n) := by
  subst hn
  rfl

theorem gamma_prefix (b : Builder) (c : ValRef) (es : List EvmEff) (brT brF : Region evmSig)
    (vars : List ValRef) : b.nodes <+: ((b.gamma c es brT brF).withVars vars).nodes :=
  List.prefix_append _ _

/-- The nodes of a statement come after the nodes of the builder. -/
theorem compileSStmt_prefix (s : SStmt) : ∀ b : Builder, b.nodes <+: (compileSStmt s b).nodes := by
  induction s with
  | skip => intro b; exact List.prefix_refl _
  | assign v e => intro b; exact compileSExpr_prefix e b
  | sstore k e => intro b; exact (compileSExpr_prefix e b).trans (op_prefix ..)
  | astore base len idx e =>
    intro b
    exact (compileSExpr_prefix idx b).trans ((compileSExpr_prefix e _).trans (op_prefix ..))
  | require c => intro b; exact (compileSExpr_prefix c b).trans (op_prefix ..)
  | seq s₁ s₂ ih₁ ih₂ => intro b; exact (ih₁ b).trans (ih₂ _)
  | ifElse c t f _ _ =>
    intro b
    rw [compileSStmt_ifElse c t f b rfl]
    exact (compileSExpr_prefix c b).trans (gamma_prefix ..)
  | whileLoop c body _ =>
    intro b
    rw [compileSStmt_while c body b rfl]
    exact (compileSExpr_prefix c b).trans (gamma_prefix ..)

/-- One round of a loop: the body and then the condition. -/
theorem round_run {c : SExpr} {body : SStmt} (es : List EvmEff)
    (ihb : ∀ (b : Builder) (ρ : Env EvmVal) (env : List Nat) (σ : Store)
      (res : Option (List Nat × Store)) (r : Region evmSig), ExecSStmt cv body env σ res →
      Vars b.nodes.length ρ b.vars env → (compileSStmt body b).nodes <+: r.nodes →
      StmtRun cv r b (compileSStmt body b) ρ σ res)
    {env : List Nat} {σ : Store} {res₁ : Option (List Nat × Store)}
    (hb : ExecSStmt cv body env σ res₁) :
    Sub cv ((compileSExpr c (compileSStmt body (.init env.length))).1.region env.length es
        ((compileSExpr c (compileSStmt body (.init env.length))).2 ::
          (compileSExpr c (compileSStmt body (.init env.length))).1.vars))
      (env.map word) (stateOf σ) (roundOutcome cv c res₁) := by
  have hp := compileSExpr_prefix c (compileSStmt body (.init env.length))
  have hb' := ihb (.init env.length) (Env.ofArgs (env.map word)) env σ res₁
    ((compileSExpr c (compileSStmt body (.init env.length))).1.region env.length es
      ((compileSExpr c (compileSStmt body (.init env.length))).2 ::
        (compileSExpr c (compileSStmt body (.init env.length))).1.vars))
    hb (vars_args env) hp
  cases res₁ with
  | none =>
    exact RunSeq.of_region (seg_table (Seg.stop (Nat.zero_le _) hp.length_le hb'))
  | some p =>
    obtain ⟨env₁, σ₁⟩ := p
    obtain ⟨ρ₁, hseg₁, hvars₁⟩ := hb'
    have he := compileSExpr_run (cv := cv) c (compileSStmt body (.init env.length)) ρ₁ env₁ σ₁
      ((compileSExpr c (compileSStmt body (.init env.length))).1.region env.length es
        ((compileSExpr c (compileSStmt body (.init env.length))).2 ::
          (compileSExpr c (compileSStmt body (.init env.length))).1.vars))
      hvars₁ (List.prefix_refl _)
    cases hc : evalSExpr cv σ₁ env₁ c with
    | none =>
      rw [hc] at he
      rw [roundOutcome_none hc]
      exact RunSeq.of_region (seg_table (Seg.append (Nat.zero_le _) hp.length_le hseg₁ he))
    | some x =>
      rw [hc] at he
      obtain ⟨ρ₂, hseg₂, hag₂, _, hv₂⟩ := he
      rw [roundOutcome_some hc]
      have hvars₂ : Vars (compileSExpr c (compileSStmt body (.init env.length))).1.nodes.length
          ρ₂ (compileSExpr c (compileSStmt body (.init env.length))).1.vars env₁ := by
        rw [compileSExpr_vars]
        exact hvars₁.mono hp.length_le hag₂
      exact RunSeq.of_region
        ⟨ρ₂, seg_table (Seg.append (Nat.zero_le _) hp.length_le hseg₁ hseg₂),
          mapM_cons_some.mpr ⟨_, _, hv₂, hvars₂.mapM, rfl⟩⟩

/-- A loop whose condition is not `0` is the loop of its rounds. -/
theorem while_theta {c : SExpr} {body : SStmt} {n : Nat} {round : Region evmSig}
    (hround : ∀ (env : List Nat) (σ : Store) (res₁ : Option (List Nat × Store)),
      env.length = n → ExecSStmt cv body env σ res₁ →
      Sub cv round (env.map word) (stateOf σ) (roundOutcome cv c res₁))
    {env : List Nat} {σ : Store} {res : Option (List Nat × Store)}
    (h : ExecSStmt cv (.whileLoop c body) env σ res) :
    env.length = n → ∀ x, evalSExpr cv σ env c = some x → x ≠ 0 →
      ThetaRun evmAsBool (Sub cv round) (env.map word) (stateOf σ) (outcomeOf res) := by
  generalize hs : SStmt.whileLoop c body = s at h
  induction h with
  | while_false hc =>
    intro _ x hx hx0
    cases hs
    rw [hc] at hx
    cases hx
    exact absurd rfl hx0
  | while_revert_cond hc =>
    intro _ x hx _
    cases hs
    rw [hc] at hx
    cases hx
  | @while_step_ok _ _ env σ _ env₁ σ₁ res _ _ hb hrest _ ihr =>
    cases hs
    intro hn _ _ _
    have hlen : env₁.length = env.length := hb.length_eq rfl
    have hr := hround _ _ _ hn hb
    cases hc₁ : evalSExpr cv σ₁ env₁ c with
    | none =>
      rw [hrest.while_none hc₁]
      rw [roundOutcome_none hc₁] at hr
      exact .stop hr
    | some x₁ =>
      rw [roundOutcome_some hc₁] at hr
      by_cases hx₁ : x₁ = 0
      · subst hx₁
        rw [hrest.while_zero hc₁]
        exact .done hr rfl
      · exact .again hr (asBool_ne hx₁) (ihr rfl (hlen.trans hn) x₁ hc₁ hx₁)
  | while_step_revert _ _ hb _ =>
    cases hs
    intro hn _ _ _
    exact .stop (hround _ _ _ hn hb)
  | _ => cases hs

/-- The nodes of a statement run to its result, and the run stops when the statement
reverts. -/
theorem compileSStmt_run (s : SStmt) :
    ∀ (b : Builder) (ρ : Env EvmVal) (env : List Nat) (σ : Store)
      (res : Option (List Nat × Store)) (r : Region evmSig), ExecSStmt cv s env σ res →
      Vars b.nodes.length ρ b.vars env → (compileSStmt s b).nodes <+: r.nodes →
      StmtRun cv r b (compileSStmt s b) ρ σ res := by
  induction s with
  | skip =>
    intro b ρ env σ res r h hvars _
    cases h
    exact ⟨ρ, Seg.nil, hvars⟩
  | assign v e =>
    intro b ρ env σ res r h hvars hr
    have hp := compileSExpr_prefix e b
    have he := compileSExpr_run (cv := cv) e b ρ env σ r hvars hr
    cases h with
    | assign_ok hx =>
      rw [hx] at he
      obtain ⟨ρ', hseg, hag, hb, hv⟩ := he
      have hvars' : Vars (compileSExpr e b).1.nodes.length ρ' (compileSExpr e b).1.vars env := by
        rw [compileSExpr_vars]
        exact hvars.mono hp.length_le hag
      exact ⟨ρ', hseg, hvars'.update hb hv v⟩
    | assign_revert hx =>
      rw [hx] at he
      exact he
  | sstore k e =>
    intro b ρ env σ res r h hvars hr
    have hp := compileSExpr_prefix e b
    have hp₁ := op_prefix (compileSExpr e b).1 (.sstore k) [(compileSExpr e b).2]
    have hr' : ((compileSExpr e b).1.op (.sstore k) [(compileSExpr e b).2]).nodes <+: r.nodes := hr
    have he := compileSExpr_run (cv := cv) e b ρ env σ r hvars (hp₁.trans hr')
    cases h with
    | @sstore_ok _ _ _ _ x hx =>
      rw [hx] at he
      obtain ⟨ρ', hseg, hag, _, hv⟩ := he
      have hvars' : Vars (compileSExpr e b).1.nodes.length ρ' (compileSExpr e b).1.vars env := by
        rw [compileSExpr_vars]
        exact hvars.mono hp.length_le hag
      exact ⟨_, Seg.append hp.length_le hp₁.length_le hseg
          (op_ok hr' (mapM_one hv) (step_sstore k x σ)),
        hvars'.mono hp₁.length_le (agree_bind _ _ _)⟩
    | sstore_revert hx =>
      rw [hx] at he
      exact Seg.stop hp.length_le hp₁.length_le he
  | astore base len idx e =>
    intro b ρ env σ res r h hvars hr
    have hp₀ := compileSExpr_prefix idx b
    have hp₁ := compileSExpr_prefix e (compileSExpr idx b).1
    have hp₂ := op_prefix (compileSExpr e (compileSExpr idx b).1).1 (.astore base len)
      [(compileSExpr idx b).2, (compileSExpr e (compileSExpr idx b).1).2]
    have hr' : ((compileSExpr e (compileSExpr idx b).1).1.op (.astore base len)
        [(compileSExpr idx b).2, (compileSExpr e (compileSExpr idx b).1).2]).nodes <+:
        r.nodes := hr
    have hi := compileSExpr_run (cv := cv) idx b ρ env σ r hvars ((hp₁.trans hp₂).trans hr')
    have hstep : ∀ {i : Nat}, evalSExpr cv σ env idx = some i →
        ∀ {res' : Option (List Nat × Store)},
          (∀ ρ₀, Vars (compileSExpr idx b).1.nodes.length ρ₀ (compileSExpr idx b).1.vars env →
            Below (compileSExpr idx b).1.nodes.length (compileSExpr idx b).2 →
            ρ₀ (compileSExpr idx b).2 = some (word i) →
            StmtRun cv r (compileSExpr idx b).1
              ((compileSExpr e (compileSExpr idx b).1).1.op (.astore base len)
                [(compileSExpr idx b).2, (compileSExpr e (compileSExpr idx b).1).2]) ρ₀ σ res') →
          StmtRun cv r b
            ((compileSExpr e (compileSExpr idx b).1).1.op (.astore base len)
              [(compileSExpr idx b).2, (compileSExpr e (compileSExpr idx b).1).2]) ρ σ res' := by
      intro i hei res' hrest
      rw [hei] at hi
      obtain ⟨ρ₀, hseg₀, hag₀, hb₀, hv₀⟩ := hi
      have hvars₀ : Vars (compileSExpr idx b).1.nodes.length ρ₀ (compileSExpr idx b).1.vars
          env := by
        rw [compileSExpr_vars]
        exact hvars.mono hp₀.length_le hag₀
      exact StmtRun.after hp₀.length_le (hp₁.trans hp₂).length_le hseg₀
        (hrest ρ₀ hvars₀ hb₀ hv₀)
    cases h with
    | @astore_ok _ _ _ _ _ _ i x hei hex hlt =>
      refine hstep hei fun ρ₀ hvars₀ hb₀ hv₀ => ?_
      have he := compileSExpr_run (cv := cv) e _ ρ₀ env σ r hvars₀ (hp₂.trans hr')
      rw [hex] at he
      obtain ⟨ρ₁, hseg₁, hag₁, _, hv₁⟩ := he
      have hvars₁ : Vars (compileSExpr e (compileSExpr idx b).1).1.nodes.length ρ₁
          (compileSExpr e (compileSExpr idx b).1).1.vars env := by
        rw [compileSExpr_vars]
        exact hvars₀.mono hp₁.length_le hag₁
      exact ⟨_, Seg.append hp₁.length_le hp₂.length_le hseg₁
          (op_ok hr' (mapM_two ((hag₁ _ hb₀).trans hv₀) hv₁) (step_astore hlt x σ)),
        hvars₁.mono hp₂.length_le (agree_bind _ _ _)⟩
    | astore_revert_idx hei =>
      rw [hei] at hi
      exact Seg.stop hp₀.length_le (hp₁.trans hp₂).length_le hi
    | astore_revert_val hei hex =>
      refine hstep hei fun ρ₀ hvars₀ _ _ => ?_
      have he := compileSExpr_run (cv := cv) e _ ρ₀ env σ r hvars₀ (hp₂.trans hr')
      rw [hex] at he
      exact Seg.stop hp₁.length_le hp₂.length_le he
    | @astore_revert_bound _ _ _ _ _ _ i x hei hex hlt =>
      refine hstep hei fun ρ₀ hvars₀ hb₀ hv₀ => ?_
      have he := compileSExpr_run (cv := cv) e _ ρ₀ env σ r hvars₀ (hp₂.trans hr')
      rw [hex] at he
      obtain ⟨ρ₁, hseg₁, hag₁, _, hv₁⟩ := he
      exact Seg.append hp₁.length_le hp₂.length_le hseg₁
        (op_stop hr' (mapM_two ((hag₁ _ hb₀).trans hv₀) hv₁) (step_astore_stop hlt x _))
  | require c =>
    intro b ρ env σ res r h hvars hr
    have hp := compileSExpr_prefix c b
    have hp₁ := op_prefix (compileSExpr c b).1 .assertNonZero [(compileSExpr c b).2]
    have hr' : ((compileSExpr c b).1.op .assertNonZero [(compileSExpr c b).2]).nodes <+:
        r.nodes := hr
    have he := compileSExpr_run (cv := cv) c b ρ env σ r hvars (hp₁.trans hr')
    cases h with
    | require_ok hx hx0 =>
      rw [hx] at he
      obtain ⟨ρ', hseg, hag, _, hv⟩ := he
      have hvars' : Vars (compileSExpr c b).1.nodes.length ρ' (compileSExpr c b).1.vars env := by
        rw [compileSExpr_vars]
        exact hvars.mono hp.length_le hag
      exact ⟨_, Seg.append hp.length_le hp₁.length_le hseg
          (op_ok hr' (mapM_one hv) (step_assert hx0 _)),
        hvars'.mono hp₁.length_le (agree_bind _ _ _)⟩
    | require_revert_expr hx =>
      rw [hx] at he
      exact Seg.stop hp.length_le hp₁.length_le he
    | require_revert_zero hx =>
      rw [hx] at he
      obtain ⟨ρ', hseg, _, _, hv⟩ := he
      exact Seg.append hp.length_le hp₁.length_le hseg
        (op_stop hr' (mapM_one hv) (step_assert_stop _))
  | seq s₁ s₂ ih₁ ih₂ =>
    intro b ρ env σ res r h hvars hr
    have hp₁ := compileSStmt_prefix s₁ b
    have hp₂ := compileSStmt_prefix s₂ (compileSStmt s₁ b)
    have hr' : (compileSStmt s₂ (compileSStmt s₁ b)).nodes <+: r.nodes := hr
    cases h with
    | seq_ok h₁ h₂ =>
      obtain ⟨ρ₁, hseg₁, hvars₁⟩ := ih₁ b ρ env σ _ r h₁ hvars (hp₂.trans hr')
      exact StmtRun.after hp₁.length_le hp₂.length_le hseg₁ (ih₂ _ ρ₁ _ _ _ r h₂ hvars₁ hr')
    | seq_revert h₁ =>
      exact Seg.stop hp₁.length_le hp₂.length_le (ih₁ b ρ env σ _ r h₁ hvars (hp₂.trans hr'))
  | ifElse c t f iht ihf =>
    intro b ρ env σ res r h hvars hr
    rw [compileSStmt_ifElse c t f b hvars.length] at hr ⊢
    have hp := compileSExpr_prefix c b
    have hp₁ := emit_prefix (compileSExpr c b).1 (unionEffs t.effs f.effs) fun refs =>
      .gamma (compileSExpr c b).2 (compileSExpr c b).1.vars refs
        [(compileSStmt t (.init env.length)).region env.length (unionEffs t.effs f.effs)
            (compileSStmt t (.init env.length)).vars,
          (compileSStmt f (.init env.length)).region env.length (unionEffs t.effs f.effs)
            (compileSStmt f (.init env.length)).vars]
    have he := compileSExpr_run (cv := cv) c b ρ env σ r hvars (hp₁.trans hr)
    have hgamma : ∀ {x : Nat}, evalSExpr cv σ env c = some x →
        Sub cv (if x = 0 then
            (compileSStmt f (.init env.length)).region env.length (unionEffs t.effs f.effs)
              (compileSStmt f (.init env.length)).vars
          else
            (compileSStmt t (.init env.length)).region env.length (unionEffs t.effs f.effs)
              (compileSStmt t (.init env.length)).vars)
          (env.map word) (stateOf σ) (outcomeOf res) →
        (∀ env' σ', res = some (env', σ') → env'.length = env.length) →
        StmtRun cv r b
          (((compileSExpr c b).1.gamma (compileSExpr c b).2 (unionEffs t.effs f.effs)
            ((compileSStmt t (.init env.length)).region env.length (unionEffs t.effs f.effs)
              (compileSStmt t (.init env.length)).vars)
            ((compileSStmt f (.init env.length)).region env.length (unionEffs t.effs f.effs)
              (compileSStmt f (.init env.length)).vars)).withVars
            (resRefs (compileSExpr c b).1.nodes.length env.length)) ρ σ res := by
      intro x hc hsub hlen
      rw [hc] at he
      obtain ⟨ρ₀, hseg₀, hag₀, _, hv₀⟩ := he
      have hvars₀ : Vars (compileSExpr c b).1.nodes.length ρ₀ (compileSExpr c b).1.vars env := by
        rw [compileSExpr_vars]
        exact hvars.mono hp.length_le hag₀
      exact StmtRun.after hp.length_le hp₁.length_le hseg₀
        (gammaStmt_run hr hvars₀ hv₀ hsub hlen)
    cases h with
    | if_true hc hx ht =>
      refine hgamma hc ?_ fun _ _ hres => ht.length_eq hres
      rw [if_neg hx]
      exact stmtRegion_run _ (iht _ _ env σ res _ ht (vars_args env) (List.prefix_refl _))
    | if_false hc hf =>
      refine hgamma hc ?_ fun _ _ hres => hf.length_eq hres
      rw [if_pos rfl]
      exact stmtRegion_run _ (ihf _ _ env σ res _ hf (vars_args env) (List.prefix_refl _))
    | if_revert hc =>
      rw [hc] at he
      exact Seg.stop hp.length_le hp₁.length_le he
  | whileLoop c body ihb =>
    intro b ρ env σ res r h hvars hr
    rw [compileSStmt_while c body b hvars.length] at hr ⊢
    have hp := compileSExpr_prefix c b
    have hp₁ := emit_prefix (compileSExpr c b).1 (unionEffs c.effs body.effs) fun refs =>
      .gamma (compileSExpr c b).2 (compileSExpr c b).1.vars refs
        [loopRegion env.length (unionEffs c.effs body.effs)
            ((compileSExpr c (compileSStmt body (.init env.length))).1.region env.length
              (unionEffs c.effs body.effs)
              ((compileSExpr c (compileSStmt body (.init env.length))).2 ::
                (compileSExpr c (compileSStmt body (.init env.length))).1.vars)),
          skipRegion env.length (unionEffs c.effs body.effs)]
    have he := compileSExpr_run (cv := cv) c b ρ env σ r hvars (hp₁.trans hr)
    cases hc : evalSExpr cv σ env c with
    | none =>
      rw [hc] at he
      rw [h.while_none hc]
      exact Seg.stop hp.length_le hp₁.length_le he
    | some x =>
      rw [hc] at he
      obtain ⟨ρ₀, hseg₀, hag₀, _, hv₀⟩ := he
      have hvars₀ : Vars (compileSExpr c b).1.nodes.length ρ₀ (compileSExpr c b).1.vars env := by
        rw [compileSExpr_vars]
        exact hvars.mono hp.length_le hag₀
      refine StmtRun.after hp.length_le hp₁.length_le hseg₀
        (gammaStmt_run hr hvars₀ hv₀ ?_ fun _ _ hres => h.length_eq hres)
      by_cases hx : x = 0
      · subst hx
        rw [if_pos rfl, h.while_zero hc]
        exact skipRegion_run _ _ _ (List.length_map ..)
      · rw [if_neg hx]
        refine loopRegion_run (List.length_map ..) (fun _ _ hres => h.length_eq hres)
          (while_theta (fun env' σ' res₁ hn hb => ?_) h rfl x hc hx)
        have hround := round_run (cv := cv) (c := c) (unionEffs c.effs body.effs) ihb hb
        rw [hn] at hround
        exact hround

/-- The compilation of MiniStele is sound: a statement with a result gives a sequential run of
its region to the local variables and the storage of the result, and a statement that reverts
gives a run that stops. -/
theorem compile_sound {s : SStmt} {env : List Nat} {σ : Store}
    {res : Option (List Nat × Store)} (h : ExecSStmt cv s env σ res) :
    RunSeq (evmOpSem cv) evmAsBool tableOrder (compile env.length s) (env.map word) (stateOf σ)
      (outcomeOf res) :=
  stmtRegion_run s.effs
    (compileSStmt_run s (.init env.length) (Env.ofArgs (env.map word)) env σ res _ h
      (vars_args env) (List.prefix_refl _))

end Statements

end Sonatina.MiniStele
