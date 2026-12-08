import Sonatina.Proceduralize

/-!
# Milestone M2 Checks

Validates all Milestone M2 exit criteria from `ARCHITECTURE.md` and `NOTES.md`:
1. **Lawrence Figure 3.1 (Exclusive Redundancy)**: ONE unordered Layer 1 RVSDG
   `r = P ? (Q ? B : A) : A` emitting all 3 Layer 2 `Int(Poly_★)` realizations:
   - Speculative (Fig. 3.1(b)): 1 static `A`, dynamic `A` = `[1, 1, 1, 1]`.
   - Duplicating (Fig. 3.1(c)): 2 static `A`, dynamic `A` = `[0, 1, 1, 1]`.
   - Call-by-need + `∇` tail-shared (Fig. 3.5(b)): 1 static `A`, dynamic `A` = `[0, 1, 1, 1]`
     (both dynamically and statically optimal per Upton's criterion).
   Universal soundness proven for all `(p, q, x, s)` via `Plan.verify_sound_*`.
2. **Lawrence Figure 3.2 (Independent Redundancy)**: ONE unordered Layer 1 RVSDG
   `r1 = Q ? op1(A) : B; r2 = P ? op2(A) : C` emitting all 4 Layer 2 realizations:
   - Speculative (Fig. 3.2(b)): 1 static `A`, dynamic `A` = `[1, 1, 1, 1]`.
   - Duplicating (Fig. 3.2(c)): 2 static `A`, dynamic `A` = `[2, 1, 1, 0]` (redundant `2` on `TT`).
   - Call-by-need `γ`-ordering (`P` dominant and `Q` dominant, §3.4.1): dynamic `A` = `[1, 1, 1, 0]`
     (0–1 on every path, with `∇` tail sharing of downstream ops).
   Universal soundness proven for all `(p, q, x, s)`.
3. **Partial pure op guard (Lawrence App. B.7 / Stele `div`)**:
   `select(y ≠ 0, [div(x, y)], [0])` verified sound WITHOUT `TotalPure` under call-by-need
   (safely returning `0` when `y = 0`), while speculating `div` traps and fails non-strict verification.
4. **`NOTES.md` N3 negative check**:
   State-writing predicate `P` followed by state-reading `h`: moving `h` before `P` changes the
   return value despite equal final store; `Plan.verify` rejects invalid effect hoisting.
5. **Axiom audit**: Every executable M2 analysis, proceduralizer, verifier, and lowering
   declaration depends on ZERO axioms.
-/

set_option autoImplicit false

namespace Sonatina.Checks.M2

/-! ### Typed signature with `nat` and `bool` values, pure/partial ops, and a `slot0` effect token -/

inductive Ty where
  | nat
  | bool
  deriving DecidableEq, Repr

inductive Eff where
  | slot0
  deriving DecidableEq, Repr

inductive Op where
  | opA
  | opB
  | opC
  | op1
  | op2
  | const0
  | isNonZero
  | partialDiv
  | writeOneRetTrue
  | loadSlot0
  deriving DecidableEq, Repr

def sig : Signature Ty Eff where
  Op := Op
  inVals
    | .opA => [.nat]
    | .opB => [.nat]
    | .opC => [.nat]
    | .op1 => [.nat]
    | .op2 => [.nat]
    | .const0 => []
    | .isNonZero => [.nat]
    | .partialDiv => [.nat, .nat]
    | .writeOneRetTrue => []
    | .loadSlot0 => []
  outVals
    | .opA => [.nat]
    | .opB => [.nat]
    | .opC => [.nat]
    | .op1 => [.nat]
    | .op2 => [.nat]
    | .const0 => [.nat]
    | .isNonZero => [.bool]
    | .partialDiv => [.nat]
    | .writeOneRetTrue => [.bool]
    | .loadSlot0 => [.nat]
  effects
    | .writeOneRetTrue => [.slot0]
    | .loadSlot0 => [.slot0]
    | _ => []

abbrev Val : Ty → Type
  | .nat => Nat
  | .bool => Bool

instance : DecidableEq sig.Op := inferInstanceAs (DecidableEq Op)

abbrev Part (_ : Eff) := Nat

def mkNat (n : Nat) : Tagged Val := ⟨.nat, n⟩
def mkBool (b : Bool) : Tagged Val := ⟨.bool, b⟩

def asBool : Tagged Val → Option Bool
  | ⟨.bool, b⟩ => some b
  | ⟨.nat, _⟩ => none

theorem asBool_law : Region.BoolSem (Val := Val) .bool asBool := by
  intro v hv
  rcases v with ⟨t, x⟩
  cases hv
  exact ⟨x, rfl⟩

/-- Concrete semantics where `opA..op2` are distinct pure functions (total),
`partialDiv` is partial (returns `none` on divisor 0!), and `writeOneRetTrue`/`loadSlot0`
touch `slot0`. -/
def opSem : OpSem sig Val Part where
  eval
    | .opA, [⟨.nat, x⟩], [] => some ([mkNat (x + 10)], [])
    | .opB, [⟨.nat, x⟩], [] => some ([mkNat (x + 20)], [])
    | .opC, [⟨.nat, x⟩], [] => some ([mkNat (x + 30)], [])
    | .op1, [⟨.nat, x⟩], [] => some ([mkNat (x * 2)], [])
    | .op2, [⟨.nat, x⟩], [] => some ([mkNat (x * 3)], [])
    | .const0, [], [] => some ([mkNat 0], [])
    | .isNonZero, [⟨.nat, y⟩], [] => some ([mkBool (decide (y ≠ 0))], [])
    | .partialDiv, [⟨.nat, x⟩, ⟨.nat, y⟩], [] =>
        if y = 0 then none else some ([mkNat (x / y)], [])
    | .writeOneRetTrue, [], [⟨.slot0, _⟩] => some ([mkBool true], [⟨.slot0, 1⟩])
    | .loadSlot0, [], [⟨.slot0, v⟩] => some ([mkNat v], [⟨.slot0, v⟩])
    | _, _, _ => none

theorem opSem_lawful : opSem.Lawful where
  out_typed o args fp outs fp' _ he := by
    unfold opSem at he; dsimp only at he; split at he
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · split at he
      · cases he
      · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩
    · cases he
  footprint_sub o args fp outs fp' he p hp := by
    unfold opSem at he; dsimp only at he; split at he
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · split at he
      · cases he
      · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; simp [sig] at hp ⊢
    · injection he with h; injection h with _ h; subst h; simp [sig] at hp ⊢
    · cases he
  footprint_nodup o args fp outs fp' he := by
    unfold opSem at he; dsimp only at he; split at he
    · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · split at he
      · cases he
      · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · injection he with h; injection h with _ h; subst h; simp
    · cases he
  footprint_complete o args fp outs fp' he e heff := by
    unfold opSem at he; dsimp only at he; split at he
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · cases e
      injection he with h; injection h with _ h; subst h
      exact ⟨1, List.mem_cons_self ..⟩
    · cases e
      injection he with h; injection h with _ h; subst h
      exact ⟨_, List.mem_cons_self ..⟩
    · cases he

/-- Total pure variant of `opSem` (where `partialDiv` returns `0` on divisor `0`, matching
EVM total `DIV`, used to exercise `TotalPure` speculative soundness on Figs. 3.1 & 3.2). -/
def totalOpSem : OpSem sig Val Part where
  eval
    | .opA, [⟨.nat, x⟩], [] => some ([mkNat (x + 10)], [])
    | .opB, [⟨.nat, x⟩], [] => some ([mkNat (x + 20)], [])
    | .opC, [⟨.nat, x⟩], [] => some ([mkNat (x + 30)], [])
    | .op1, [⟨.nat, x⟩], [] => some ([mkNat (x * 2)], [])
    | .op2, [⟨.nat, x⟩], [] => some ([mkNat (x * 3)], [])
    | .const0, [], [] => some ([mkNat 0], [])
    | .isNonZero, [⟨.nat, y⟩], [] => some ([mkBool (decide (y ≠ 0))], [])
    | .partialDiv, [⟨.nat, x⟩, ⟨.nat, y⟩], [] => some ([mkNat (x / y)], [])
    | .writeOneRetTrue, [], [⟨.slot0, _⟩] => some ([mkBool true], [⟨.slot0, 1⟩])
    | .loadSlot0, [], [⟨.slot0, v⟩] => some ([mkNat v], [⟨.slot0, v⟩])
    | _, _, _ => none

theorem totalOpSem_lawful : totalOpSem.Lawful where
  out_typed o args fp outs fp' _ he := by
    unfold totalOpSem at he; dsimp only at he; split at he
    all_goals try (injection he with h; injection h with h _; subst h; exact ⟨rfl, trivial⟩)
    cases he
  footprint_sub o args fp outs fp' he p hp := by
    unfold totalOpSem at he; dsimp only at he; split at he
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; cases hp
    · injection he with h; injection h with _ h; subst h; simp [sig] at hp ⊢
    · injection he with h; injection h with _ h; subst h; simp [sig] at hp ⊢
    · cases he
  footprint_nodup o args fp outs fp' he := by
    unfold totalOpSem at he; dsimp only at he; split at he
    all_goals try (injection he with h; injection h with _ h; subst h; simp)
    cases he
  footprint_complete o args fp outs fp' he e heff := by
    unfold totalOpSem at he; dsimp only at he; split at he
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · simp [sig] at heff
    · cases e
      injection he with h; injection h with _ h; subst h
      exact ⟨1, List.mem_cons_self ..⟩
    · cases e
      injection he with h; injection h with _ h; subst h
      exact ⟨_, List.mem_cons_self ..⟩
    · cases he

theorem totalOpSem_totalPure : Region.TotalPure totalOpSem := by
  intro o args hpure hty
  cases o with
  | writeOneRetTrue => simp [sig] at hpure
  | loadSlot0 => simp [sig] at hpure
  | const0 =>
    cases args with
    | nil => exact ⟨[mkNat 0], rfl⟩
    | cons _ _ => cases hty
  | opA | opB | opC | op1 | op2 | isNonZero =>
    rcases args with _ | ⟨⟨t, x⟩, rest⟩
    · cases hty
    · cases rest with
      | cons _ _ => cases hty.2
      | nil =>
        rcases hty with ⟨ht, _⟩
        dsimp [sig] at ht; subst ht
        exact ⟨_, rfl⟩
  | partialDiv =>
    rcases args with _ | ⟨⟨t1, x⟩, rest1⟩
    · cases hty
    · rcases rest1 with _ | ⟨⟨t2, y⟩, rest2⟩
      · cases hty.2
      · cases rest2 with
        | cons _ _ => cases hty.2.2
        | nil =>
          rcases hty with ⟨ht1, ht2, _⟩
          dsimp [sig] at ht1 ht2; subst ht1; subst ht2
          exact ⟨[mkNat (x / y)], rfl⟩

/-- Helper: count dynamic executions of `o` across `(P, Q) ∈ [(T,T), (T,F), (F,T), (F,F)]`. -/
def dynCountsPQ (w : WiringDiagram sig) (o : Op) : List (Option Nat) :=
  [(true, true), (true, false), (false, true), (false, false)].map fun (p, q) =>
    match w.exec totalOpSem asBool (w.boxes.length + 1) 0 [mkBool p, mkBool q, mkNat 5] (fun _ => 0) with
    | none => none
    | some (_, _, _, log) => some (w.dynamicOpCount log o)

/-! ### Check 1: Lawrence Figure 3.1 — Exclusive Redundancy (`r = P ? (Q ? B : A) : A`) -/

/-- ONE canonical un-sequentialized Layer 1 RVSDG for Lawrence Figure 3.1:
- Inputs: `arg 0 = P : bool`, `arg 1 = Q : bool`, `arg 2 = x : nat`
- Node 0: `A = opA(x)`
- Node 1: `B = opB(x)`
- Node 2: `g2 = select(Q, [B], [A])`
- Node 3: `g1 = select(P, [g2], [A])`
- Output: `[g1]` -/
def fig31Region : Region sig :=
  .mk
    [.bool, .bool, .nat]
    []
    [ .op .opA [.arg 2] []
    , .op .opB [.arg 2] []
    , .select [.nat] (.arg 1) [.res 1 0] [.res 0 0]
    , .select [.nat] (.arg 0) [.res 2 0] [.res 0 0] ]
    [.res 3 0]
    []

def fig31SpecPlan : Plan sig := (fig31Region.buildPlan (.speculative [0])).getD ⟨[], .exit []⟩
def fig31DupPlan  : Plan sig := (fig31Region.buildPlan (.duplicating)).getD ⟨[], .exit []⟩
def fig31NeedPlan : Plan sig := (fig31Region.buildPlan (.callByNeed)).getD ⟨[], .exit []⟩

-- All 3 plans are produced by `buildPlan` and statically certified by `Plan.verify`!
example : fig31Region.buildPlan (.speculative [0]) = some fig31SpecPlan := rfl
example : fig31Region.buildPlan (.duplicating)     = some fig31DupPlan  := rfl
example : fig31Region.buildPlan (.callByNeed)      = some fig31NeedPlan := rfl

example : fig31SpecPlan.verify fig31Region true  = true  := rfl
example : fig31SpecPlan.verify fig31Region false = false := rfl  -- speculates `A`!
example : fig31DupPlan.verify  fig31Region false = true  := rfl
example : fig31NeedPlan.verify fig31Region false = true  := rfl

-- Lawrence Table 3.1 (Exclusive Redundancy, Fig. 3.1(b) / 3.1(c) / 3.5(b)) verified by `rfl`:
-- Speculative (Fig. 3.1(b)): 1 static `A`, 4 boxes total, dynamic `A` = [1, 1, 1, 1]
example : (fig31SpecPlan.toWiring fig31Region .bool).map (fun w =>
    (w.staticBoxCount, w.staticCountOf .opA, dynCountsPQ w .opA)) =
    some (4, 1, [some 1, some 1, some 1, some 1]) := rfl

-- Duplicating (Fig. 3.1(c)): 2 static `A`, 5 boxes total, dynamic `A` = [0, 1, 1, 1]
example : (fig31DupPlan.toWiring fig31Region .bool).map (fun w =>
    (w.staticBoxCount, w.staticCountOf .opA, dynCountsPQ w .opA)) =
    some (5, 2, [some 0, some 1, some 1, some 1]) := rfl

-- Call-by-need + `∇` tail sharing (Fig. 3.5(b)): 1 static `A`, 4 boxes total, dynamic `A` = [0, 1, 1, 1]!
example : (fig31NeedPlan.toWiring fig31Region .bool).map (fun w =>
    (w.staticBoxCount, w.staticCountOf .opA, dynCountsPQ w .opA)) =
    some (4, 1, [some 0, some 1, some 1, some 1]) := rfl

theorem fig31Region_wf : fig31Region.WellFormedSelect .bool where
  opOrSelect u nd h := by
    match u with
    | 0 | 1 => simp [fig31Region] at h; subst h; left; exact ⟨_, _, _, rfl⟩
    | 2 | 3 => simp [fig31Region] at h; subst h; right; exact ⟨_, _, _, _, rfl⟩
    | _ + 4 => simp [fig31Region] at h
  inEffs_nodup := by decide
  outEffs_keys := rfl
  outVals_typed ref href := by simp [fig31Region] at href; subst href; rfl
  outEffs_produced p hp := by simp [fig31Region] at hp
  op_wf u o vs es h := by
    match u with
    | 0 | 1 =>
      simp [fig31Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide, rfl, rfl, fun _ hp => nomatch hp⟩
    | 2 | 3 | _ + 4 => simp [fig31Region] at h
  select_wf u outTys c ts fs h := by
    match u with
    | 0 | 1 | _ + 4 => simp [fig31Region] at h
    | 2 | 3 => simp [fig31Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  eff_linear_nodes u₁ _ _ _ _ _ _ _ _ _ h₁ _ hm₁ _ := by
    match u₁ with
    | 0 | 1 => simp [fig31Region] at h₁; rcases h₁ with ⟨_, _, rfl⟩; cases hm₁
    | 2 | 3 | _ + 4 => simp [fig31Region] at h₁
  eff_linear_exit u _ _ _ _ _ h hm _ := by
    match u with
    | 0 | 1 => simp [fig31Region] at h; rcases h with ⟨_, _, rfl⟩; cases hm
    | 2 | 3 | _ + 4 => simp [fig31Region] at h
  acyclic := by
    refine ⟨[0, 1, 2, 3], by decide, fun u => by
      match u with | 0 | 1 | 2 | 3 => simp [fig31Region] | _ + 4 => simp [fig31Region], ?_⟩
    intro i j u v nd hi hj hnd hdep
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 1, 0 | 1, 1 | 1, 2 | 1, 3
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
      simp at hi hj; subst hi; subst hj
      simp [fig31Region] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
      try omega
    | _ + 4, _ => simp at hi
    | _, _ + 4 => simp at hj

theorem fig31Region_eval (p q : Bool) (x : Nat) (s : State Part) :
    fig31Region.EvalSelect totalOpSem asBool [mkBool p, mkBool q, mkNat x] s
      [mkNat (if p then (if q then x + 20 else x + 10) else x + 10)] s := by
  refine ⟨{
    valOf := fun
      | .arg 0 => some (mkBool p)
      | .arg 1 => some (mkBool q)
      | .arg 2 => some (mkNat x)
      | .res 0 0 => some (mkNat (x + 10))
      | .res 1 0 => some (mkNat (x + 20))
      | .res 2 0 => some (mkNat (if q then x + 20 else x + 10))
      | .res 3 0 => some (mkNat (if p then (if q then x + 20 else x + 10) else x + 10))
      | _ => none
    effOf := fun _ _ => none
    arg_eq := fun i hi => by
      match i with | 0 | 1 | 2 => rfl | _ + 3 => simp at hi; omega
    entry_eq := fun _ he => by simp [fig31Region] at he
    op_eq := fun u o vs es h _ => by
      match u with
      | 0 =>
        simp [fig31Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat x], [], [mkNat (x + 10)], [], rfl, rfl, rfl,
          fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 1 =>
        simp [fig31Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat x], [], [mkNat (x + 20)], [], rfl, rfl, rfl,
          fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 2 | 3 | _ + 4 => simp [fig31Region] at h
    select_eq := fun u outTys c ts fs h _ => by
      match u with
      | 0 | 1 | _ + 4 => simp [fig31Region] at h
      | 2 =>
        simp [fig31Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool q, q, rfl, rfl, ?_, ?_⟩
        · intro hq; subst hq; exact ⟨[mkNat (x + 20)], rfl, fun k => by cases k <;> rfl⟩
        · intro hq; subst hq; exact ⟨[mkNat (x + 10)], rfl, fun k => by cases k <;> rfl⟩
      | 3 =>
        simp [fig31Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool p, p, rfl, rfl, ?_, ?_⟩
        · intro hp; subst hp
          exact ⟨[mkNat (if q then x + 20 else x + 10)], rfl, fun k => by cases k <;> rfl⟩
        · intro hp; subst hp; exact ⟨[mkNat (x + 10)], rfl, fun k => by cases k <;> rfl⟩
  }, rfl, fun _ _ h => by simp [fig31Region] at h, fun _ _ => rfl⟩

/-- Universal soundness of ALL THREE Figure 3.1 Layer 2 realizations (speculative, duplicating,
and call-by-need + `∇` tail sharing) for arbitrary inputs `(p, q, x)` and state `s`! -/
theorem fig31_all_strategies_sound (p q : Bool) (x : Nat) (s : State Part) :
    let res := [mkNat (if p then (if q then x + 20 else x + 10) else x + 10)]
    (∃ w, fig31Region.proceduralize .bool (.speculative [0]) = some w ∧
      ∃ log, w.exec totalOpSem asBool (fig31SpecPlan.nodes.length + 1) 0
        [mkBool p, mkBool q, mkNat x] s = some (0, res, s, log)) ∧
    (∃ w, fig31Region.proceduralize .bool (.duplicating) = some w ∧
      ∃ log, w.exec totalOpSem asBool (fig31DupPlan.nodes.length + 1) 0
        [mkBool p, mkBool q, mkNat x] s = some (0, res, s, log)) ∧
    (∃ w, fig31Region.proceduralize .bool (.callByNeed) = some w ∧
      ∃ log, w.exec totalOpSem asBool (fig31NeedPlan.nodes.length + 1) 0
        [mkBool p, mkBool q, mkNat x] s = some (0, res, s, log)) := by
  have hargs : TypedVals fig31Region.inVals [mkBool p, mkBool q, mkNat x] :=
    ⟨rfl, rfl, rfl, trivial⟩
  have heval := fig31Region_eval p q x s
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Region.proceduralize,
      show fig31Region.buildPlan (.speculative [0]) = some fig31SpecPlan from rfl] using
      Plan.verify_sound_speculative totalOpSem totalOpSem_lawful asBool fig31Region_wf
        totalOpSem_totalPure asBool_law (plan := fig31SpecPlan) rfl hargs heval
  · simpa only [Region.proceduralize,
      show fig31Region.buildPlan (.duplicating) = some fig31DupPlan from rfl] using
      Plan.verify_sound_nonstrict totalOpSem totalOpSem_lawful asBool fig31Region_wf
        (plan := fig31DupPlan) rfl hargs heval
  · simpa only [Region.proceduralize,
      show fig31Region.buildPlan (.callByNeed) = some fig31NeedPlan from rfl] using
      Plan.verify_sound_nonstrict totalOpSem totalOpSem_lawful asBool fig31Region_wf
        (plan := fig31NeedPlan) rfl hargs heval

/-! ### Check 2: Lawrence Figure 3.2 — Independent Redundancy (`r1 = Q ? op1(A) : B; r2 = P ? op2(A) : C`) -/

/-- ONE canonical un-sequentialized Layer 1 RVSDG for Lawrence Figure 3.2:
- Inputs: `arg 0 = P : bool`, `arg 1 = Q : bool`, `arg 2 = x : nat`
- Node 0: `A   = opA(x)`
- Node 1: `B   = opB(x)`
- Node 2: `C   = opC(x)`
- Node 3: `t1  = op1(A)`
- Node 4: `t2  = op2(A)`
- Node 5: `r1  = select(Q, [t1], [B])`
- Node 6: `r2  = select(P, [t2], [C])`
- Outputs: `[r1, r2]` -/
def fig32Region : Region sig :=
  .mk
    [.bool, .bool, .nat]
    []
    [ .op .opA [.arg 2] []
    , .op .opB [.arg 2] []
    , .op .opC [.arg 2] []
    , .op .op1 [.res 0 0] []
    , .op .op2 [.res 0 0] []
    , .select [.nat] (.arg 1) [.res 3 0] [.res 1 0]
    , .select [.nat] (.arg 0) [.res 4 0] [.res 2 0] ]
    [.res 5 0, .res 6 0]
    []

def fig32SpecStrat  : Region.Strategy := .speculative [0] (gammaOrder := false) (selectOrder := [5, 6])
def fig32DupStrat   : Region.Strategy := .duplicating (gammaOrder := false) (selectOrder := [5, 6])
def fig32NeedPStrat : Region.Strategy := .callByNeed [6, 5]  -- `γ`-ordering: `P` dominant
def fig32NeedQStrat : Region.Strategy := .callByNeed [5, 6]  -- `γ`-ordering: `Q` dominant

def fig32SpecPlan  : Plan sig := (fig32Region.buildPlan fig32SpecStrat).getD ⟨[], .exit []⟩
def fig32DupPlan   : Plan sig := (fig32Region.buildPlan fig32DupStrat).getD ⟨[], .exit []⟩
def fig32NeedPPlan : Plan sig := (fig32Region.buildPlan fig32NeedPStrat).getD ⟨[], .exit []⟩
def fig32NeedQPlan : Plan sig := (fig32Region.buildPlan fig32NeedQStrat).getD ⟨[], .exit []⟩

example : fig32Region.buildPlan fig32SpecStrat  = some fig32SpecPlan  := rfl
example : fig32Region.buildPlan fig32DupStrat   = some fig32DupPlan   := rfl
example : fig32Region.buildPlan fig32NeedPStrat = some fig32NeedPPlan := rfl
example : fig32Region.buildPlan fig32NeedQStrat = some fig32NeedQPlan := rfl

-- Static certification of all 4 realizations
example : fig32SpecPlan.verify  fig32Region true  = true  := rfl
example : fig32SpecPlan.verify  fig32Region false = false := rfl  -- speculates `A`!
example : fig32DupPlan.verify   fig32Region false = true  := rfl
example : fig32NeedPPlan.verify fig32Region false = true  := rfl
example : fig32NeedQPlan.verify fig32Region false = true  := rfl

-- Lawrence Table 3.1 (Independent Redundancy, Fig. 3.2(b) / 3.2(c) / §3.4.1 `γ`-ordering):
-- Speculative (Fig. 3.2(b)): 7 boxes (`A, Q?, op1, B, P?, op2, C`), 1 static `A`, dynamic `A` = [1, 1, 1, 1]
example : (fig32SpecPlan.toWiring fig32Region .bool).map (fun w =>
    (w.staticBoxCount, w.staticCountOf .opA, dynCountsPQ w .opA)) =
    some (7, 1, [some 1, some 1, some 1, some 1]) := rfl

-- Duplicating (Fig. 3.2(c)): 8 boxes (`Q?, A1, op1, B, P?, A2, op2, C`), 2 static `A`, dynamic `A` = [2, 1, 1, 0]!
example : (fig32DupPlan.toWiring fig32Region .bool).map (fun w =>
    (w.staticBoxCount, w.staticCountOf .opA, dynCountsPQ w .opA)) =
    some (8, 2, [some 2, some 1, some 1, some 0]) := rfl

-- Call-by-need `γ`-ordering (`P` dominant): dynamic `A` = [1, 1, 1, 0] (0–1 on EVERY path!),
-- and downstream `op1`, `op2`, `B`, `C` each appear ONCE (`∇` tail sharing!)
example : (fig32NeedPPlan.toWiring fig32Region .bool).map (fun w =>
    (w.staticCountOf .op1, w.staticCountOf .op2, w.staticCountOf .opB, w.staticCountOf .opC,
     dynCountsPQ w .opA)) =
    some (1, 1, 1, 1, [some 1, some 1, some 1, some 0]) := rfl

-- Call-by-need `γ`-ordering (`Q` dominant): dynamic `A` = [1, 1, 1, 0] (0–1 on EVERY path!)
example : (fig32NeedQPlan.toWiring fig32Region .bool).map (fun w =>
    (w.staticCountOf .op1, w.staticCountOf .op2, w.staticCountOf .opB, w.staticCountOf .opC,
     dynCountsPQ w .opA)) =
    some (1, 1, 1, 1, [some 1, some 1, some 1, some 0]) := rfl

theorem fig32Region_wf : fig32Region.WellFormedSelect .bool where
  opOrSelect u nd h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 => simp [fig32Region] at h; subst h; left; exact ⟨_, _, _, rfl⟩
    | 5 | 6 => simp [fig32Region] at h; subst h; right; exact ⟨_, _, _, _, rfl⟩
    | _ + 7 => simp [fig32Region] at h
  inEffs_nodup := by decide
  outEffs_keys := rfl
  outVals_typed ref href := by
    simp [fig32Region] at href; rcases href with rfl | rfl <;> rfl
  outEffs_produced p hp := by simp [fig32Region] at hp
  op_wf u o vs es h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide, rfl, rfl, fun _ hp => nomatch hp⟩
    | 5 | 6 | _ + 7 => simp [fig32Region] at h
  select_wf u outTys c ts fs h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 | _ + 7 => simp [fig32Region] at h
    | 5 | 6 => simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  eff_linear_nodes u₁ _ _ _ _ _ _ _ _ _ h₁ _ hm₁ _ := by
    match u₁ with
    | 0 | 1 | 2 | 3 | 4 => simp [fig32Region] at h₁; rcases h₁ with ⟨_, _, rfl⟩; cases hm₁
    | 5 | 6 | _ + 7 => simp [fig32Region] at h₁
  eff_linear_exit u _ _ _ _ _ h hm _ := by
    match u with
    | 0 | 1 | 2 | 3 | 4 => simp [fig32Region] at h; rcases h with ⟨_, _, rfl⟩; cases hm
    | 5 | 6 | _ + 7 => simp [fig32Region] at h
  acyclic := by
    refine ⟨[0, 1, 2, 3, 4, 5, 6], by decide, fun u => by
      match u with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [fig32Region]
      | _ + 7 => simp [fig32Region], ?_⟩
    intro i j u v nd hi hj hnd hdep
    have hu_eq : u = i := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp at hi; exact hi.symm
      | _ + 7 => simp at hi
    have hv_eq : v = j := by
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp at hj; exact hj.symm
      | _ + 7 => simp at hj
    subst u; subst v
    match i with
    | 0 | 1 | 2 =>
      simp [fig32Region] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
    | 3 | 4 =>
      simp [fig32Region] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
      subst hdep; decide
    | 5 | 6 =>
      simp [fig32Region] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
      rcases hdep with rfl | rfl <;> decide
    | _ + 7 => simp at hi

theorem fig32Region_eval (p q : Bool) (x : Nat) (s : State Part) :
    fig32Region.EvalSelect totalOpSem asBool [mkBool p, mkBool q, mkNat x] s
      [mkNat (if q then (x + 10) * 2 else x + 20),
       mkNat (if p then (x + 10) * 3 else x + 30)] s := by
  refine ⟨{
    valOf := fun
      | .arg 0 => some (mkBool p)
      | .arg 1 => some (mkBool q)
      | .arg 2 => some (mkNat x)
      | .res 0 0 => some (mkNat (x + 10))
      | .res 1 0 => some (mkNat (x + 20))
      | .res 2 0 => some (mkNat (x + 30))
      | .res 3 0 => some (mkNat ((x + 10) * 2))
      | .res 4 0 => some (mkNat ((x + 10) * 3))
      | .res 5 0 => some (mkNat (if q then (x + 10) * 2 else x + 20))
      | .res 6 0 => some (mkNat (if p then (x + 10) * 3 else x + 30))
      | _ => none
    effOf := fun _ _ => none
    arg_eq := fun i hi => by
      match i with | 0 | 1 | 2 => rfl | _ + 3 => simp at hi; omega
    entry_eq := fun _ he => by simp [fig32Region] at he
    op_eq := fun u o vs es h _ => by
      match u with
      | 0 =>
        simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat x], [], [mkNat (x + 10)], [], rfl, rfl, rfl,
          fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 1 =>
        simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat x], [], [mkNat (x + 20)], [], rfl, rfl, rfl,
          fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 2 =>
        simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat x], [], [mkNat (x + 30)], [], rfl, rfl, rfl,
          fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 3 =>
        simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat (x + 10)], [], [mkNat ((x + 10) * 2)], [], rfl, rfl, rfl,
          fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 4 =>
        simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨[mkNat (x + 10)], [], [mkNat ((x + 10) * 3)], [], rfl, rfl, rfl,
          fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 5 | 6 | _ + 7 => simp [fig32Region] at h
    select_eq := fun u outTys c ts fs h _ => by
      match u with
      | 0 | 1 | 2 | 3 | 4 | _ + 7 => simp [fig32Region] at h
      | 5 =>
        simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool q, q, rfl, rfl, ?_, ?_⟩
        · intro hq; subst hq; exact ⟨[mkNat ((x + 10) * 2)], rfl, fun k => by cases k <;> rfl⟩
        · intro hq; subst hq; exact ⟨[mkNat (x + 20)], rfl, fun k => by cases k <;> rfl⟩
      | 6 =>
        simp [fig32Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool p, p, rfl, rfl, ?_, ?_⟩
        · intro hp; subst hp; exact ⟨[mkNat ((x + 10) * 3)], rfl, fun k => by cases k <;> rfl⟩
        · intro hp; subst hp; exact ⟨[mkNat (x + 30)], rfl, fun k => by cases k <;> rfl⟩
  }, rfl, fun _ _ h => by simp [fig32Region] at h, fun _ _ => rfl⟩

/-- Universal soundness of ALL FOUR Figure 3.2 Layer 2 realizations (speculative, duplicating,
and both `γ`-ordered call-by-need realizations) for arbitrary `(p, q, x, s)`! -/
theorem fig32_all_strategies_sound (p q : Bool) (x : Nat) (s : State Part) :
    let res := [mkNat (if q then (x + 10) * 2 else x + 20),
                mkNat (if p then (x + 10) * 3 else x + 30)]
    (∃ w, fig32Region.proceduralize .bool fig32SpecStrat = some w ∧
      ∃ log, w.exec totalOpSem asBool (fig32SpecPlan.nodes.length + 1) 0
        [mkBool p, mkBool q, mkNat x] s = some (0, res, s, log)) ∧
    (∃ w, fig32Region.proceduralize .bool fig32DupStrat = some w ∧
      ∃ log, w.exec totalOpSem asBool (fig32DupPlan.nodes.length + 1) 0
        [mkBool p, mkBool q, mkNat x] s = some (0, res, s, log)) ∧
    (∃ w, fig32Region.proceduralize .bool fig32NeedPStrat = some w ∧
      ∃ log, w.exec totalOpSem asBool (fig32NeedPPlan.nodes.length + 1) 0
        [mkBool p, mkBool q, mkNat x] s = some (0, res, s, log)) ∧
    (∃ w, fig32Region.proceduralize .bool fig32NeedQStrat = some w ∧
      ∃ log, w.exec totalOpSem asBool (fig32NeedQPlan.nodes.length + 1) 0
        [mkBool p, mkBool q, mkNat x] s = some (0, res, s, log)) := by
  have hargs : TypedVals fig32Region.inVals [mkBool p, mkBool q, mkNat x] :=
    ⟨rfl, rfl, rfl, trivial⟩
  have heval := fig32Region_eval p q x s
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Region.proceduralize,
      show fig32Region.buildPlan fig32SpecStrat = some fig32SpecPlan from rfl] using
      Plan.verify_sound_speculative totalOpSem totalOpSem_lawful asBool fig32Region_wf
        totalOpSem_totalPure asBool_law (plan := fig32SpecPlan) rfl hargs heval
  · simpa only [Region.proceduralize,
      show fig32Region.buildPlan fig32DupStrat = some fig32DupPlan from rfl] using
      Plan.verify_sound_nonstrict totalOpSem totalOpSem_lawful asBool fig32Region_wf
        (plan := fig32DupPlan) rfl hargs heval
  · simpa only [Region.proceduralize,
      show fig32Region.buildPlan fig32NeedPStrat = some fig32NeedPPlan from rfl] using
      Plan.verify_sound_nonstrict totalOpSem totalOpSem_lawful asBool fig32Region_wf
        (plan := fig32NeedPPlan) rfl hargs heval
  · simpa only [Region.proceduralize,
      show fig32Region.buildPlan fig32NeedQStrat = some fig32NeedQPlan from rfl] using
      Plan.verify_sound_nonstrict totalOpSem totalOpSem_lawful asBool fig32Region_wf
        (plan := fig32NeedQPlan) rfl hargs heval

/-! ### Check 3: Partial pure op guard (Lawrence App. B.7 / Stele `div` guarded by `y ≠ 0`) -/

/-- `select(y ≠ 0, [partialDiv(x, y)], [0])` under **partial** `opSem` (where `partialDiv(x, 0) = none`). -/
def safeDivRegion : Region sig :=
  .mk
    [.nat, .nat]
    []
    [ .op .isNonZero [.arg 1] []
    , .op .partialDiv [.arg 0, .arg 1] []
    , .op .const0 [] []
    , .select [.nat] (.res 0 0) [.res 1 0] [.res 2 0] ]
    [.res 3 0]
    []

def safeDivNeedPlan : Plan sig := (safeDivRegion.buildPlan .callByNeed).getD ⟨[], .exit []⟩
def safeDivSpecPlan : Plan sig := (safeDivRegion.buildPlan (.speculative [1])).getD ⟨[], .exit []⟩

-- Call-by-need passes NON-STRICT verification (no `TotalPure` required!), while speculating `partialDiv` fails!
example : safeDivNeedPlan.verify safeDivRegion false = true  := rfl
example : safeDivSpecPlan.verify safeDivRegion false = false := rfl

-- At `y = 0`, call-by-need safely returns `0` (skipping `partialDiv`), whereas speculating `partialDiv` traps (`none`)!
example : (safeDivNeedPlan.toWiring safeDivRegion .bool).bind (fun w =>
    (w.exec opSem asBool 5 0 [mkNat 42, mkNat 0] (fun _ => 0)).map fun r => r.2.1) =
    some [mkNat 0] := rfl

example : (safeDivSpecPlan.toWiring safeDivRegion .bool).bind (fun w =>
    w.exec opSem asBool 5 0 [mkNat 42, mkNat 0] (fun _ => 0)) = none := rfl

theorem safeDivRegion_wf : safeDivRegion.WellFormedSelect .bool where
  opOrSelect u nd h := by
    match u with
    | 0 | 1 | 2 => simp [safeDivRegion] at h; subst h; left; exact ⟨_, _, _, rfl⟩
    | 3 => simp [safeDivRegion] at h; subst h; right; exact ⟨_, _, _, _, rfl⟩
    | _ + 4 => simp [safeDivRegion] at h
  inEffs_nodup := by decide
  outEffs_keys := rfl
  outVals_typed ref href := by simp [safeDivRegion] at href; subst href; rfl
  outEffs_produced p hp := by simp [safeDivRegion] at hp
  op_wf u o vs es h := by
    match u with
    | 0 | 1 | 2 =>
      simp [safeDivRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide, rfl, rfl, fun _ hp => nomatch hp⟩
    | 3 | _ + 4 => simp [safeDivRegion] at h
  select_wf u outTys c ts fs h := by
    match u with
    | 0 | 1 | 2 | _ + 4 => simp [safeDivRegion] at h
    | 3 => simp [safeDivRegion] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  eff_linear_nodes u₁ _ _ _ _ _ _ _ _ _ h₁ _ hm₁ _ := by
    match u₁ with
    | 0 | 1 | 2 => simp [safeDivRegion] at h₁; rcases h₁ with ⟨_, _, rfl⟩; cases hm₁
    | 3 | _ + 4 => simp [safeDivRegion] at h₁
  eff_linear_exit u _ _ _ _ _ h hm _ := by
    match u with
    | 0 | 1 | 2 => simp [safeDivRegion] at h; rcases h with ⟨_, _, rfl⟩; cases hm
    | 3 | _ + 4 => simp [safeDivRegion] at h
  acyclic := by
    refine ⟨[0, 1, 2, 3], by decide, fun u => by
      match u with | 0 | 1 | 2 | 3 => simp [safeDivRegion] | _ + 4 => simp [safeDivRegion], ?_⟩
    intro i j u v nd hi hj hnd hdep
    have hu_eq : u = i := by
      match i with | 0 | 1 | 2 | 3 => simp at hi; exact hi.symm | _ + 4 => simp at hi
    have hv_eq : v = j := by
      match j with | 0 | 1 | 2 | 3 => simp at hj; exact hj.symm | _ + 4 => simp at hj
    subst u; subst v
    match i with
    | 0 | 1 | 2 =>
      simp [safeDivRegion] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
    | 3 =>
      simp [safeDivRegion] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
      rcases hdep with rfl | rfl | rfl <;> decide
    | _ + 4 => simp at hi

/-- Universal non-strict soundness of `safeDivRegion` under PARTIAL `opSem` (NO `TotalPure`!):
works for ALL `x y : Nat`, including `y = 0`! -/
theorem safeDiv_callByNeed_sound (x y : Nat) (s : State Part) :
    ∃ w, safeDivRegion.proceduralize .bool .callByNeed = some w ∧
      ∃ log, w.exec opSem asBool (safeDivNeedPlan.nodes.length + 1) 0 [mkNat x, mkNat y] s =
        some (0, [mkNat (if y = 0 then 0 else x / y)], s, log) := by
  have heval : safeDivRegion.EvalSelect opSem asBool [mkNat x, mkNat y] s
      [mkNat (if y = 0 then 0 else x / y)] s := by
    refine ⟨{
      valOf := fun
        | .arg 0 => some (mkNat x)
        | .arg 1 => some (mkNat y)
        | .res 0 0 => some (mkBool (decide (y ≠ 0)))
        | .res 1 0 => if y = 0 then none else some (mkNat (x / y))
        | .res 2 0 => some (mkNat 0)
        | .res 3 0 => some (mkNat (if y = 0 then 0 else x / y))
        | _ => none
      effOf := fun _ _ => none
      arg_eq := fun i hi => by
        match i with | 0 | 1 => rfl | _ + 2 => simp at hi; omega
      entry_eq := fun _ he => by simp [safeDivRegion] at he
      op_eq := fun u o vs es h hdef => by
        match u with
        | 0 =>
          simp [safeDivRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨[mkNat y], [], [mkBool (decide (y ≠ 0))], [], rfl, rfl, rfl,
            fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
        | 1 =>
          simp [safeDivRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
          have hyne : y ≠ 0 := by
            intro hy0; subst hy0
            rcases hdef with hc | ⟨p, hp⟩
            · exact hc rfl
            · cases p <;> simp at hp
          refine ⟨[mkNat x, mkNat y], [], [mkNat (x / y)], [], rfl, rfl, ?_, ?_, fun _ _ hp => nomatch hp⟩
          · simp [opSem, mkNat, hyne]
          · intro k; cases k <;> simp [hyne]
        | 2 =>
          simp [safeDivRegion] at h; rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨[], [], [mkNat 0], [], rfl, rfl, rfl,
            fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
        | 3 | _ + 4 => simp [safeDivRegion] at h
      select_eq := fun u outTys c ts fs h _ => by
        match u with
        | 0 | 1 | 2 | _ + 4 => simp [safeDivRegion] at h
        | 3 =>
          simp [safeDivRegion] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
          refine ⟨mkBool (decide (y ≠ 0)), decide (y ≠ 0), rfl, rfl, ?_, ?_⟩
          · intro htrue
            have hyne : y ≠ 0 := of_decide_eq_true htrue
            refine ⟨[mkNat (x / y)], ?_, fun k => by cases k <;> simp [hyne]⟩
            simp [hyne, pure]
          · intro hfalse
            have hy0 : y = 0 := Classical.not_not.mp (of_decide_eq_false hfalse)
            subst hy0
            exact ⟨[mkNat 0], rfl, fun k => by cases k <;> rfl⟩
    }, rfl, fun _ _ h => by simp [safeDivRegion] at h, fun _ _ => rfl⟩
  have hargs : TypedVals safeDivRegion.inVals [mkNat x, mkNat y] := ⟨rfl, rfl, trivial⟩
  simpa only [Region.proceduralize,
    show safeDivRegion.buildPlan .callByNeed = some safeDivNeedPlan from rfl] using
    Plan.verify_sound_nonstrict opSem opSem_lawful asBool safeDivRegion_wf
      (plan := safeDivNeedPlan) rfl hargs heval

/-! ### Check 4: `NOTES.md` N3 Negative Check (State-writing `P` vs State-reading `h`) -/

/-- Region where node 0 (`writeOneRetTrue`) writes `slot0 := 1` and returns `true`, and
node 1 (`loadSlot0`) reads `slot0` AFTER node 0 via the linear `Eff` token `(.slot0, .after 0 .slot0)`. -/
def n3Region : Region sig :=
  .mk
    []
    [.slot0]
    [ .op .writeOneRetTrue [] [(.slot0, .entry .slot0)]
    , .op .loadSlot0 [] [(.slot0, .after 0 .slot0)]
    , .select [.nat] (.res 0 0) [.res 1 0] [.res 1 0] ]
    [.res 2 0]
    [(.slot0, .after 1 .slot0)]

/-- Attempting to hoist effectful `loadSlot0` (node 1) via `Strategy.speculative [1]` is ignored
by `buildPlan`, which preserves the linear effect order (`writeOneRetTrue` THEN `loadSlot0`)! -/
def n3ValidPlan : Plan sig := (n3Region.buildPlan (.speculative [1])).getD ⟨[], .exit []⟩

example : n3Region.buildPlan (.speculative [1]) = some n3ValidPlan := rfl
example : n3ValidPlan.verify n3Region true = true := rfl

/-- Executing `n3ValidPlan` from initial `slot0 = 99` returns `1` and final `slot0 = 1`. -/
example : (n3ValidPlan.toWiring n3Region .bool).bind (fun w =>
    (w.exec opSem asBool 5 0 [] (fun _ => 99)).map fun (c, vs, s', log) =>
      (c, vs, s' .slot0, w.executedOps log)) =
    some (0, [mkNat 1], 1, [.writeOneRetTrue, .loadSlot0]) := rfl

/-- Bogus plan moving `loadSlot0` BEFORE `writeOneRetTrue`:
1. Produces a DIFFERENT return value (`99` instead of `1`) despite the EXACT SAME final store (`slot0 = 1`)!
2. Is REJECTED by `Plan.verify` even with `allowSpec = true`! -/
def n3BogusPlan : Plan sig :=
  ⟨[ .op 0 (.exit [.res 1 0])          -- node 0: writeOneRetTrue → exit [loadSlot0]
   , .op 1 (.node 0 []) ],             -- node 1: loadSlot0 → node 0 (INVALID effect reorder!)
   .node 1 []⟩

example : n3BogusPlan.verify n3Region true = false := rfl

example : (n3BogusPlan.toWiring n3Region .bool).bind (fun w =>
    (w.exec opSem asBool 5 0 [] (fun _ => 99)).map fun (c, vs, s', log) =>
      (c, vs, s' .slot0, w.executedOps log)) =
    some (0, [mkNat 99], 1, [.loadSlot0, .writeOneRetTrue]) := rfl

/-! ### Check 5: Axiom Audit (every executable M2 declaration is 100% axiom-free!) -/

/-- info: 'Sonatina.Demand.conj' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Demand.conj

/-- info: 'Sonatina.Demand.simplify' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Demand.simplify

/-- info: 'Sonatina.Region.topoSort' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.topoSort

/-- info: 'Sonatina.Region.computeDemand' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.computeDemand

/-- info: 'Sonatina.Plan.computeLive' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Plan.computeLive

/-- info: 'Sonatina.Plan.toWiring' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Plan.toWiring

/-- info: 'Sonatina.Region.buildPlan' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.buildPlan

/-- info: 'Sonatina.Region.proceduralize' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.proceduralize

/-- info: 'Sonatina.Plan.checkWF' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Plan.checkWF

/-- info: 'Sonatina.Plan.verify' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Plan.verify

/-- info: 'Sonatina.WiringDiagram.executedOps' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.executedOps

/-- info: 'Sonatina.WiringDiagram.dynamicOpCount' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.dynamicOpCount

/-- info: 'Sonatina.WiringDiagram.staticCountOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.staticCountOf

end Sonatina.Checks.M2
