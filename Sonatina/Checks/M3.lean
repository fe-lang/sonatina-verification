import Sonatina.Certify
import Sonatina.Cost

/-!
# Milestone M3 Checks — Sharing, Bypassing, Observation N2, and Machine Cost Comparison

Validates all Milestone M3 exit criteria from `ARCHITECTURE.md` and `NOTES.md`:
1. **Lawrence Figure 5.2 (Operator sharing on different operands)**:
   ONE unordered Layer 1 RVSDG `if P then op(X) else if Q then op(Y) else Z` emitting both:
   - Unshared 5.2(b) (`7` boxes, `5` non-test ops, `2` static `op`s), and
   - Operator-shared 5.2(a) (`6` boxes, `4` non-test ops, `1` static `op` shared via `∇` across
     `X` and `Y`).
   Both certified universally sound via `certifyPure` (non-strict, without `TotalPure`).
2. **Lawrence Figure 5.6 (Reuse sharing followed by tail sharing)**:
   ONE unordered Layer 1 RVSDG `if P then f(g(h(x))) else f(g'(h(x)))` emitting both:
   - Unshared (`7` boxes, `4` dynamic calls including test), and
   - Shared (`5` boxes: `h, P?, g, g', f`; `4` dynamic calls including test).
   Both certified universally sound via `certifyPure` (non-strict!).
3. **Lawrence Figure 5.7 (Incompatible sharing opportunities, speculation, and `Para_×` bypass)**:
   ONE unordered Layer 1 RVSDG `if P1 then (A, X) else if P2 then (B, X) else (A, Y)` emitting
   ALL **5 native arrangements** from `NOTES.md` (`5.7(a)` share `X`, `5.7(a)` share `A`,
   `5.7(b)` speculative reuse, `5.7(c)` 2 moves, `5.7(c)` shared move) PLUS the **6th `Para_×`
   multi-case bypass realization** (`4` static ops, `2/2/2` dynamic ops, `1` two-case bypass tag,
   ZERO duplication, ZERO speculation).
   Reproduces every single cell of `NOTES.md`'s register-machine table via `regStaticCost` /
   `regPathCost`, and certifies all 6 realizations universally sound.
4. **Parameterized EVM stack-machine cost comparison on Figure 5.7**:
   Demonstrates that under a cheap-op EVM model (`1` byte / `3` gas ops), duplication (`5.7(a)`)
   beats `Para_×` on both deployment bytes and worst-case gas, whereas under a heavy-op EVM
   model (`30` bytes / `50` gas ops), `Para_×` beats `5.7(a)` on deployment bytes AND beats
   `5.7(b)`/`5.7(c)` on worst-case gas — proving why Layer 1 remains uncommitted.
5. **Formal `NOTES.md` Observation N2 obstruction**:
   Instantiates `WiringDiagram.untagged_four_op_obstruction` on the Figure 5.7 signature and
   contrasts it with `fig57ParaBypass` (which breaks the obstruction solely by relaxing
   `IsUntagged` via its 2-case `Para_×` bypass).
6. **Axiom audit**: Every executable M3 verifier and cost-model declaration depends on ZERO axioms.
-/

set_option autoImplicit false

namespace Sonatina.Checks.M3

/-! ### Typed signature, semantics, and `MoveLaw` -/

inductive Ty where
  | nat
  | bool
  deriving DecidableEq, Repr

inductive Op where
  | opA
  | opB
  | opX
  | opY
  | opZ
  | opShared
  | opH
  | opG
  | opG'
  | opF
  | mov
  deriving DecidableEq, Repr

def sig : Signature Ty Empty where
  Op := Op
  inVals _ := [.nat]
  outVals _ := [.nat]
  effects _ := []

abbrev Val : Ty → Type
  | .nat => Nat
  | .bool => Bool

instance : DecidableEq sig.Op := inferInstanceAs (DecidableEq Op)

abbrev Part (_ : Empty) := Unit

def emptyState : State Part := fun e => nomatch e

def mkNat (n : Nat) : Tagged Val := ⟨.nat, n⟩
def mkBool (b : Bool) : Tagged Val := ⟨.bool, b⟩

def asBool : Tagged Val → Option Bool
  | ⟨.bool, b⟩ => some b
  | ⟨.nat, _⟩ => none

def isMove : sig.Op → Bool
  | .mov => true
  | .opA => false
  | .opB => false
  | .opX => false
  | .opY => false
  | .opZ => false
  | .opShared => false
  | .opH => false
  | .opG => false
  | .opG' => false
  | .opF => false

def evalOpNat : Op → Nat → Nat
  | .opA, x => x + 1
  | .opB, x => x + 2
  | .opX, x => x + 10
  | .opY, x => x + 20
  | .opZ, x => x + 30
  | .opShared, x => x * 3 + 7
  | .opH, x => x + 100
  | .opG, x => x * 2
  | .opG', x => x * 5
  | .opF, x => x + 1000
  | .mov, x => x

def opSem : OpSem sig Val Part where
  eval o args fp :=
    match args, fp with
    | [⟨.nat, x⟩], [] => some ([mkNat (evalOpNat o x)], [])
    | _, _ => none

theorem opSem_lawful : opSem.Lawful where
  out_typed o vIn fpIn vOut fpOut _ h := by
    unfold opSem at h; dsimp only at h
    split at h
    · injection h with h1; injection h1 with h1 _; subst h1; exact ⟨rfl, trivial⟩
    · cases h
  footprint_sub o vIn fpIn vOut fpOut h p hp := by
    unfold opSem at h; dsimp only at h
    split at h
    · injection h with h1; injection h1 with _ h1; subst h1; cases hp
    · cases h
  footprint_nodup o vIn fpIn vOut fpOut h := by
    unfold opSem at h; dsimp only at h
    split at h
    · injection h with h1; injection h1 with _ h1; subst h1; simp
    · cases h
  footprint_complete o vIn fpIn vOut fpOut _ e heff := by
    cases e

theorem opSem_totalPure : Region.TotalPure opSem := by
  intro o vIn _ htyped
  cases vIn with
  | nil => simp [sig, TypedVals] at htyped
  | cons a as =>
    cases as with
    | cons _ _ => simp [sig, TypedVals] at htyped
    | nil =>
      rcases a with ⟨t, x⟩
      simp [sig, TypedVals] at htyped
      subst htyped
      exact ⟨[mkNat (evalOpNat o x)], rfl⟩

theorem asBool_law : Region.BoolSem (Val := Val) .bool asBool := by
  intro v hv
  rcases v with ⟨t, x⟩
  cases hv
  exact ⟨x, rfl⟩

theorem opSem_moveLaw : WiringDiagram.MoveLaw opSem isMove := by
  intro o hmv
  cases o with
  | mov =>
    refine ⟨rfl, fun v hty => ?_⟩
    rcases v with ⟨t, x⟩
    simp [sig, TypedVals] at hty
    subst hty
    rfl
  | opA | opB | opX | opY | opZ | opShared | opH | opG | opG' | opF =>
    simp [isMove] at hmv

/-! ### Helper to extract concrete execution log for cost checks -/

private def execLog (w : WiringDiagram sig) (args : List (Tagged Val)) : List Nat :=
  match w.exec opSem asBool 20 0 args emptyState with
  | none => []
  | some (_, _, _, log) => log

private def max3 (a b c : Nat) : Nat :=
  if a ≥ b then (if a ≥ c then a else c) else (if b ≥ c then b else c)

/-! ### Check 1: Lawrence Figure 5.2 (`if P then op(X) else if Q then op(Y) else Z`) -/

/-- Single unordered Layer 1 RVSDG for Lawrence Figure 5.2:
`inVals = [P, Q, x]`, `outVals = [P ? op(X(x)) : (Q ? op(Y(x)) : Z(x))]`. -/
def fig52Region : Region sig :=
  .mk
    [.bool, .bool, .nat]
    []
    [ .op .opX [.arg 2] []                              -- 0: X(x)
    , .op .opShared [.res 0 0] []                       -- 1: op(X(x))
    , .op .opY [.arg 2] []                              -- 2: Y(x)
    , .op .opShared [.res 2 0] []                       -- 3: op(Y(x))
    , .op .opZ [.arg 2] []                              -- 4: Z(x)
    , .select [.nat] (.arg 1) [.res 3 0] [.res 4 0]     -- 5: Q ? op(Y(x)) : Z(x)
    , .select [.nat] (.arg 0) [.res 1 0] [.res 5 0]     -- 6: P ? op(X(x)) : (5)
    ]
    [.res 6 0]
    []

/-- Figure 5.2(b): Unshared realization (7 boxes: 2 tests, 5 non-test ops, 2 static `opShared`). -/
def fig52Unshared : WiringDiagram sig :=
  { outerIn  := [[.bool, .bool, .nat]]
    outerOut := [[.nat]]
    boxes :=
      [ { kind := .branch .bool, bypass := [[.bool, .nat]] }   -- 0: P? (bp: [Q, x])
      , { kind := .op .opX, bypass := [[]] }                   -- 1: X(x)
      , { kind := .op .opShared, bypass := [[]] }              -- 2: op₁(X)
      , { kind := .branch .bool, bypass := [[.nat]] }          -- 3: Q? (bp: [x])
      , { kind := .op .opY, bypass := [[]] }                   -- 4: Y(x)
      , { kind := .op .opShared, bypass := [[]] }              -- 5: op₂(Y)
      , { kind := .op .opZ, bypass := [[]] }                   -- 6: Z(x)
      ]
    entry := [some ⟨.box 0 0 0, [1, 2, 0]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [1]⟩, some ⟨.box 3 0 0, [1, 0]⟩]
      , [some ⟨.box 2 0 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      , [some ⟨.box 4 0 0, [0]⟩, some ⟨.box 6 0 0, [0]⟩]
      , [some ⟨.box 5 0 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      ] }

/-- Figure 5.2(a): Operator-shared realization via `∇` on different operands `X` vs `Y`
(6 boxes: 2 tests, 4 non-test ops, **1** static `opShared`!). -/
def fig52Shared : WiringDiagram sig :=
  { outerIn  := [[.bool, .bool, .nat]]
    outerOut := [[.nat]]
    boxes :=
      [ { kind := .branch .bool, bypass := [[.bool, .nat]] }   -- 0: P? (bp: [Q, x])
      , { kind := .op .opX, bypass := [[]] }                   -- 1: X(x)
      , { kind := .branch .bool, bypass := [[.nat]] }          -- 2: Q? (bp: [x])
      , { kind := .op .opY, bypass := [[]] }                   -- 3: Y(x)
      , { kind := .op .opShared, bypass := [[]] }              -- 4: shared op(X or Y)
      , { kind := .op .opZ, bypass := [[]] }                   -- 5: Z(x)
      ]
    entry := [some ⟨.box 0 0 0, [1, 2, 0]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [1]⟩, some ⟨.box 2 0 0, [1, 0]⟩]
      , [some ⟨.box 4 0 0, [0]⟩]
      , [some ⟨.box 3 0 0, [0]⟩, some ⟨.box 5 0 0, [0]⟩]
      , [some ⟨.box 4 0 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      ] }

example : fig52Unshared.certifyPure fig52Region isMove 10 false = true := rfl
example : fig52Shared.certifyPure fig52Region isMove 10 false = true := rfl

-- Register-machine cost comparison for Fig. 5.2 (5.2(b) unshared vs 5.2(a) shared):
example : fig52Unshared.regStaticCost isMove =
    { staticBoxes := 7, staticTests := 2, staticNonTestOps := 5, staticMoves := 0
      peakLiveValues := 3, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : fig52Shared.regStaticCost isMove =
    { staticBoxes := 6, staticTests := 2, staticNonTestOps := 4, staticMoves := 0
      peakLiveValues := 3, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : fig52Unshared.staticCountOf .opShared = 2 := rfl
example : fig52Shared.staticCountOf .opShared = 1 := rfl
-- Dynamic non-test ops on T / FT / FF are identical (2 / 2 / 1):
example : (fig52Shared.regPathCost isMove (execLog fig52Shared [mkBool true, mkBool false, mkNat 5])).dynNonTestOps = 2 := rfl
example : (fig52Shared.regPathCost isMove (execLog fig52Shared [mkBool false, mkBool true, mkNat 5])).dynNonTestOps = 2 := rfl
example : (fig52Shared.regPathCost isMove (execLog fig52Shared [mkBool false, mkBool false, mkNat 5])).dynNonTestOps = 1 := rfl

theorem fig52Region_wf : fig52Region.WellFormedSelect .bool where
  opOrSelect u nd h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 => simp [fig52Region] at h; subst h; exact Or.inl ⟨_, _, _, rfl⟩
    | 5 | 6 => simp [fig52Region] at h; subst h; exact Or.inr ⟨_, _, _, _, rfl⟩
    | _ + 7 => simp [fig52Region] at h
  inEffs_nodup := by decide
  outEffs_keys := rfl
  outVals_typed ref href := by simp [fig52Region] at href; subst href; rfl
  outEffs_produced p hp := by simp [fig52Region] at hp
  op_wf u o vs es h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [fig52Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide, rfl, rfl, fun _ hp => nomatch hp⟩
    | 5 | 6 | _ + 7 => simp [fig52Region] at h
  select_wf u outTys c ts fs h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 | _ + 7 => simp [fig52Region] at h
    | 5 | 6 => simp [fig52Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  eff_linear_nodes u₁ _ _ _ _ _ _ _ _ _ h₁ _ hm₁ _ := by
    match u₁ with
    | 0 | 1 | 2 | 3 | 4 => simp [fig52Region] at h₁; rcases h₁ with ⟨_, _, rfl⟩; cases hm₁
    | 5 | 6 | _ + 7 => simp [fig52Region] at h₁
  eff_linear_exit u _ _ _ _ _ h hm _ := by
    match u with
    | 0 | 1 | 2 | 3 | 4 => simp [fig52Region] at h; rcases h with ⟨_, _, rfl⟩; cases hm
    | 5 | 6 | _ + 7 => simp [fig52Region] at h
  acyclic := by
    refine ⟨[0, 1, 2, 3, 4, 5, 6], by decide, fun u => by
      match u with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [fig52Region]
      | _ + 7 => simp [fig52Region], ?_⟩
    intro i j u v nd hi hj hnd hdep
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, 6
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, 6
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, 6
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, 6
    | 6, 0 | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 | 6, 6 =>
      simp at hi hj; subst hi; subst hj
      simp [fig52Region] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
      try omega
    | _ + 7, _ => simp at hi
    | _, _ + 7 => simp at hj

theorem fig52Region_eval (p q : Bool) (x : Nat) (s : State Part) :
    fig52Region.EvalSelect opSem asBool [mkBool p, mkBool q, mkNat x] s
      [mkNat (if p then evalOpNat .opShared (evalOpNat .opX x)
              else if q then evalOpNat .opShared (evalOpNat .opY x)
              else evalOpNat .opZ x)] s := by
  refine ⟨{
    valOf := fun
      | .arg 0 => some (mkBool p)
      | .arg 1 => some (mkBool q)
      | .arg 2 => some (mkNat x)
      | .res 0 0 => some (mkNat (evalOpNat .opX x))
      | .res 1 0 => some (mkNat (evalOpNat .opShared (evalOpNat .opX x)))
      | .res 2 0 => some (mkNat (evalOpNat .opY x))
      | .res 3 0 => some (mkNat (evalOpNat .opShared (evalOpNat .opY x)))
      | .res 4 0 => some (mkNat (evalOpNat .opZ x))
      | .res 5 0 => some (mkNat (if q then evalOpNat .opShared (evalOpNat .opY x)
                                 else evalOpNat .opZ x))
      | .res 6 0 => some (mkNat (if p then evalOpNat .opShared (evalOpNat .opX x)
                                 else if q then evalOpNat .opShared (evalOpNat .opY x)
                                 else evalOpNat .opZ x))
      | _ => none
    effOf := fun _ _ => none
    arg_eq := fun i hi => by
      match i with | 0 | 1 | 2 => rfl | _ + 3 => simp at hi; omega
    entry_eq := fun _ he => by simp [fig52Region] at he
    op_eq := fun u o vs es h _ => by
      match u with
      | 0 | 1 | 2 | 3 | 4 =>
        simp [fig52Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨_, [], _, [], rfl, rfl, rfl, fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 5 | 6 | _ + 7 => simp [fig52Region] at h
    select_eq := fun u outTys c ts fs h _ => by
      match u with
      | 0 | 1 | 2 | 3 | 4 | _ + 7 => simp [fig52Region] at h
      | 5 =>
        simp [fig52Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool q, q, rfl, rfl, ?_, ?_⟩
        · intro hq; subst hq; exact ⟨_, rfl, fun k => by cases k <;> rfl⟩
        · intro hq; subst hq; exact ⟨_, rfl, fun k => by cases k <;> rfl⟩
      | 6 =>
        simp [fig52Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool p, p, rfl, rfl, ?_, ?_⟩
        · intro hp; subst hp; exact ⟨_, rfl, fun k => by cases k <;> rfl⟩
        · intro hp; subst hp; exact ⟨_, rfl, fun k => by cases k <;> rfl⟩
  }, rfl, fun _ _ h => by simp [fig52Region] at h, fun _ _ => rfl⟩

/-- Universal non-strict soundness of BOTH Figure 5.2 realizations (unshared 5.2(b) and
operator-shared 5.2(a)) for arbitrary `(p, q, x, s)`! -/
theorem fig52_both_sound (p q : Bool) (x : Nat) (s : State Part) :
    let res := [mkNat (if p then evalOpNat .opShared (evalOpNat .opX x)
                       else if q then evalOpNat .opShared (evalOpNat .opY x)
                       else evalOpNat .opZ x)]
    (∃ log, fig52Unshared.exec opSem asBool 10 0 [mkBool p, mkBool q, mkNat x] s =
      some (0, res, s, log)) ∧
    (∃ log, fig52Shared.exec opSem asBool 10 0 [mkBool p, mkBool q, mkNat x] s =
      some (0, res, s, log)) := by
  have hargs : TypedVals fig52Region.inVals [mkBool p, mkBool q, mkNat x] := ⟨rfl, rfl, rfl, trivial⟩
  have heval := fig52Region_eval p q x s
  exact
    ⟨WiringDiagram.certifyPure_sound_nonstrict opSem opSem_lawful asBool opSem_moveLaw
       fig52Region_wf (w := fig52Unshared) (fuel := 10) rfl hargs heval,
     WiringDiagram.certifyPure_sound_nonstrict opSem opSem_lawful asBool opSem_moveLaw
       fig52Region_wf (w := fig52Shared) (fuel := 10) rfl hargs heval⟩

/-! ### Check 2: Lawrence Figure 5.6 (`if P then f(g(h(x))) else f(g'(h(x)))`) -/

/-- Single unordered Layer 1 RVSDG for Lawrence Figure 5.6:
`inVals = [P, x]`, `outVals = [P ? f(g(h(x))) : f(g'(h(x)))]`. -/
def fig56Region : Region sig :=
  .mk
    [.bool, .nat]
    []
    [ .op .opH [.arg 1] []                           -- 0: h(x)
    , .op .opG [.res 0 0] []                         -- 1: g(h(x))
    , .op .opF [.res 1 0] []                         -- 2: f(g(h(x)))
    , .op .opG' [.res 0 0] []                        -- 3: g'(h(x))
    , .op .opF [.res 3 0] []                         -- 4: f(g'(h(x)))
    , .select [.nat] (.arg 0) [.res 2 0] [.res 4 0]  -- 5: P ? f(g(h(x))) : f(g'(h(x)))
    ]
    [.res 5 0]
    []

/-- Figure 5.6 unshared realization (`7` boxes: `P?, h, g, f, h, g', f`; `4` dynamic calls). -/
def fig56Unshared : WiringDiagram sig :=
  { outerIn  := [[.bool, .nat]]
    outerOut := [[.nat]]
    boxes :=
      [ { kind := .branch .bool, bypass := [[.nat]] }  -- 0: P? (bp: [x])
      , { kind := .op .opH, bypass := [[]] }           -- 1: h₁
      , { kind := .op .opG, bypass := [[]] }           -- 2: g
      , { kind := .op .opF, bypass := [[]] }           -- 3: f₁
      , { kind := .op .opH, bypass := [[]] }           -- 4: h₂
      , { kind := .op .opG', bypass := [[]] }          -- 5: g'
      , { kind := .op .opF, bypass := [[]] }           -- 6: f₂
      ]
    entry := [some ⟨.box 0 0 0, [1, 0]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [0]⟩, some ⟨.box 4 0 0, [0]⟩]
      , [some ⟨.box 2 0 0, [0]⟩]
      , [some ⟨.box 3 0 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      , [some ⟨.box 5 0 0, [0]⟩]
      , [some ⟨.box 6 0 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      ] }

/-- Figure 5.6 reuse + tail-shared realization (`5` boxes: `h, P?, g, g', f`; `4` dynamic calls). -/
def fig56Shared : WiringDiagram sig :=
  { outerIn  := [[.bool, .nat]]
    outerOut := [[.nat]]
    boxes :=
      [ { kind := .op .opH, bypass := [[.bool]] }      -- 0: h(x) (bp: [P])
      , { kind := .branch .bool, bypass := [[.nat]] }  -- 1: P? (bp: [h(x)])
      , { kind := .op .opG, bypass := [[]] }           -- 2: g
      , { kind := .op .opG', bypass := [[]] }          -- 3: g'
      , { kind := .op .opF, bypass := [[]] }           -- 4: tail-shared f
      ]
    entry := [some ⟨.box 0 0 0, [0, 1]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [1, 0]⟩]
      , [some ⟨.box 2 0 0, [0]⟩, some ⟨.box 3 0 0, [0]⟩]
      , [some ⟨.box 4 0 0, [0]⟩]
      , [some ⟨.box 4 0 0, [0]⟩]
      , [some ⟨.exit 0, [0]⟩]
      ] }

-- Both unshared AND reuse+tail-shared certify NON-STRICTLY (h(x) is demanded on both arms!):
example : fig56Unshared.certifyPure fig56Region isMove 10 false = true := rfl
example : fig56Shared.certifyPure fig56Region isMove 10 false = true := rfl

-- Exact match to `NOTES.md` Figure 5.6 contract (`7` vs `5` boxes; `4` dynamic calls incl. test):
example : fig56Unshared.regStaticCost isMove =
    { staticBoxes := 7, staticTests := 1, staticNonTestOps := 6, staticMoves := 0
      peakLiveValues := 2, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : fig56Shared.regStaticCost isMove =
    { staticBoxes := 5, staticTests := 1, staticNonTestOps := 4, staticMoves := 0
      peakLiveValues := 2, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : (fig56Unshared.regPathCost isMove (execLog fig56Unshared [mkBool true, mkNat 7])).dynCalls = 4 := rfl
example : (fig56Unshared.regPathCost isMove (execLog fig56Unshared [mkBool false, mkNat 7])).dynCalls = 4 := rfl
example : (fig56Shared.regPathCost isMove (execLog fig56Shared [mkBool true, mkNat 7])).dynCalls = 4 := rfl
example : (fig56Shared.regPathCost isMove (execLog fig56Shared [mkBool false, mkNat 7])).dynCalls = 4 := rfl

theorem fig56Region_wf : fig56Region.WellFormedSelect .bool where
  opOrSelect u nd h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 => simp [fig56Region] at h; subst h; exact Or.inl ⟨_, _, _, rfl⟩
    | 5 => simp [fig56Region] at h; subst h; exact Or.inr ⟨_, _, _, _, rfl⟩
    | _ + 6 => simp [fig56Region] at h
  inEffs_nodup := by decide
  outEffs_keys := rfl
  outVals_typed ref href := by simp [fig56Region] at href; subst href; rfl
  outEffs_produced p hp := by simp [fig56Region] at hp
  op_wf u o vs es h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 =>
      simp [fig56Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide, rfl, rfl, fun _ hp => nomatch hp⟩
    | 5 | _ + 6 => simp [fig56Region] at h
  select_wf u outTys c ts fs h := by
    match u with
    | 0 | 1 | 2 | 3 | 4 | _ + 6 => simp [fig56Region] at h
    | 5 => simp [fig56Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  eff_linear_nodes u₁ _ _ _ _ _ _ _ _ _ h₁ _ hm₁ _ := by
    match u₁ with
    | 0 | 1 | 2 | 3 | 4 => simp [fig56Region] at h₁; rcases h₁ with ⟨_, _, rfl⟩; cases hm₁
    | 5 | _ + 6 => simp [fig56Region] at h₁
  eff_linear_exit u _ _ _ _ _ h hm _ := by
    match u with
    | 0 | 1 | 2 | 3 | 4 => simp [fig56Region] at h; rcases h with ⟨_, _, rfl⟩; cases hm
    | 5 | _ + 6 => simp [fig56Region] at h
  acyclic := by
    refine ⟨[0, 1, 2, 3, 4, 5], by decide, fun u => by
      match u with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [fig56Region]
      | _ + 6 => simp [fig56Region], ?_⟩
    intro i j u v nd hi hj hnd hdep
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
      simp at hi hj; subst hi; subst hj
      simp [fig56Region] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
      try omega
    | _ + 6, _ => simp at hi
    | _, _ + 6 => simp at hj

theorem fig56Region_eval (p : Bool) (x : Nat) (s : State Part) :
    fig56Region.EvalSelect opSem asBool [mkBool p, mkNat x] s
      [mkNat (if p then evalOpNat .opF (evalOpNat .opG (evalOpNat .opH x))
              else evalOpNat .opF (evalOpNat .opG' (evalOpNat .opH x)))] s := by
  refine ⟨{
    valOf := fun
      | .arg 0 => some (mkBool p)
      | .arg 1 => some (mkNat x)
      | .res 0 0 => some (mkNat (evalOpNat .opH x))
      | .res 1 0 => some (mkNat (evalOpNat .opG (evalOpNat .opH x)))
      | .res 2 0 => some (mkNat (evalOpNat .opF (evalOpNat .opG (evalOpNat .opH x))))
      | .res 3 0 => some (mkNat (evalOpNat .opG' (evalOpNat .opH x)))
      | .res 4 0 => some (mkNat (evalOpNat .opF (evalOpNat .opG' (evalOpNat .opH x))))
      | .res 5 0 => some (mkNat (if p then evalOpNat .opF (evalOpNat .opG (evalOpNat .opH x))
                                 else evalOpNat .opF (evalOpNat .opG' (evalOpNat .opH x))))
      | _ => none
    effOf := fun _ _ => none
    arg_eq := fun i hi => by
      match i with | 0 | 1 => rfl | _ + 2 => simp at hi; omega
    entry_eq := fun _ he => by simp [fig56Region] at he
    op_eq := fun u o vs es h _ => by
      match u with
      | 0 | 1 | 2 | 3 | 4 =>
        simp [fig56Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨_, [], _, [], rfl, rfl, rfl, fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 5 | _ + 6 => simp [fig56Region] at h
    select_eq := fun u outTys c ts fs h _ => by
      match u with
      | 0 | 1 | 2 | 3 | 4 | _ + 6 => simp [fig56Region] at h
      | 5 =>
        simp [fig56Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool p, p, rfl, rfl, ?_, ?_⟩
        · intro hp; subst hp; exact ⟨_, rfl, fun k => by cases k <;> rfl⟩
        · intro hp; subst hp; exact ⟨_, rfl, fun k => by cases k <;> rfl⟩
  }, rfl, fun _ _ h => by simp [fig56Region] at h, fun _ _ => rfl⟩

/-- Universal non-strict soundness of BOTH Figure 5.6 realizations (`fig56Unshared` and
`fig56Shared`) for arbitrary `(p, x, s)`! -/
theorem fig56_both_sound (p : Bool) (x : Nat) (s : State Part) :
    let res := [mkNat (if p then evalOpNat .opF (evalOpNat .opG (evalOpNat .opH x))
                       else evalOpNat .opF (evalOpNat .opG' (evalOpNat .opH x)))]
    (∃ log, fig56Unshared.exec opSem asBool 10 0 [mkBool p, mkNat x] s =
      some (0, res, s, log)) ∧
    (∃ log, fig56Shared.exec opSem asBool 10 0 [mkBool p, mkNat x] s =
      some (0, res, s, log)) := by
  have hargs : TypedVals fig56Region.inVals [mkBool p, mkNat x] := ⟨rfl, rfl, trivial⟩
  have heval := fig56Region_eval p x s
  exact
    ⟨WiringDiagram.certifyPure_sound_nonstrict opSem opSem_lawful asBool opSem_moveLaw
       fig56Region_wf (w := fig56Unshared) (fuel := 10) rfl hargs heval,
     WiringDiagram.certifyPure_sound_nonstrict opSem opSem_lawful asBool opSem_moveLaw
       fig56Region_wf (w := fig56Shared) (fuel := 10) rfl hargs heval⟩

/-! ### Check 3: Lawrence Figure 5.7 (`if P1 then (A, X) else if P2 then (B, X) else (A, Y)`) -/

/-- Single unordered Layer 1 RVSDG for Lawrence Figure 5.7:
`inVals = [P1, P2, x]`, `outVals = (r1, r2)` where
`(r1, r2) = if P1 then (A, X) else if P2 then (B, X) else (A, Y)`. -/
def fig57Region : Region sig :=
  .mk
    [.bool, .bool, .nat]
    []
    [ .op .opA [.arg 2] []                                            -- 0: A(x)
    , .op .opB [.arg 2] []                                            -- 1: B(x)
    , .op .opX [.arg 2] []                                            -- 2: X(x)
    , .op .opY [.arg 2] []                                            -- 3: Y(x)
    , .select [.nat, .nat] (.arg 1) [.res 1 0, .res 2 0] [.res 0 0, .res 3 0] -- 4: P2?(B,X):(A,Y)
    , .select [.nat, .nat] (.arg 0) [.res 0 0, .res 2 0] [.res 4 0, .res 4 1] -- 5: P1?(A,X):(4)
    ]
    [.res 5 0, .res 5 1]
    []

/-- Arrangement 1 — Lawrence 5.7(a), CFG sharing `X` (duplicates `A`):
5 static non-test ops (`2 A, B, X, Y`), `2 / 2 / 2` dynamic non-test ops, non-strict. -/
def fig57aShareX : WiringDiagram sig :=
  { outerIn  := [[.bool, .bool, .nat]]
    outerOut := [[.nat, .nat]]
    boxes :=
      [ { kind := .branch .bool, bypass := [[.bool, .nat]] }  -- 0: P1? (bp: [P2, x])
      , { kind := .op .opA, bypass := [[.nat]] }              -- 1: A₁ (bp: [x])
      , { kind := .branch .bool, bypass := [[.nat]] }         -- 2: P2? (bp: [x])
      , { kind := .op .opB, bypass := [[.nat]] }              -- 3: B (bp: [x])
      , { kind := .op .opX, bypass := [[.nat]] }              -- 4: shared X (bp: [r1])
      , { kind := .op .opA, bypass := [[.nat]] }              -- 5: A₂ (bp: [x])
      , { kind := .op .opY, bypass := [[.nat]] }              -- 6: Y (bp: [A])
      ]
    entry := [some ⟨.box 0 0 0, [1, 2, 0]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [1, 1]⟩, some ⟨.box 2 0 0, [1, 0]⟩]
      , [some ⟨.box 4 0 0, [1, 0]⟩]
      , [some ⟨.box 3 0 0, [0, 0]⟩, some ⟨.box 5 0 0, [0, 0]⟩]
      , [some ⟨.box 4 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      , [some ⟨.box 6 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      ] }

/-- Arrangement 2 — Lawrence 5.7(a), CFG sharing `A` (duplicates `X`):
5 static non-test ops (`A, B, 2 X, Y`), `2 / 2 / 2` dynamic non-test ops, non-strict. -/
def fig57aShareA : WiringDiagram sig :=
  { outerIn  := [[.bool, .bool, .nat]]
    outerOut := [[.nat, .nat]]
    boxes :=
      [ { kind := .branch .bool, bypass := [[.bool, .nat]] }  -- 0: P1? (bp: [P2, x])
      , { kind := .op .opX, bypass := [[.nat]] }              -- 1: X₁ (bp: [x])
      , { kind := .branch .bool, bypass := [[.nat]] }         -- 2: P2? (bp: [x])
      , { kind := .op .opB, bypass := [[.nat]] }              -- 3: B (bp: [x])
      , { kind := .op .opX, bypass := [[.nat]] }              -- 4: X₂ (bp: [B])
      , { kind := .op .opY, bypass := [[.nat]] }              -- 5: Y (bp: [x])
      , { kind := .op .opA, bypass := [[.nat]] }              -- 6: shared A (bp: [r2])
      ]
    entry := [some ⟨.box 0 0 0, [1, 2, 0]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [1, 1]⟩, some ⟨.box 2 0 0, [1, 0]⟩]
      , [some ⟨.box 6 0 0, [1, 0]⟩]
      , [some ⟨.box 3 0 0, [0, 0]⟩, some ⟨.box 5 0 0, [0, 0]⟩]
      , [some ⟨.box 4 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      , [some ⟨.box 6 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [1, 0]⟩]
      ] }

/-- Arrangement 3 — Lawrence 5.7(b), speculative reuse sharing `A, X`:
4 static non-test ops (`A, B, X, Y`), `2 / 3 / 3` dynamic non-test ops
(speculates `A` on `FT` and `X` on `FF`). -/
def fig57bSpec : WiringDiagram sig :=
  { outerIn  := [[.bool, .bool, .nat]]
    outerOut := [[.nat, .nat]]
    boxes :=
      [ { kind := .op .opA, bypass := [[.bool, .bool, .nat]] }          -- 0: spec A (bp: [P1, P2, x])
      , { kind := .op .opX, bypass := [[.bool, .bool, .nat, .nat]] }    -- 1: spec X (bp: [P1, P2, x, A])
      , { kind := .branch .bool, bypass := [[.bool, .nat, .nat, .nat]] } -- 2: P1? (bp: [P2, x, A, X])
      , { kind := .branch .bool, bypass := [[.nat, .nat, .nat]] }       -- 3: P2? (bp: [x, A, X])
      , { kind := .op .opB, bypass := [[.nat]] }                        -- 4: B (bp: [X])
      , { kind := .op .opY, bypass := [[.nat]] }                        -- 5: Y (bp: [A])
      ]
    entry := [some ⟨.box 0 0 0, [0, 1, 2, 2]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [0, 1, 2, 3, 2]⟩]
      , [some ⟨.box 2 0 0, [1, 2, 3, 4, 0]⟩]
      , [some ⟨.exit 0, [2, 3]⟩, some ⟨.box 3 0 0, [1, 2, 3, 0]⟩]
      , [some ⟨.box 4 0 0, [2, 0]⟩, some ⟨.box 5 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      ] }

/-- Arrangement 4 — Lawrence 5.7(c), mixture with 2 moves:
speculates `A` into `rA`, shares `X`, emits 2 explicit `mov`s (`T` and `FF`).
6 static non-test ops (`A, B, X, Y, 2 mov`), `3 / 3 / 3` dynamic (`1 / 0 / 1` dyn moves). -/
def fig57cTwoMoves : WiringDiagram sig :=
  { outerIn  := [[.bool, .bool, .nat]]
    outerOut := [[.nat, .nat]]
    boxes :=
      [ { kind := .op .opA, bypass := [[.bool, .bool, .nat]] }    -- 0: spec A (bp: [P1, P2, x])
      , { kind := .branch .bool, bypass := [[.bool, .nat, .nat]] } -- 1: P1? (bp: [P2, x, A])
      , { kind := .op .mov, bypass := [[.nat]] }                  -- 2: mov₁ (bp: [x])
      , { kind := .branch .bool, bypass := [[.nat, .nat]] }       -- 3: P2? (bp: [x, A])
      , { kind := .op .opB, bypass := [[.nat]] }                  -- 4: B (bp: [x])
      , { kind := .op .opX, bypass := [[.nat]] }                  -- 5: shared X (bp: [r1])
      , { kind := .op .mov, bypass := [[.nat]] }                  -- 6: mov₂ (bp: [x])
      , { kind := .op .opY, bypass := [[.nat]] }                  -- 7: Y (bp: [A])
      ]
    entry := [some ⟨.box 0 0 0, [0, 1, 2, 2]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [1, 2, 3, 0]⟩]
      , [some ⟨.box 2 0 0, [1, 2]⟩, some ⟨.box 3 0 0, [1, 2, 0]⟩]
      , [some ⟨.box 5 0 0, [1, 0]⟩]
      , [some ⟨.box 4 0 0, [0, 0]⟩, some ⟨.box 6 0 0, [0, 1]⟩]
      , [some ⟨.box 5 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      , [some ⟨.box 7 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      ] }

/-- Arrangement 5 — Lawrence 5.7(c), mixture that shares the move:
speculates `A` into `rA`, duplicates `X`, shares 1 explicit `mov` on `T` and `FF`.
6 static non-test ops (`A, B, 2 X, Y, 1 mov`), `3 / 3 / 3` dynamic (`1 / 0 / 1` dyn moves). -/
def fig57cOneMove : WiringDiagram sig :=
  { outerIn  := [[.bool, .bool, .nat]]
    outerOut := [[.nat, .nat]]
    boxes :=
      [ { kind := .op .opA, bypass := [[.bool, .bool, .nat]] }    -- 0: spec A (bp: [P1, P2, x])
      , { kind := .branch .bool, bypass := [[.bool, .nat, .nat]] } -- 1: P1? (bp: [P2, x, A])
      , { kind := .op .opX, bypass := [[.nat]] }                  -- 2: X₁ (bp: [A])
      , { kind := .branch .bool, bypass := [[.nat, .nat]] }       -- 3: P2? (bp: [x, A])
      , { kind := .op .opB, bypass := [[.nat]] }                  -- 4: B (bp: [x])
      , { kind := .op .opX, bypass := [[.nat]] }                  -- 5: X₂ (bp: [B])
      , { kind := .op .opY, bypass := [[.nat]] }                  -- 6: Y (bp: [A])
      , { kind := .op .mov, bypass := [[.nat]] }                  -- 7: shared mov (bp: [r2])
      ]
    entry := [some ⟨.box 0 0 0, [0, 1, 2, 2]⟩]
    afterBox :=
      [ [some ⟨.box 1 0 0, [1, 2, 3, 0]⟩]
      , [some ⟨.box 2 0 0, [2, 1]⟩, some ⟨.box 3 0 0, [1, 2, 0]⟩]
      , [some ⟨.box 7 0 0, [1, 0]⟩]
      , [some ⟨.box 4 0 0, [0, 0]⟩, some ⟨.box 6 0 0, [1, 0]⟩]
      , [some ⟨.box 5 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      , [some ⟨.box 7 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [1, 0]⟩]
      ] }

/-- Arrangement 6 — **`Para_×` multi-case bypass on `A`** (breaks Observation N2!):
Box 2 (`opA`) carries the 2-case bypass polynomial `M_A = [[.nat], [.nat]]`:
- case `m = 0` (from `T`): after `A(x)`, routes `(A, x)` to shared `X` (Box 4).
- case `m = 1` (from `FF`): after `A(x)`, routes `(A, x)` to `Y` (Box 5).
Result: **4 static non-test ops** (`A, B, X, Y`), **`2 / 2 / 2` dynamic non-test ops**,
ZERO duplication, ZERO speculation (non-strictly valid!), 1 two-case bypass tag! -/
def fig57ParaBypass : WiringDiagram sig :=
  { outerIn  := [[.bool, .bool, .nat]]
    outerOut := [[.nat, .nat]]
    boxes :=
      [ { kind := .branch .bool, bypass := [[.bool, .nat]] }  -- 0: P1? (bp: [P2, x])
      , { kind := .branch .bool, bypass := [[.nat]] }         -- 1: P2? (bp: [x])
      , { kind := .op .opA, bypass := [[.nat], [.nat]] }      -- 2: shared A (2-case Para_× bypass!)
      , { kind := .op .opB, bypass := [[.nat]] }              -- 3: B (bp: [x])
      , { kind := .op .opX, bypass := [[.nat]] }              -- 4: shared X (bp: [r1])
      , { kind := .op .opY, bypass := [[.nat]] }              -- 5: Y (bp: [A])
      ]
    entry := [some ⟨.box 0 0 0, [1, 2, 0]⟩]
    afterBox :=
      [ [some ⟨.box 2 0 0, [1, 1]⟩, some ⟨.box 1 0 0, [1, 0]⟩]
      , [some ⟨.box 3 0 0, [0, 0]⟩, some ⟨.box 2 1 0, [0, 0]⟩]
      , [some ⟨.box 4 0 0, [1, 0]⟩, some ⟨.box 5 0 0, [1, 0]⟩]
      , [some ⟨.box 4 0 0, [1, 0]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      , [some ⟨.exit 0, [0, 1]⟩]
      ] }

-- Direct Layer 2 symbolic certification checks:
-- Non-strict (`allowSpec = false`) succeeds on 5.7(a) share X, 5.7(a) share A, AND `Para_×`!
example : fig57aShareX.certifyPure fig57Region isMove 10 false = true := rfl
example : fig57aShareA.certifyPure fig57Region isMove 10 false = true := rfl
example : fig57ParaBypass.certifyPure fig57Region isMove 10 false = true := rfl
-- Speculative arrangements fail non-strict check, and pass speculative check (`allowSpec = true`):
example : fig57bSpec.certifyPure fig57Region isMove 10 false = false := rfl
example : fig57bSpec.certifyPure fig57Region isMove 10 true = true := rfl
example : fig57cTwoMoves.certifyPure fig57Region isMove 10 false = false := rfl
example : fig57cTwoMoves.certifyPure fig57Region isMove 10 true = true := rfl
example : fig57cOneMove.certifyPure fig57Region isMove 10 false = false := rfl
example : fig57cOneMove.certifyPure fig57Region isMove 10 true = true := rfl

-- Register-machine table checks reproducing EVERY cell of `NOTES.md` Figure 5.7 + `Para_×` row:
private def argsT  : List (Tagged Val) := [mkBool true,  mkBool false, mkNat 10]
private def argsFT : List (Tagged Val) := [mkBool false, mkBool true,  mkNat 10]
private def argsFF : List (Tagged Val) := [mkBool false, mkBool false, mkNat 10]

private def dynOps3 (w : WiringDiagram sig) : Nat × Nat × Nat :=
  ( (w.regPathCost isMove (execLog w argsT)).dynNonTestOps
  , (w.regPathCost isMove (execLog w argsFT)).dynNonTestOps
  , (w.regPathCost isMove (execLog w argsFF)).dynNonTestOps )

private def dynTests3 (w : WiringDiagram sig) : Nat × Nat × Nat :=
  ( (w.regPathCost isMove (execLog w argsT)).dynTests
  , (w.regPathCost isMove (execLog w argsFT)).dynTests
  , (w.regPathCost isMove (execLog w argsFF)).dynTests )

private def dynMoves3 (w : WiringDiagram sig) : Nat × Nat × Nat :=
  ( (w.regPathCost isMove (execLog w argsT)).dynMoves
  , (w.regPathCost isMove (execLog w argsFT)).dynMoves
  , (w.regPathCost isMove (execLog w argsFF)).dynMoves )

private def dynTags3 (w : WiringDiagram sig) : Nat × Nat × Nat :=
  ( (w.regPathCost isMove (execLog w argsT)).dynTagDispatches
  , (w.regPathCost isMove (execLog w argsFT)).dynTagDispatches
  , (w.regPathCost isMove (execLog w argsFF)).dynTagDispatches )

-- Row 1: 5.7(a) share X — 5 static non-test ops (2 A, B, X, Y), 2/2/2 dyn ops, 1/2/2 tests, 0 tags
example : fig57aShareX.regStaticCost isMove =
    { staticBoxes := 7, staticTests := 2, staticNonTestOps := 5, staticMoves := 0
      peakLiveValues := 3, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : (fig57aShareX.staticCountOf .opA, fig57aShareX.staticCountOf .opB,
           fig57aShareX.staticCountOf .opX, fig57aShareX.staticCountOf .opY) = (2, 1, 1, 1) := rfl
example : dynOps3 fig57aShareX = (2, 2, 2) := rfl
example : dynTests3 fig57aShareX = (1, 2, 2) := rfl
example : dynTags3 fig57aShareX = (0, 0, 0) := rfl

-- Row 2: 5.7(a) share A — 5 static non-test ops (A, B, 2 X, Y), 2/2/2 dyn ops, 1/2/2 tests, 0 tags
example : fig57aShareA.regStaticCost isMove =
    { staticBoxes := 7, staticTests := 2, staticNonTestOps := 5, staticMoves := 0
      peakLiveValues := 3, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : (fig57aShareA.staticCountOf .opA, fig57aShareA.staticCountOf .opB,
           fig57aShareA.staticCountOf .opX, fig57aShareA.staticCountOf .opY) = (1, 1, 2, 1) := rfl
example : dynOps3 fig57aShareA = (2, 2, 2) := rfl
example : dynTests3 fig57aShareA = (1, 2, 2) := rfl
example : dynTags3 fig57aShareA = (0, 0, 0) := rfl

-- Row 3: 5.7(b) reuse A, X — 4 static non-test ops (A, B, X, Y), 2/3/3 dyn ops, 1/2/2 tests, 0 tags
example : fig57bSpec.regStaticCost isMove =
    { staticBoxes := 6, staticTests := 2, staticNonTestOps := 4, staticMoves := 0
      peakLiveValues := 5, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : (fig57bSpec.staticCountOf .opA, fig57bSpec.staticCountOf .opB,
           fig57bSpec.staticCountOf .opX, fig57bSpec.staticCountOf .opY) = (1, 1, 1, 1) := rfl
example : dynOps3 fig57bSpec = (2, 3, 3) := rfl
example : dynTests3 fig57bSpec = (1, 2, 2) := rfl
example : dynTags3 fig57bSpec = (0, 0, 0) := rfl

-- Row 4: 5.7(c) 2 moves — 6 static non-test ops (A, B, X, Y, 2 mov), 3/3/3 dyn ops, 1/0/1 moves
example : fig57cTwoMoves.regStaticCost isMove =
    { staticBoxes := 8, staticTests := 2, staticNonTestOps := 6, staticMoves := 2
      peakLiveValues := 4, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : (fig57cTwoMoves.staticCountOf .opA, fig57cTwoMoves.staticCountOf .opB,
           fig57cTwoMoves.staticCountOf .opX, fig57cTwoMoves.staticCountOf .opY,
           fig57cTwoMoves.staticCountOf .mov) = (1, 1, 1, 1, 2) := rfl
example : dynOps3 fig57cTwoMoves = (3, 3, 3) := rfl
example : dynTests3 fig57cTwoMoves = (1, 2, 2) := rfl
example : dynMoves3 fig57cTwoMoves = (1, 0, 1) := rfl

-- Row 5: 5.7(c) shared move — 6 static non-test ops (A, B, 2 X, Y, 1 mov), 3/3/3 dyn ops, 1/0/1 moves
example : fig57cOneMove.regStaticCost isMove =
    { staticBoxes := 8, staticTests := 2, staticNonTestOps := 6, staticMoves := 1
      peakLiveValues := 4, bypassTagBoxes := 0, maxBypassCases := 1 } := rfl
example : (fig57cOneMove.staticCountOf .opA, fig57cOneMove.staticCountOf .opB,
           fig57cOneMove.staticCountOf .opX, fig57cOneMove.staticCountOf .opY,
           fig57cOneMove.staticCountOf .mov) = (1, 1, 2, 1, 1) := rfl
example : dynOps3 fig57cOneMove = (3, 3, 3) := rfl
example : dynTests3 fig57cOneMove = (1, 2, 2) := rfl
example : dynMoves3 fig57cOneMove = (1, 0, 1) := rfl

-- Row 6: `Para_×` multi-case bypass — 4 static non-test ops (A, B, X, Y), 2/2/2 dyn ops, 1 tag!
example : fig57ParaBypass.regStaticCost isMove =
    { staticBoxes := 6, staticTests := 2, staticNonTestOps := 4, staticMoves := 0
      peakLiveValues := 3, bypassTagBoxes := 1, maxBypassCases := 2 } := rfl
example : (fig57ParaBypass.staticCountOf .opA, fig57ParaBypass.staticCountOf .opB,
           fig57ParaBypass.staticCountOf .opX, fig57ParaBypass.staticCountOf .opY) = (1, 1, 1, 1) := rfl
example : fig57ParaBypass.usesBypassTag = true := rfl
example : dynOps3 fig57ParaBypass = (2, 2, 2) := rfl
example : dynTests3 fig57ParaBypass = (1, 2, 2) := rfl
example : dynTags3 fig57ParaBypass = (1, 0, 1) := rfl

theorem fig57Region_wf : fig57Region.WellFormedSelect .bool where
  opOrSelect u nd h := by
    match u with
    | 0 | 1 | 2 | 3 => simp [fig57Region] at h; subst h; exact Or.inl ⟨_, _, _, rfl⟩
    | 4 | 5 => simp [fig57Region] at h; subst h; exact Or.inr ⟨_, _, _, _, rfl⟩
    | _ + 6 => simp [fig57Region] at h
  inEffs_nodup := by decide
  outEffs_keys := rfl
  outVals_typed ref href := by
    simp [fig57Region] at href
    rcases href with rfl | rfl <;> rfl
  outEffs_produced p hp := by simp [fig57Region] at hp
  op_wf u o vs es h := by
    match u with
    | 0 | 1 | 2 | 3 =>
      simp [fig57Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨by decide, rfl, rfl, fun _ hp => nomatch hp⟩
    | 4 | 5 | _ + 6 => simp [fig57Region] at h
  select_wf u outTys c ts fs h := by
    match u with
    | 0 | 1 | 2 | 3 | _ + 6 => simp [fig57Region] at h
    | 4 | 5 => simp [fig57Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
  eff_linear_nodes u₁ _ _ _ _ _ _ _ _ _ h₁ _ hm₁ _ := by
    match u₁ with
    | 0 | 1 | 2 | 3 => simp [fig57Region] at h₁; rcases h₁ with ⟨_, _, rfl⟩; cases hm₁
    | 4 | 5 | _ + 6 => simp [fig57Region] at h₁
  eff_linear_exit u _ _ _ _ _ h hm _ := by
    match u with
    | 0 | 1 | 2 | 3 => simp [fig57Region] at h; rcases h with ⟨_, _, rfl⟩; cases hm
    | 4 | 5 | _ + 6 => simp [fig57Region] at h
  acyclic := by
    refine ⟨[0, 1, 2, 3, 4, 5], by decide, fun u => by
      match u with
      | 0 | 1 | 2 | 3 | 4 | 5 => simp [fig57Region]
      | _ + 6 => simp [fig57Region], ?_⟩
    intro i j u v nd hi hj hnd hdep
    match i, j with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 =>
      simp at hi hj; subst hi; subst hj
      simp [fig57Region] at hnd; subst hnd
      simp [Node.deps, Node.valInputs, Node.effInputs, ValRef.producer?, EffRef.producer?] at hdep
      try omega
    | _ + 6, _ => simp at hi
    | _, _ + 6 => simp at hj

private def fig57SpecOut (p1 p2 : Bool) (x : Nat) : List (Tagged Val) :=
  if p1 then [mkNat (evalOpNat .opA x), mkNat (evalOpNat .opX x)]
  else if p2 then [mkNat (evalOpNat .opB x), mkNat (evalOpNat .opX x)]
  else [mkNat (evalOpNat .opA x), mkNat (evalOpNat .opY x)]

theorem fig57Region_eval (p1 p2 : Bool) (x : Nat) (s : State Part) :
    fig57Region.EvalSelect opSem asBool [mkBool p1, mkBool p2, mkNat x] s
      (fig57SpecOut p1 p2 x) s := by
  let r4_0 := if p2 then evalOpNat .opB x else evalOpNat .opA x
  let r4_1 := if p2 then evalOpNat .opX x else evalOpNat .opY x
  let r5_0 := if p1 then evalOpNat .opA x else r4_0
  let r5_1 := if p1 then evalOpNat .opX x else r4_1
  refine ⟨{
    valOf := fun
      | .arg 0 => some (mkBool p1)
      | .arg 1 => some (mkBool p2)
      | .arg 2 => some (mkNat x)
      | .res 0 0 => some (mkNat (evalOpNat .opA x))
      | .res 1 0 => some (mkNat (evalOpNat .opB x))
      | .res 2 0 => some (mkNat (evalOpNat .opX x))
      | .res 3 0 => some (mkNat (evalOpNat .opY x))
      | .res 4 0 => some (mkNat r4_0)
      | .res 4 1 => some (mkNat r4_1)
      | .res 5 0 => some (mkNat r5_0)
      | .res 5 1 => some (mkNat r5_1)
      | _ => none
    effOf := fun _ _ => none
    arg_eq := fun i hi => by
      match i with | 0 | 1 | 2 => rfl | _ + 3 => simp at hi; omega
    entry_eq := fun _ he => by simp [fig57Region] at he
    op_eq := fun u o vs es h _ => by
      match u with
      | 0 | 1 | 2 | 3 =>
        simp [fig57Region] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨_, [], _, [], rfl, rfl, rfl, fun k => by cases k <;> rfl, fun _ _ hp => nomatch hp⟩
      | 4 | 5 | _ + 6 => simp [fig57Region] at h
    select_eq := fun u outTys c ts fs h _ => by
      match u with
      | 0 | 1 | 2 | 3 | _ + 6 => simp [fig57Region] at h
      | 4 =>
        simp [fig57Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool p2, p2, rfl, rfl, ?_, ?_⟩
        · intro hp2; subst hp2
          refine ⟨[mkNat (evalOpNat .opB x), mkNat (evalOpNat .opX x)], rfl, fun k => ?_⟩
          match k with | 0 | 1 => rfl | _ + 2 => rfl
        · intro hp2; subst hp2
          refine ⟨[mkNat (evalOpNat .opA x), mkNat (evalOpNat .opY x)], rfl, fun k => ?_⟩
          match k with | 0 | 1 => rfl | _ + 2 => rfl
      | 5 =>
        simp [fig57Region] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨mkBool p1, p1, rfl, rfl, ?_, ?_⟩
        · intro hp1; subst hp1
          refine ⟨[mkNat (evalOpNat .opA x), mkNat (evalOpNat .opX x)], rfl, fun k => ?_⟩
          match k with | 0 | 1 => rfl | _ + 2 => rfl
        · intro hp1; subst hp1
          refine ⟨[mkNat r4_0, mkNat r4_1], rfl, fun k => ?_⟩
          match k with | 0 | 1 => rfl | _ + 2 => rfl
  }, ?_, fun _ _ h => by simp [fig57Region] at h, fun _ _ => rfl⟩
  cases p1 <;> cases p2 <;> rfl

/-- Universal soundness of ALL SIX Figure 5.7 realizations (all 5 native arrangements from
`NOTES.md` plus the 6th `Para_×` multi-case bypass realization) for arbitrary `(p1, p2, x, s)`! -/
theorem fig57_all_six_sound (p1 p2 : Bool) (x : Nat) (s : State Part) :
    let res := fig57SpecOut p1 p2 x
    (∃ log, fig57aShareX.exec opSem asBool 10 0 [mkBool p1, mkBool p2, mkNat x] s =
      some (0, res, s, log)) ∧
    (∃ log, fig57aShareA.exec opSem asBool 10 0 [mkBool p1, mkBool p2, mkNat x] s =
      some (0, res, s, log)) ∧
    (∃ log, fig57bSpec.exec opSem asBool 10 0 [mkBool p1, mkBool p2, mkNat x] s =
      some (0, res, s, log)) ∧
    (∃ log, fig57cTwoMoves.exec opSem asBool 10 0 [mkBool p1, mkBool p2, mkNat x] s =
      some (0, res, s, log)) ∧
    (∃ log, fig57cOneMove.exec opSem asBool 10 0 [mkBool p1, mkBool p2, mkNat x] s =
      some (0, res, s, log)) ∧
    (∃ log, fig57ParaBypass.exec opSem asBool 10 0 [mkBool p1, mkBool p2, mkNat x] s =
      some (0, res, s, log)) := by
  have hargs : TypedVals fig57Region.inVals [mkBool p1, mkBool p2, mkNat x] := ⟨rfl, rfl, rfl, trivial⟩
  have heval := fig57Region_eval p1 p2 x s
  exact
    ⟨WiringDiagram.certifyPure_sound_nonstrict opSem opSem_lawful asBool opSem_moveLaw
       fig57Region_wf (w := fig57aShareX) (fuel := 10) rfl hargs heval,
     WiringDiagram.certifyPure_sound_nonstrict opSem opSem_lawful asBool opSem_moveLaw
       fig57Region_wf (w := fig57aShareA) (fuel := 10) rfl hargs heval,
     WiringDiagram.certifyPure_sound_speculative opSem opSem_lawful asBool opSem_moveLaw
       fig57Region_wf opSem_totalPure asBool_law (w := fig57bSpec) (fuel := 10) rfl hargs heval,
     WiringDiagram.certifyPure_sound_speculative opSem opSem_lawful asBool opSem_moveLaw
       fig57Region_wf opSem_totalPure asBool_law (w := fig57cTwoMoves) (fuel := 10) rfl hargs heval,
     WiringDiagram.certifyPure_sound_speculative opSem opSem_lawful asBool opSem_moveLaw
       fig57Region_wf opSem_totalPure asBool_law (w := fig57cOneMove) (fuel := 10) rfl hargs heval,
     WiringDiagram.certifyPure_sound_nonstrict opSem opSem_lawful asBool opSem_moveLaw
       fig57Region_wf (w := fig57ParaBypass) (fuel := 10) rfl hargs heval⟩

/-! ### Check 4: Parameterized EVM stack-machine cost comparison on Figure 5.7 -/

/-- Cheap-op EVM model: single EVM arithmetic opcodes (`1` byte, `3` gas each). -/
def evmCheapOpCost : WiringDiagram.EvmOpCost sig where
  opBytes _ := 1
  opGas   _ := 3

/-- Heavy-op EVM model: inlined multi-instruction ops (`30` bytes, `50` gas each; `mov` `1`B/`3`G). -/
def evmHeavyOpCost : WiringDiagram.EvmOpCost sig where
  opBytes
    | .mov => 1
    | _    => 30
  opGas
    | .mov => 3
    | _    => 50

private def evmWorstGas (cost : WiringDiagram.EvmOpCost sig) (w : WiringDiagram sig) : Nat :=
  max3
    (w.evmPathCost cost (execLog w argsT)).totalGas
    (w.evmPathCost cost (execLog w argsFT)).totalGas
    (w.evmPathCost cost (execLog w argsFF)).totalGas

-- All 6 Figure 5.7 realizations stay well within EVM `DUP16` reach (`peakStackDepth ≤ 16`):
example : (fig57aShareX.evmStaticCost evmCheapOpCost).withinDup16Reach = true := rfl
example : (fig57aShareA.evmStaticCost evmCheapOpCost).withinDup16Reach = true := rfl
example : (fig57bSpec.evmStaticCost evmCheapOpCost).withinDup16Reach = true := rfl
example : (fig57cTwoMoves.evmStaticCost evmCheapOpCost).withinDup16Reach = true := rfl
example : (fig57cOneMove.evmStaticCost evmCheapOpCost).withinDup16Reach = true := rfl
example : (fig57ParaBypass.evmStaticCost evmCheapOpCost).withinDup16Reach = true := rfl

-- **Cheap-op EVM regime**: duplicating a 1-byte/3-gas op (`5.7(a)`) beats `Para_×` stored-continuation
-- tag dispatch on BOTH deployment bytes AND worst-case execution gas!
example :
    (fig57aShareX.evmStaticCost evmCheapOpCost).deployBytes <
    (fig57ParaBypass.evmStaticCost evmCheapOpCost).deployBytes := by decide
example :
    evmWorstGas evmCheapOpCost fig57aShareX <
    evmWorstGas evmCheapOpCost fig57ParaBypass := by decide

-- **Heavy-op EVM regime**: `Para_×` stored-continuation bypass strictly beats BOTH `5.7(a)`
-- variants on deployment bytes (avoids duplicating a 30-byte op) AND strictly beats `5.7(b)`
-- and both `5.7(c)` variants on worst-case execution gas (avoids speculating a 50-gas op)!
example :
    (fig57ParaBypass.evmStaticCost evmHeavyOpCost).deployBytes <
    (fig57aShareX.evmStaticCost evmHeavyOpCost).deployBytes := by decide
example :
    (fig57ParaBypass.evmStaticCost evmHeavyOpCost).deployBytes <
    (fig57aShareA.evmStaticCost evmHeavyOpCost).deployBytes := by decide
example :
    evmWorstGas evmHeavyOpCost fig57ParaBypass <
    evmWorstGas evmHeavyOpCost fig57bSpec := by decide
example :
    evmWorstGas evmHeavyOpCost fig57ParaBypass <
    evmWorstGas evmHeavyOpCost fig57cTwoMoves := by decide
example :
    evmWorstGas evmHeavyOpCost fig57ParaBypass <
    evmWorstGas evmHeavyOpCost fig57cOneMove := by decide

/-! ### Check 5: Formal `NOTES.md` Observation N2 Obstruction & `Para_×` Resolution -/

/-- Formal instantiation of `NOTES.md` Observation N2 on `sig`:
No untagged (`IsUntagged`), branch-free-after-op (`NoBranchAfterOp`) wiring diagram with one `opA`
box `iA` and one `opX` box `iX` can execute `{iA, iX}` on `T`, `iX` without `iA` on `FT`,
and `iA` without `iX` on `FF`. -/
theorem fig57_n2_obstruction (w : WiringDiagram sig)
    (hunt : w.IsUntagged) (hnobr : w.NoBranchAfterOp)
    {iA iX : Nat} {bsA bsX : BoxSpec sig}
    (hA : w.boxes[iA]? = some bsA ∧ bsA.kind = .op .opA)
    (hX : w.boxes[iX]? = some bsX ∧ bsX.kind = .op .opX)
    {flT flFT flFF : Nat} {inT inFT inFF outT outFT outFF : List (Tagged Val)}
    {sT sFT sFF sT' sFT' sFF' : State Part} {cT cFT cFF : Nat} {logT logFT logFF : List Nat}
    (hrunT : w.exec opSem asBool flT 0 inT sT = some (cT, outT, sT', logT))
    (hrunFT : w.exec opSem asBool flFT 0 inFT sFT = some (cFT, outFT, sFT', logFT))
    (hrunFF : w.exec opSem asBool flFF 0 inFF sFF = some (cFF, outFF, sFF', logFF))
    (hT_A : iA ∈ logT) (hT_X : iX ∈ logT)
    (hFT_X : iX ∈ logFT) (hFT_noA : iA ∉ logFT)
    (hFF_A : iA ∈ logFF) (hFF_noX : iX ∉ logFF) : False :=
  WiringDiagram.untagged_four_op_obstruction hunt hnobr hA hX hrunT hrunFT hrunFF
    hT_A hT_X hFT_X hFT_noA hFF_A hFF_noX

/-- Contrast: `fig57ParaBypass` satisfies `NoBranchAfterOp` AND executes `{A, X}` on `T`,
`{B, X}` (without `A`) on `FT`, and `{A, Y}` (without `X`) on `FF` with only ONE `opA` box
(`iA = 2`) and ONE `opX` box (`iX = 4`) — proving constructively that its 2-case `Para_×` bypass
is precisely what overcomes Observation N2! -/
theorem fig57ParaBypass_noBranchAfterOp : fig57ParaBypass.NoBranchAfterOp := by
  intro i bspec o routes r hbi hkind hai hmem
  match i with
  | 0 | 1 =>
    simp [fig57ParaBypass] at hbi; subst hbi; simp at hkind
  | 2 =>
    simp [fig57ParaBypass] at hai; subst hai
    simp at hmem
    rcases hmem with rfl | rfl
    · exact ⟨_, .opX, rfl, rfl⟩
    · exact ⟨_, .opY, rfl, rfl⟩
  | 3 =>
    simp [fig57ParaBypass] at hai; subst hai
    simp at hmem; subst hmem
    exact ⟨_, .opX, rfl, rfl⟩
  | 4 | 5 =>
    simp [fig57ParaBypass] at hai; subst hai
    simp at hmem; subst hmem
    trivial
  | _ + 6 => simp [fig57ParaBypass] at hbi

example : execLog fig57ParaBypass argsT  = [0, 2, 4]    := rfl
example : execLog fig57ParaBypass argsFT = [0, 1, 3, 4] := rfl
example : execLog fig57ParaBypass argsFF = [0, 1, 2, 5] := rfl
example : ¬ fig57ParaBypass.IsUntagged := by
  intro hunt
  exact fig57_n2_obstruction fig57ParaBypass hunt fig57ParaBypass_noBranchAfterOp
    (iA := 2) (iX := 4) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (flT := 20) (flFT := 20) (flFF := 20)
    (inT := argsT) (inFT := argsFT) (inFF := argsFF)
    (sT := emptyState) (sFT := emptyState) (sFF := emptyState)
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Check 6: Axiom audit — every executable M3 verifier and cost function is axiom-free -/

/-- info: 'Sonatina.WiringDiagram.isMustDemanded' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.isMustDemanded

/-- info: 'Sonatina.WiringDiagram.findMatchingPureOp' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.findMatchingPureOp

/-- info: 'Sonatina.WiringDiagram.findMatchingSelect' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.findMatchingSelect

/-- info: 'Sonatina.WiringDiagram.certifyDest' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.certifyDest

/-- info: 'Sonatina.WiringDiagram.certifyPure' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.certifyPure

/-- info: 'Sonatina.WiringDiagram.regStaticCost' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.regStaticCost

/-- info: 'Sonatina.WiringDiagram.regPathCost' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.regPathCost

/-- info: 'Sonatina.WiringDiagram.wireAdaptOps' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.wireAdaptOps

/-- info: 'Sonatina.WiringDiagram.wireAdaptBytes' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.wireAdaptBytes

/-- info: 'Sonatina.WiringDiagram.wireAdaptGas' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.wireAdaptGas

/-- info: 'Sonatina.WiringDiagram.evmStaticCost' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.evmStaticCost

/-- info: 'Sonatina.WiringDiagram.evmPathCost' does not depend on any axioms -/
#guard_msgs in #print axioms WiringDiagram.evmPathCost

end Sonatina.Checks.M3
