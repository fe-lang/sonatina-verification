import SteleBridge.ElabBinary
import SteleBridge.Block

/-!
# Dominating unsigned comparisons

The facts at a statement boundary describe source evaluations in exactly
that frame. An effectful statement keeps only comparisons justified by the
local write set and the immutable execution environment. A loop or branch
starts a fresh fact set.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Frontend.Stele Frontend.Stele.Internal Admission

def Holds (u : Site) (fs : Facts) : Assume :=
  fun l e => ∀ x y, (x,y) ∈ fs → ∀ a b : Nat,
    Stele.evalExpr? u.cfg (u.fr l) e (source x) = .ok (.int a) →
    Stele.evalExpr? u.cfg (u.fr l) e (source y) = .ok (.int b) → b ≤ a

variable {u : Site} {fs : Facts} {l l' : Data} {e e' : EVM.State}

theorem noFacts : Holds u [] l e := by
  intro x y h
  cases h

set_option backward.match.sparseCases false in
private theorem remembered {g : Expr}
    (ok : Stele.evalExpr? u.cfg (u.fr l) e (source g) = .ok (.bool true))
    (h : Holds u fs l e) : Holds u (remember fs g) l e := by
  cases g <;> try exact h
  rename_i op x y
  cases op <;> try exact h
  all_goals
    intro a b mem i j hi hj
    rcases List.mem_cons.mp mem with p | p
    · cases p
      rw [srcBin,bin,Stele.evalExpr?.eq_23 _ _ _ _ _ _ (by decide) (by decide),hi,hj] at ok
      change Stele.EvalResult.ok (Stele.Value.bool (decide ((j : Int) ≤ (i : Int)))) =
        Stele.EvalResult.ok (Stele.Value.bool true) at ok
      exact Int.ofNat_le.mp (of_decide_eq_true (Stele.Value.bool.inj (Stele.EvalResult.ok.inj ok)))
    · exact h a b p i j hi hj

set_option backward.match.sparseCases false in
private theorem stable_eval {writes : List String}
    (env : e'.executionEnv = e.executionEnv) (same : Rest writes l l') (a : Expr)
    (ok : stable writes a = true) :
    Stele.evalExpr? u.cfg (u.fr l') e' (source a) =
    Stele.evalExpr? u.cfg (u.fr l) e (source a) := by
  cases a with
  | intLit | boolLit => simp only [srcInt,srcBool,Stele.evalExpr?.eq_1,Stele.evalExpr?.eq_2]
  | var n =>
    have ne : n ∉ writes := by
      intro mem
      have hm : writes.any (fun x => x == n) = true := List.any_eq_true.mpr ⟨n,mem,by simp⟩
      simp [stable, hm] at ok
    have eq := same n ne
    have pub : secret n = false := by
      have := (Bool.and_eq_true_iff.mp ok).1
      simpa using this
    simp only [Data.get?,pub,Bool.false_eq_true,↓reduceIte] at eq
    simp only [srcVar, Stele.evalExpr?.eq_10, Site.fr, eq]
  | env f =>
    cases f <;> simp only [srcSender,srcValue, Stele.evalExpr?.eq_11, Stele.envValue, env]
  | storage | mapped | extra => contradiction
  | unary op x =>
    cases op
    simp only [srcNot,Stele.evalExpr?.eq_20,stable_eval env same x ok]
  | inRange ty x =>
    rw [srcRange,Stele.evalExpr?.eq_26,Stele.evalExpr?.eq_26, stable_eval env same x ok]
  | binary o x y =>
    obtain ⟨cx,cy⟩ := Bool.and_eq_true_iff.mp ok
    have hx := stable_eval env same x cx
    have hy := stable_eval env same y cy
    rw [srcBin]
    by_cases ha : bin o = .and
    · rw [ha,Stele.evalExpr?.eq_21,Stele.evalExpr?.eq_21,hx,hy]
    by_cases ho : bin o = .or
    · rw [ho,Stele.evalExpr?.eq_22,Stele.evalExpr?.eq_22,hx,hy]
    rw [Stele.evalExpr?.eq_23 _ _ _ _ _ _ ha ho,Stele.evalExpr?.eq_23 _ _ _ _ _ _ ha ho,hx,hy]

theorem retain_ok {writes : List String} {t t' : State}
    (left : Aligned u l e t) (h : Holds u fs l e)
    (right : Aligned u l' e' t') (same : Rest writes l l') :
    Holds u (retain writes fs) l' e' := by
  intro x y mem a b
  obtain ⟨m,ok⟩ := List.mem_filter.mp mem
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp ok
  have env := right.env.trans left.env.symm
  rw [stable_eval (u := u) env same x hx, stable_eval (u := u) env same y hy]
  exact h _ _ m a b

theorem requireFacts {x : Stele.Expr} {y : Expr} {b : Block} (h : Ingest.exprIn u.b x = .ok y) :
    NextFacts u b (.require x) (Holds u fs) (Holds u (remember fs y)) := by
  rw [shape h]
  rintro ⟨_,_⟩ _ _ ⟨_,_⟩ _ _ _ valid ex _ _
  cases ex with
  | requireTrue ok => exact remembered ok valid

theorem emitFacts {name args} {b : Block} :
    NextFacts u b (.emit name args) (Holds u fs) (Holds u fs) := by
  rintro ⟨_,_⟩ _ _ ⟨_,_⟩ _ _ _ valid ex _ _
  cases ex
  exact valid

theorem retainFacts {b : Block} {x : Stele.Stmt} :
    NextFacts u b x (Holds u fs) (Holds u (retain b.writes fs)) :=
  fun left h _ right same => retain_ok left h right same

theorem clearFacts {b : Block} {x : Stele.Stmt} :
    NextFacts u b x (Holds u fs) (Holds u []) :=
  fun _ _ _ _ _ => noFacts

end SteleBridge.Elab
