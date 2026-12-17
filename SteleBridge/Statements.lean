import SteleBridge.Events
import SteleBridge.Guard
import SteleBridge.While
import SteleBridge.Branch

/-! # Structural simulation of admitted statement lists -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Frontend.Stele Frontend.Stele.Internal

def ExprSound (u : Site) : Prop :=
  ∀ {y}, Admission.checked y = true →
    Reads u (expr u.slots y false) (source y)

variable {u : Site} {fs : Admission.Facts}

private theorem guarded_ok {y} (h : Admission.guarded fs y = true) :
    ∃ l r, y = .binary .sub l r ∧
      Admission.checked l = true ∧ Admission.checked r = true ∧ (l,r) ∈ fs := by
  cases y <;> try contradiction
  rename_i o x z
  cases o <;> try contradiction
  obtain ⟨both,any⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p,m,eq⟩ := List.any_eq_true.mp any
  obtain ⟨hx,hz⟩ := Bool.and_eq_true_iff.mp eq
  have e : p = (x,z) := Prod.ext (of_decide_eq_true hx) (of_decide_eq_true hz)
  exact ⟨x,z,rfl,(Bool.and_eq_true_iff.mp both).1,(Bool.and_eq_true_iff.mp both).2,e ▸ m⟩

private theorem read_ok (exp : ExprSound u) {x y} (ing : Ingest.expr x = .ok y)
    (adm : Admission.expression y fs = .ok ()) :
    Reads u (expr u.slots y false) x (Holds u fs) := by
  rw [shape ing]
  intro l e t h valid
  unfold Admission.expression at adm
  split at adm
  · rename_i ok
    rcases Bool.or_eq_true_iff.mp ok with quiet | guarded
    · exact exp quiet h True.intro
    obtain ⟨x,y,rfl,cx,cy,mem⟩ := guarded_ok guarded
    exact guardedSub (exp cx h True.intro) (exp cy h True.intro) (valid x y mem)
  · contradiction

private theorem both {a b : Except String Unit} (h : (do a; b) = .ok ()) :
    a = .ok () ∧ b = .ok () := by
  cases a with
  | error => cases h
  | ok val => cases val; exact ⟨rfl,h⟩

private theorem args_ok (exp : ExprSound u) {xs ys}
    (ing : List.mapM Ingest.expr xs = .ok ys)
    (adm : Admission.arguments fs ys = .ok ()) :
    List.Forall₂ (fun x y => Reads u (expr u.slots y false) x (Holds u fs)) xs ys := by
  induction xs generalizing ys with
  | nil => cases ing; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at ing
    cases ex : Ingest.expr x <;> rw [ex] at ing
    · cases ing
    cases es : List.mapM Ingest.expr xs <;> rw [es] at ing <;> cases ing
    rename_i y ys
    obtain ⟨hx,ht⟩ := both (a := Admission.expression y fs) (b := Admission.arguments fs ys) adm
    exact .cons (read_ok exp ex hx) (ih es ht)

private theorem fresh {b : Block} {xs : List Stele.Stmt}
    (ok : Correct u b (Seq u xs) (Holds u [])) : Correct u b (Seq u xs) :=
  fun al _ => ok al noFacts

mutual
  private theorem scan_ok {fs : Admission.Facts} (exp : ExprSound u) (xs : List Stele.Stmt) {ys}
      (ing : Ingest.block xs = .ok ys) (adm : Admission.scan fs ys = .ok ()) :
      Correct u (stmts u.slots ys) (Seq u xs) (Holds u fs) := by
    cases xs with
    | nil => cases ing; exact emptyBlock
    | cons x xs =>
      change (do return (← Ingest.stmt x) :: (← Ingest.block xs)) = Except.ok ys at ing
      cases h : Ingest.stmt x <;> rw [h] at ing
      · cases ing
      cases t : Ingest.block xs <;> rw [t] at ing <;> cases ing
      rename_i y ys
      obtain ⟨hx,ht⟩ := both (a := Admission.statement fs y)
        (b := Admission.scan (Admission.advance fs y) ys) adm
      obtain ⟨a,b⟩ := statement_ok exp x h hx
      exact sequence_ok a (scan_ok exp xs t ht) b

  private theorem statement_ok {fs : Admission.Facts} (exp : ExprSound u) (x : Stele.Stmt) {y}
      (ing : Ingest.stmt x = .ok y) (adm : Admission.statement fs y = .ok ()) :
      Correct u (stmt u.slots y) (S u x) (Holds u fs) ∧
      NextFacts u (stmt u.slots y) x (Holds u fs) (Holds u (Admission.advance fs y)) := by
    cases x <;> try contradiction
    case letDecl n a v =>
      change (do return .letDecl n (← a.mapM Ingest.abi) (← Ingest.expr v)) = Except.ok y at ing
      cases ty : a.mapM Ingest.abi <;> rw [ty] at ing
      · cases ing
      cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
      exact ⟨let_ok (read_ok exp e adm) n _ a,retainFacts⟩
    case assign loc r v =>
      rcases r with ⟨n,xs⟩
      cases loc with
      | transient => cases ing
      | localVar =>
        cases xs with
        | cons => cases ing
        | nil =>
          change (do return .assign .localVar n (← Ingest.expr v)) = Except.ok y at ing
          cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
          exact ⟨assign_ok (read_ok exp e adm) n,retainFacts⟩
      | storage =>
        cases xs with
        | nil =>
          change (do return .assign .storage n (← Ingest.expr v)) = Except.ok y at ing
          cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
          exact ⟨slot_ok (read_ok exp e adm) n,retainFacts⟩
        | cons x xs =>
          change (do return .storeMap n (← Ingest.keys (x::xs)) (← Ingest.expr v)) = Except.ok y at ing
          cases ks : Ingest.keys (x::xs) <;> rw [ks] at ing
          · cases ing
          cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
          rename_i keys rhs
          obtain ⟨exprOk,keyOk⟩ := both (a := Admission.expression rhs fs)
            (b := do unless Admission.checkedKeys keys do throw "unchecked arithmetic in mapping key") adm
          have ck : Admission.checkedKeys keys = true := by
            cases hk : Admission.checkedKeys keys
            · rw [hk] at keyOk; cases keyOk
            · rfl
          exact ⟨map_ok n (read_ok exp e exprOk) ks ck,retainFacts⟩
    case emit n args =>
      change (do return .emit n (← args.mapM Ingest.expr)) = Except.ok y at ing
      cases e : args.mapM Ingest.expr <;> rw [e] at ing <;> cases ing
      exact ⟨emit_ok n (args_ok exp e adm),emitFacts⟩
    case require v =>
      change (Stmt.require <$> Ingest.expr v) = Except.ok y at ing
      cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
      exact ⟨require_ok (read_ok exp e adm), requireFacts e⟩
    case ite cond xs ys =>
      change (do return .ite (← Ingest.expr cond) (← Ingest.block xs) (← Ingest.block ys)) = Except.ok y at ing
      cases e : Ingest.expr cond <;> rw [e] at ing
      · cases ing
      cases a : Ingest.block xs <;> rw [a] at ing
      · cases ing
      cases b : Ingest.block ys <;> rw [b] at ing <;> cases ing
      rename_i c left right
      obtain ⟨g,h⟩ := both (a := Admission.expression c fs)
        (b := do Admission.statements left; Admission.statements right) adm
      obtain ⟨hx,hy⟩ := both h
      exact ⟨branch_ok (read_ok exp e g) (fresh (scan_ok exp xs a hx))
        (fresh (scan_ok exp ys b hy)),clearFacts⟩
    case «while» cond xs =>
      change (do return .while (← Ingest.expr cond) (← Ingest.block xs)) = Except.ok y at ing
      cases e : Ingest.expr cond <;> rw [e] at ing
      · cases ing
      cases a : Ingest.block xs <;> rw [a] at ing <;> cases ing
      rename_i c body
      obtain ⟨g,hx⟩ := both (a := Admission.expression c) (b := Admission.statements body) adm
      exact ⟨Correct.restrict (loop_ok (fun al _ => read_ok exp e g al noFacts)
        (fresh (scan_ok exp xs a hx))),clearFacts⟩
    case internalCall n args dest =>
      change (do return .internalCall n (← args.mapM Ingest.expr) dest) = Except.ok y at ing
      cases e : args.mapM Ingest.expr <;> rw [e] at ing <;> cases ing
      cases adm
    case «return» args =>
      rcases args with _ | ⟨v,_|_⟩
      · cases ing; exact ⟨void_ok,clearFacts⟩
      · change (do return .return [← Ingest.expr v]) = Except.ok y at ing
        cases e : Ingest.expr v <;> rw [e] at ing <;> cases ing
        exact ⟨returning_ok (read_ok exp e adm),clearFacts⟩
      · cases ing
end

theorem statements_ok (exp : ExprSound u) (xs : List Stele.Stmt) {ys}
    (ing : Ingest.block xs = .ok ys) (adm : Admission.statements ys = .ok ()) :
    Correct u (stmts u.slots ys) (Seq u xs) :=
  fresh (scan_ok exp xs ing adm)

end SteleBridge.Elab
