import SteleBridge.TempWrite
import SteleBridge.SetImmutable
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
  ∀ {y}, Admission.checkedIn u.b y = true →
    Reads u (expr u.slots y false) (source y)

variable {u : Site} {fs : Admission.Facts}

private theorem guarded_ok {y} (h : Admission.guardedIn u.b fs y = true) :
    ∃ l r, y = .binary .sub l r ∧
      Admission.checkedIn u.b l = true ∧ Admission.checkedIn u.b r = true ∧ (l,r) ∈ fs := by
  cases y <;> try contradiction
  rename_i o x z
  cases o <;> try contradiction
  obtain ⟨both,any⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p,m,eq⟩ := List.any_eq_true.mp any
  obtain ⟨hx,hz⟩ := Bool.and_eq_true_iff.mp eq
  have e : p = (x,z) := Prod.ext (of_decide_eq_true hx) (of_decide_eq_true hz)
  exact ⟨x,z,rfl,(Bool.and_eq_true_iff.mp both).1,(Bool.and_eq_true_iff.mp both).2,e ▸ m⟩

private theorem read_ok (exp : ExprSound u) {x y} (ing : Ingest.exprIn u.b x = .ok y)
    (adm : Admission.expressionIn u.b y fs = .ok ()) :
    Reads u (expr u.slots y false) x (Holds u fs) := by
  rw [shape ing]
  intro l e t h valid
  unfold Admission.expressionIn at adm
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
    (ing : List.mapM (Ingest.exprIn u.b) xs = .ok ys)
    (adm : Admission.argumentsIn u.b fs ys = .ok ()) :
    List.Forall₂ (fun x y => Reads u (expr u.slots y false) x (Holds u fs)) xs ys := by
  induction xs generalizing ys with
  | nil => cases ing; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at ing
    cases ex : Ingest.exprIn u.b x <;> rw [ex] at ing
    · cases ing
    cases es : List.mapM (Ingest.exprIn u.b) xs <;> rw [es] at ing <;> cases ing
    rename_i y ys
    obtain ⟨hx,ht⟩ := both (a := Admission.expressionIn u.b y fs) (b := Admission.argumentsIn u.b fs ys) adm
    exact .cons (read_ok exp ex hx) (ih es ht)

private theorem fresh {b : Block} {xs : List Stele.Stmt}
    (ok : Correct u b (Seq u xs) (Holds u [])) : Correct u b (Seq u xs) :=
  fun al _ => ok al noFacts

mutual
  private theorem scan_ok {fs : Admission.Facts} (exp : ExprSound u) (xs : List Stele.Stmt) {ys}
      (ing : Ingest.blockIn u.b xs = .ok ys) (adm : Admission.scanIn u.b fs ys = .ok ()) :
      Correct u (stmts u.slots ys) (Seq u xs) (Holds u fs) := by
    cases xs with
    | nil => cases ing; exact emptyBlock
    | cons x xs =>
      change (do return (← Ingest.stmtIn u.b x) :: (← Ingest.blockIn u.b xs)) = Except.ok ys at ing
      cases h : Ingest.stmtIn u.b x <;> rw [h] at ing
      · cases ing
      cases t : Ingest.blockIn u.b xs <;> rw [t] at ing <;> cases ing
      rename_i y ys
      obtain ⟨hx,ht⟩ := both (a := Admission.statementIn u.b fs y)
        (b := Admission.scanIn u.b (Admission.advance fs y) ys) adm
      obtain ⟨a,b⟩ := statement_ok exp x h hx
      exact sequence_ok a (scan_ok exp xs t ht) b

  private theorem statement_ok {fs : Admission.Facts} (exp : ExprSound u) (x : Stele.Stmt) {y}
      (ing : Ingest.stmtIn u.b x = .ok y) (adm : Admission.statementIn u.b fs y = .ok ()) :
      Correct u (stmt u.slots y) (S u x) (Holds u fs) ∧
      NextFacts u (stmt u.slots y) x (Holds u fs) (Holds u (Admission.advance fs y)) := by
    cases x <;> try contradiction
    case letDecl n a v =>
      change (do
        if secret n then throw "reserved name"
        return .letDecl n (← a.mapM Ingest.abi) (← Ingest.exprIn u.b v)) = Except.ok y at ing
      cases pub : secret n <;> rw [pub] at ing
      case true => cases ing
      change (do return .letDecl n (← a.mapM Ingest.abi) (← Ingest.exprIn u.b v)) = Except.ok y at ing
      cases ty : a.mapM Ingest.abi <;> rw [ty] at ing
      · cases ing
      cases e : Ingest.exprIn u.b v <;> rw [e] at ing <;> cases ing
      exact ⟨let_ok (read_ok exp e adm) n _ a pub,retainFacts⟩
    case assign loc r v =>
      rcases r with ⟨n,xs⟩
      cases loc with
      | transient =>
        change (do return .tstore (← Ingest.transientSlot u.b n) (← Ingest.keysIn u.b xs) (← Ingest.exprIn u.b v)) = Except.ok y at ing
        cases ent : Ingest.transientSlot u.b n <;> rw [ent] at ing
        · cases ing
        cases ks : Ingest.keysIn u.b xs <;> rw [ks] at ing
        · cases ing
        cases e : Ingest.exprIn u.b v <;> rw [e] at ing <;> cases ing
        rename_i entry keys rhs
        unfold Ingest.transientSlot at ent
        split at ent
        · rename_i r h
          cases ent
          have name := List.find?_some h
          simp only [beq_iff_eq] at name
          subst n
          obtain ⟨hx,hk⟩ := both (a := Admission.expressionIn u.b rhs fs)
            (b := do unless Admission.member entry u.b.transient && Admission.checkedKeysIn u.b keys do
              throw "invalid transient slot") adm
          split at hk <;> try contradiction
          rename_i good
          obtain ⟨m,c⟩ := Bool.and_eq_true_iff.mp good
          exact ⟨temp_ok (Admission.mem m) (read_ok exp e hx) ks c,clearFacts⟩
        · contradiction
      | localVar =>
        cases xs with
        | cons =>
          change (do
            if secret n then throw "reserved name"
            throw "non-scalar reference") = Except.ok y at ing
          cases pub : secret n <;> rw [pub] at ing <;> cases ing
        | nil =>
          change (do
            if secret n then throw "reserved name"
            return .assign .localVar n (← Ingest.exprIn u.b v)) = Except.ok y at ing
          cases pub : secret n <;> rw [pub] at ing
          case true => cases ing
          change (do return .assign .localVar n (← Ingest.exprIn u.b v)) = Except.ok y at ing
          cases e : Ingest.exprIn u.b v <;> rw [e] at ing <;> cases ing
          exact ⟨assign_ok (read_ok exp e adm) n pub,retainFacts⟩
      | storage =>
        cases xs with
        | nil =>
          change (do
            if secret n then throw "reserved name"
            return .assign .storage n (← Ingest.exprIn u.b v)) = Except.ok y at ing
          cases pub : secret n <;> rw [pub] at ing
          case true => cases ing
          change (do return .assign .storage n (← Ingest.exprIn u.b v)) = Except.ok y at ing
          cases e : Ingest.exprIn u.b v <;> rw [e] at ing <;> cases ing
          exact ⟨slot_ok (read_ok exp e adm) n,retainFacts⟩
        | cons x xs =>
          change (do return .storeMap n (← Ingest.keysIn u.b (x::xs)) (← Ingest.exprIn u.b v)) = Except.ok y at ing
          cases ks : Ingest.keysIn u.b (x::xs) <;> rw [ks] at ing
          · cases ing
          cases e : Ingest.exprIn u.b v <;> rw [e] at ing <;> cases ing
          rename_i keys rhs
          obtain ⟨exprOk,keyOk⟩ := both (a := Admission.expressionIn u.b rhs fs)
            (b := do unless Admission.checkedKeysIn u.b keys do throw "unchecked arithmetic in mapping key") adm
          have ck : Admission.checkedKeysIn u.b keys = true := by
            cases hk : Admission.checkedKeysIn u.b keys
            · rw [hk] at keyOk; cases keyOk
            · rfl
          exact ⟨map_ok n (read_ok exp e exprOk) ks ck,retainFacts⟩
    case setImmutable n v =>
      conv at ing => lhs; whnf
      cases ctor : u.b.ctor <;> rw [ctor] at ing
      case false => cases ing
      cases h : u.b.immutables.find? (·.name == n) <;> rw [h] at ing
      · cases ing
      cases e : Ingest.exprIn u.b v <;> rw [e] at ing <;> cases ing
      have name := List.find?_some h
      simp only [beq_iff_eq] at name
      subst n
      exact ⟨setImmutable_ok (List.mem_of_find?_eq_some h) ctor (read_ok exp e adm),retainFacts⟩
    case emit n args =>
      change (do return .emit n (← args.mapM (Ingest.exprIn u.b))) = Except.ok y at ing
      cases e : args.mapM (Ingest.exprIn u.b) <;> rw [e] at ing <;> cases ing
      exact ⟨emit_ok n (args_ok exp e adm),emitFacts⟩
    case require v =>
      change (Stmt.require <$> Ingest.exprIn u.b v) = Except.ok y at ing
      cases e : Ingest.exprIn u.b v <;> rw [e] at ing <;> cases ing
      exact ⟨require_ok (read_ok exp e adm), requireFacts e⟩
    case ite cond xs ys =>
      change (do return .ite (← Ingest.exprIn u.b cond) (← Ingest.blockIn u.b xs) (← Ingest.blockIn u.b ys)) = Except.ok y at ing
      cases e : Ingest.exprIn u.b cond <;> rw [e] at ing
      · cases ing
      cases a : Ingest.blockIn u.b xs <;> rw [a] at ing
      · cases ing
      cases b : Ingest.blockIn u.b ys <;> rw [b] at ing <;> cases ing
      rename_i c left right
      obtain ⟨g,h⟩ := both (a := Admission.expressionIn u.b c fs)
        (b := do Admission.statementsIn u.b left; Admission.statementsIn u.b right) adm
      obtain ⟨hx,hy⟩ := both h
      exact ⟨branch_ok (read_ok exp e g) (fresh (scan_ok exp xs a hx))
        (fresh (scan_ok exp ys b hy)),clearFacts⟩
    case «while» cond xs =>
      change (do return .while (← Ingest.exprIn u.b cond) (← Ingest.blockIn u.b xs)) = Except.ok y at ing
      cases e : Ingest.exprIn u.b cond <;> rw [e] at ing
      · cases ing
      cases a : Ingest.blockIn u.b xs <;> rw [a] at ing <;> cases ing
      rename_i c body
      obtain ⟨g,hx⟩ := both (a := Admission.expressionIn u.b c) (b := Admission.statementsIn u.b body) adm
      exact ⟨Correct.restrict (loop_ok (fun al _ => read_ok exp e g al noFacts)
        (fresh (scan_ok exp xs a hx))),clearFacts⟩
    case internalCall n args dest =>
      change (do return .internalCall n (← args.mapM (Ingest.exprIn u.b)) dest) = Except.ok y at ing
      cases e : args.mapM (Ingest.exprIn u.b) <;> rw [e] at ing <;> cases ing
      cases adm
    case «return» args =>
      rcases args with _ | ⟨v,_|_⟩
      · cases ing; exact ⟨void_ok,clearFacts⟩
      · change (do return .return [← Ingest.exprIn u.b v]) = Except.ok y at ing
        cases e : Ingest.exprIn u.b v <;> rw [e] at ing <;> cases ing
        change (if u.b.ctor then Except.error "explicit constructor return" else Admission.expressionIn u.b _ fs) = .ok () at adm
        split at adm <;> try contradiction
        exact ⟨returning_ok (read_ok exp e adm),clearFacts⟩
      · cases ing
end

theorem statements_ok (exp : ExprSound u) (xs : List Stele.Stmt) {ys}
    (ing : Ingest.blockIn u.b xs = .ok ys) (adm : Admission.statementsIn u.b ys = .ok ()) :
    Correct u (stmts u.slots ys) (Seq u xs) :=
  fresh (scan_ok exp xs ing adm)

end SteleBridge.Elab
