import SteleBridge.Ingested
import SteleBridge.TypedCall
import SteleBridge.SetImmutable
import SteleBridge.Events
import SteleBridge.Guard
import SteleBridge.Internal
import SteleBridge.For
import SteleBridge.Branch

/-! # Structural simulation of admitted statement lists -/

set_option autoImplicit false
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

private theorem singleton {xs : List Stele.Expr} {y}
    (ing : xs.mapM (Ingest.exprIn u.b) = .ok [y]) :
    ∃ x, xs = [x] ∧ Ingest.exprIn u.b x = .ok y := by
  rcases xs with _|⟨x,_|⟨z,zs⟩⟩
  · cases ing
  · rw [List.mapM_cons] at ing
    obtain ⟨y,h,rest⟩ := Ingest.bind_ok ing
    cases rest
    exact ⟨x,rfl,h⟩
  · rw [List.mapM_cons] at ing
    obtain ⟨_,_,ing⟩ := Ingest.bind_ok ing
    obtain ⟨ys,hy,h⟩ := Ingest.bind_ok ing
    rw [List.mapM_cons] at hy
    obtain ⟨_,_,hy⟩ := Ingest.bind_ok hy
    obtain ⟨_,_,r⟩ := Ingest.bind_ok hy
    cases r
    cases h

private theorem noData {d : Stele.Expr} (h : Ingest.noData d = .ok ()) :
    d = .newBytes (.intLit 0) := by
  cases d <;> try contradiction
  rename_i x
  cases x <;> try contradiction
  rename_i n
  rcases n with ⟨_|_⟩ | _
  · rfl
  · contradiction
  · contradiction

private theorem method_ok {n m} (h : Ingest.method u.b n = .ok m) :
    m.name = n ∧ MatchesABI u.cfg m := by
  unfold Ingest.method at h
  split at h
  · rename_i a found
    cases h
    have same := List.find?_some found
    exact ⟨beq_iff_eq.mp same,u.agree.2.2.1.2 _ (u.methods _ (List.mem_of_find?_eq_some found))⟩
  · cases h

section
variable {recv pay : Stele.Expr} {kind : CallKind} {a b : Expr} {ret : String} {names : List String}
    {perm : Bool} {m : External} {args : List Stele.Expr} {ys : List Expr}

private theorem call_ok (exp : ExprSound u) (r : Ingest.exprIn u.b recv = .ok a)
    (e : Ingest.exprIn u.b pay = .ok b)
    (adm : Admission.callIn u.b fs kind a b (ret :: names) = .ok ()) :
    secret ret = false ∧ SentFrom u (Holds u fs) (rawFormat kind) recv pay
      (expr u.slots a false) (expr u.slots b false) [] [] := by
  unfold Admission.callIn at adm
  cases chan : Admission.channel kind b (ret :: names) <;> rw [chan] at adm
  · cases adm
  have ok : (do Admission.expressionIn u.b a fs; Admission.expressionIn u.b b fs) = Except.ok () := adm
  obtain ⟨p,q⟩ := both ok
  simp only [Admission.channel,List.all_cons,Bool.and_eq_true,Bool.not_eq_true',
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at chan
  refine ⟨chan.1.1,read_ok exp r p,read_ok exp e q,.nil,?_,by exact (by decide : 0 + 0 * 32 < Sonatina.wordMod)⟩
  exact chan.2.imp_right fun z => (shape e).trans (by rw [z]; rfl)

private theorem typed_ok (exp : ExprSound u) (r : Ingest.exprIn u.b recv = .ok a)
    (e : Ingest.exprIn u.b pay = .ok b)
    (argsOk : args.mapM (Ingest.exprIn u.b) = .ok ys)
    (adm : Admission.typedIn u.b fs perm a b (ret :: names) m ys = .ok ()) :
    secret ret = false ∧ SentFrom u (Holds u fs) (typedFormat perm m) recv pay
      (expr u.slots a false) (expr u.slots b false) args ys := by
  unfold Admission.typedIn at adm
  by_cases small : m.selector < Nat.pow 2 32 ∧ 4 + m.params.length * 32 < Sonatina.wordMod
  · rw [if_pos small] at adm
    obtain ⟨q,h⟩ := both (a := Admission.callIn u.b fs (.ofPerm perm) a b (ret :: names))
      (b := Admission.argumentsIn u.b fs ys) adm
    obtain ⟨pub,sent⟩ := call_ok exp r e q
    exact ⟨pub,sent.receive,sent.send,args_ok exp argsOk h,sent.payable,small.2⟩
  · rw [if_neg small] at adm; cases adm

end

private theorem fresh {b : Block} {xs : List Stele.Stmt}
    (ok : Correct u b (Seq u xs) (Holds u [])) : Correct u b (Seq u xs) :=
  fun al _ => ok al noFacts

mutual
  private theorem scan_ok {fs : Admission.Facts} (exp : ExprSound u) (lib : Invoke.Ready u) (xs : List Stele.Stmt) {ys}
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
      obtain ⟨a,b⟩ := statement_ok exp lib x h hx
      exact sequence_ok a (scan_ok exp lib xs t ht) b

  private theorem statement_ok {fs : Admission.Facts} (exp : ExprSound u) (lib : Invoke.Ready u) (x : Stele.Stmt) {y}
      (ing : Ingest.stmtIn u.b x = .ok y) (adm : Admission.statementIn u.b fs y = .ok ()) :
      Correct u (stmt u.slots y) (S u x) (Holds u fs) ∧
      NextFacts u (stmt u.slots y) x (Holds u fs) (Holds u (Admission.advance fs y)) := by
    cases x <;> try contradiction
    case lowLevelCall recv pay data ok bytes perm =>
      conv at ing => lhs; whnf
      obtain ⟨_,empty,ing⟩ := Ingest.bind_ok ing
      obtain ⟨_,r,ing⟩ := Ingest.bind_ok ing
      obtain ⟨_,e,ing⟩ := Ingest.bind_ok ing
      cases ing
      cases noData empty
      obtain ⟨pub,sent⟩ := call_ok exp r e (fs := fs) (kind := .ofPerm perm) (ret := ok) (names := [bytes]) adm
      cases perm <;> exact ⟨raw_ok pub sent,clearFacts⟩
    case delegateCall recv data ok bytes =>
      conv at ing => lhs; whnf
      obtain ⟨_,empty,ing⟩ := Ingest.bind_ok ing
      obtain ⟨_,r,ing⟩ := Ingest.bind_ok ing
      cases ing
      cases noData empty
      have e : Ingest.exprIn u.b (.intLit 0) = .ok (.intLit 0) := rfl
      obtain ⟨pub,sent⟩ := call_ok exp r e (fs := fs) (kind := .delegatecall) (ret := ok) (names := [bytes]) adm
      exact ⟨raw_ok pub sent,clearFacts⟩
    case externalCall recv name pay args ret perm =>
      conv at ing => lhs; whnf
      obtain ⟨_,r,ing⟩ := Ingest.bind_ok ing
      obtain ⟨_,e,ing⟩ := Ingest.bind_ok ing
      obtain ⟨m,query,ing⟩ := Ingest.bind_ok ing
      obtain ⟨_,params,ing⟩ := Ingest.bind_ok ing
      cases ing
      obtain ⟨rfl,abi⟩ := method_ok query
      obtain ⟨pub,sent⟩ := typed_ok exp r e params (fs := fs) (perm := perm) (ret := ret) (names := []) (m := m) adm
      exact ⟨external_ok pub abi sent,clearFacts⟩
    case checkedCall recv name pay args ret ts err es perm =>
      conv at ing => lhs; whnf
      obtain ⟨a,r,ing⟩ := Ingest.bind_ok ing
      obtain ⟨b,e,ing⟩ := Ingest.bind_ok ing
      obtain ⟨m,query,ing⟩ := Ingest.bind_ok ing
      obtain ⟨ys,params,ing⟩ := Ingest.bind_ok ing
      obtain ⟨left,y,ing⟩ := Ingest.bind_ok ing
      obtain ⟨right,n,ing⟩ := Ingest.bind_ok ing
      cases ing
      obtain ⟨rfl,abi⟩ := method_ok query
      obtain ⟨h,rest⟩ := both (a := Admission.typedIn u.b fs perm a b [ret,err] m ys)
        (b := do Admission.scanIn u.b [] left; Admission.scanIn u.b [] right) adm
      obtain ⟨hy,hn⟩ := both rest
      obtain ⟨pub,sent⟩ := typed_ok exp r e params h
      exact ⟨checked_ok pub abi sent (fresh (scan_ok exp lib ts y hy))
        (fresh (scan_ok exp lib es n hn)),clearFacts⟩
    case letGas n =>
      cases ing
      have pub : secret n = false := by
        cases hp : secret n
        · rfl
        · change (if secret n then Except.error "reserved name" else .ok ()) = .ok () at adm
          rw [hp] at adm; cases adm
      exact ⟨gas_ok n pub,clearFacts⟩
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
      exact ⟨branch_ok (read_ok exp e g) (fresh (scan_ok exp lib xs a hx))
        (fresh (scan_ok exp lib ys b hy)),clearFacts⟩
    case «break» =>
      cases ing
      exact ⟨Correct.restrict break_ok,clearFacts⟩
    case «continue» =>
      cases ing
      exact ⟨Correct.restrict continue_ok,clearFacts⟩
    case «for» init cond post xs =>
      change (do
        return .for (← Ingest.blockIn u.b init) (← Ingest.exprIn u.b cond)
          (← Ingest.blockIn u.b post) (← Ingest.blockIn u.b xs)) = Except.ok y at ing
      cases i : Ingest.blockIn u.b init <;> rw [i] at ing
      · cases ing
      cases e : Ingest.exprIn u.b cond <;> rw [e] at ing
      · cases ing
      cases p : Ingest.blockIn u.b post <;> rw [p] at ing
      · cases ing
      cases a : Ingest.blockIn u.b xs <;> rw [a] at ing <;> cases ing
      rename_i setup c tail body
      obtain ⟨hi,h⟩ := both (a := Admission.statementsIn u.b setup)
        (b := do
          Admission.expressionIn u.b c
          Admission.statementsIn u.b tail
          Admission.statementsIn u.b body) adm
      obtain ⟨g,h⟩ := both h
      obtain ⟨hp,hx⟩ := both h
      exact ⟨Correct.restrict (for_ok (fresh (scan_ok exp lib init i hi))
        (fun al _ => read_ok exp e g al noFacts) (fresh (scan_ok exp lib post p hp))
        (fresh (scan_ok exp lib xs a hx))),clearFacts⟩
    case «while» cond xs =>
      change (do return .while (← Ingest.exprIn u.b cond) (← Ingest.blockIn u.b xs)) = Except.ok y at ing
      cases e : Ingest.exprIn u.b cond <;> rw [e] at ing
      · cases ing
      cases a : Ingest.blockIn u.b xs <;> rw [a] at ing <;> cases ing
      rename_i c body
      obtain ⟨g,hx⟩ := both (a := Admission.expressionIn u.b c) (b := Admission.statementsIn u.b body) adm
      exact ⟨Correct.restrict (loop_ok (fun al _ => read_ok exp e g al noFacts)
        (fresh (scan_ok exp lib xs a hx))),clearFacts⟩
    case internalCall n args dest =>
      change (do Ingest.resolve u.b n (← args.mapM (Ingest.exprIn u.b)) dest) = Except.ok y at ing
      obtain ⟨values,e,ing⟩ := Ingest.bind_ok ing
      change Ingest.resolve u.b n values dest = .ok y at ing
      unfold Ingest.resolve at ing
      cases lookup : u.b.procedures.find? (·.name == n) <;> rw [lookup] at ing
      · cases ing; cases adm
      rcases values with _|⟨a,_|_⟩ <;> try contradiction
      cases pub : secret dest <;> rw [pub] at ing <;> cases ing
      obtain ⟨x,rfl,hx⟩ := singleton e
      exact ⟨Invoke.invoke_ok lib lookup (read_ok exp hx adm) dest pub,clearFacts⟩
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
  by
    have lib : Invoke.Ready u := by
      apply Invoke.ready
      intro xs ys ing adm
      have sound : ExprSound (Invoke.localSite u) :=
        by intro _ checked _ _ _ align _; exact exprSourceSim align.ctx checked
      have empty : Invoke.Ready (Invoke.localSite u) := by intro _ _ h; cases h
      intro l e t h a; exact fresh (scan_ok sound empty xs ing adm) h a
    intro l e t h a; exact fresh (scan_ok exp lib xs ing adm) h a

end SteleBridge.Elab
