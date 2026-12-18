import SteleBridge.Block
import SteleBridge.Pack

/-! # Conditional execution and rejoining local frames -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

variable {u : Site} {Γ Δ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ}
    {ctrl : Control Δ} {exit : Exit Δ} {k : Tail Δ} {fuel : Nat}
    {l : Data} {e : EVM.State} {t : State} {out : Obs u Δ}
    {a b : Block} {expr : Stele.Expr} {xs ys : List Stele.Stmt}

theorem Post.widen {x w w' z} (post : Post u l w exit k fuel ctrl x z)
    (incl : ∀ n ∈ w, n ∈ w') : Post u l w' exit k fuel ctrl x z := by
  cases post with
  | normal al rest sy c r =>
    exact .normal al (fun n h => rest n (fun j => h (incl _ j))) sy c r
  | returned al rep => exact .returned al rep
  | broke al rest pk => exact .broke al (fun n h => rest n (fun j => h (incl _ j))) pk
  | continued al rest pk => exact .continued al (fun n h => rest n (fun j => h (incl _ j))) pk
  | reverted => exact .reverted
  | forbidden hp => exact .forbidden hp

private theorem eitherArm {g : Bool × B Γ} {x y : C Γ Δ}
    (yes : Correct u a (Seq u xs)) (no : Correct u b (Seq u ys))
    (al : Aligned u l e t) (frameOk : Sync s ρ l)
    (ev : Stele.evalExpr? u.cfg (u.fr l) e expr = .ok (.bool (asBool g.1 (prod g.2 ρ))))
    (arms : a.run s exit ctrl k = .ok x ∧ b.run s exit ctrl k = .ok y)
    (path : cmd (machineFor u.p) (Internal.choose g x y) ρ t fuel = some out) :
    ∃ result, S u (.ite expr xs ys) (u.fr l) e result ∧
      Post u l (a.changes ++ b.changes) exit k fuel ctrl result out := by
  have sync := frameOk
  obtain ⟨left,right⟩ := arms
  rw [cmd_choose,test_eq] at path
  split at path
  next hg =>
    rw [hg] at ev
    obtain ⟨r,ex,post⟩ := yes al True.intro sync exit ctrl k left path
    exact ⟨r,.iteTrue ev ex,post.widen (fun _ h => List.mem_append_left _ h)⟩
  next hg =>
    rw [Bool.eq_false_iff.mpr hg] at ev
    obtain ⟨r,ex,post⟩ := no al True.intro sync exit ctrl k right path
    exact ⟨r,.iteFalse ev ex,post.widen (fun _ h => List.mem_append_right _ h)⟩

/-- Elaboration of the continuation is only necessary on the normal edge. -/
theorem joined {A : Sonatina.Sequent.Ty Unit} {d : C Γ (A :: Δ)}
    {f : Unit → Checked (TCons L A Γ Δ)} {code} (ok : joinTail d f = .ok code)
    (path : cmd (machineFor u.p) code ρ t fuel = some out) :
    ∃ z tail, cmd (machineFor u.p) d ρ t fuel = some z ∧
      (∀ v t, z = .inr (.inl v,t) → f () = .ok tail) ∧
      Fuel.resume (Sum.elim (cons (machineFor u.p) tail ρ) Fuel.ret) z fuel = some out := by
  obtain ⟨_,g,_,e,d⟩ := d
  cases e with
  | skip e =>
    cases ok
    unfold cmd at path ⊢
    dsimp only at path ⊢
    rw [Builder.skipCmd,path]
    cases out with
    | inl => exact ⟨_,drop Internal.fail,rfl,⟨fun _ _ eq => (by cases eq),rfl⟩⟩
    | inr y => cases y; exact ⟨_,drop Internal.fail,rfl,⟨fun _ _ eq => (by cases eq),rfl⟩⟩
  | keep e =>
    rw [joinTail] at ok
    cases hu : f () <;> rw [hu] at ok <;> cases ok
    rw [cmd_join] at path
    simp only [Fuel.bind] at path
    cases arm : cmd (machineFor u.p) ⟨_,g,_,.keep e,d⟩ ρ t fuel <;> rw [arm] at path
    · cases path
    exact ⟨_,_,rfl,fun _ _ _ => rfl,path⟩

theorem rejoin {w result z}
    {tail : TCons L (frame (locals w s)) Γ Δ}
    (frameOk : Sync s ρ l) (hu : ∀ v t, z = .inr (.inl v,t) → unpack k (locals w s) s = .ok tail)
    (post : Post u l w exit.lift (Internal.resume (locals w s) .here) fuel ctrl.lift result z)
    (path : Fuel.resume (Sum.elim (cons (machineFor u.p) tail ρ) Fuel.ret) z fuel = some out) :
    Post u l w exit k fuel ctrl result out := by
  generalize eq : ctrl.lift = ctrl' at post
  cases post with
  | reverted => cases path; exact .reverted
  | forbidden hp => cases path; exact .forbidden hp
  | returned al rep =>
    cases exit; · exact False.elim rep
    cases path; exact .returned al rep
  | broke al rest pk =>
    cases ctrl <;> cases eq
    cases path
    exact .broke al rest pk
  | continued al rest pk =>
    cases ctrl <;> cases eq
    cases path
    exact .continued al rest pk
  | @normal _ Γ₁ l' e' t' z s' ρ' d al rest sy build go =>
    rw [Internal.resume] at build
    cases eq : pack s' (locals w s) <;> rw [eq] at build <;> cases build
    rw [cmd_cut,cons_covar] at go
    cases go
    obtain ⟨_,_,_,_,h,sy',run⟩ :=
      unpack_ok frameOk (hu _ _ rfl) ⟨rest,pack_ok sy eq⟩ (machineFor u.p)
    exact .normal al rest sy' h (by rw [← run]; exact path)

theorem branch_ok {pre : Assume} {test : Eval} {cond : Stele.Expr}
    (read : Reads u test cond pre) (yes : Correct u a (Seq u xs)) (no : Correct u b (Seq u ys)) :
    Correct u (branchBlock test a b) (S u (.ite cond xs ys)) pre := by
  intro l e t al valid Γ Δ s ρ sync exit ctrl k d fuel out hc run
  dsimp only [branchBlock] at hc
  rcases asCond_ok (read al valid) sync hc run with
    ⟨ev,rfl⟩ | ⟨Γ₁,j,g,x,ρ',ht,sel,ev,path⟩
  · exact ⟨_,.iteCondRevert ev,.reverted⟩
  let scope := shift j s
  have sy : Sync scope ρ' l := sync.shift j sel
  let live := retainScalars (a.hidden ++ b.hidden) scope
  let vs := locals (a.changes ++ b.changes) live
  let next : Tail (frame vs :: Δ) := Internal.resume vs .here
  let ret : Exit (frame vs :: Δ) := exit.lift
  dsimp only [Bind.bind,Except.bind] at ht
  cases ay : a.run scope ret ctrl.lift next <;> rw [ay] at ht
  · cases ht
  cases by' : b.run scope ret ctrl.lift next <;> rw [by'] at ht
  · cases ht
  obtain ⟨_,_,arm,hu,go⟩ := joined ht path
  obtain ⟨r,ex,post⟩ := eitherArm yes no al sy ev ⟨ay,by'⟩ arm
  exact ⟨r,ex,rejoin (sy.retainScalars _) hu post go⟩

end SteleBridge.Elab
