import SteleBridge.Block
import SteleBridge.Pack

/-! # Conditional execution and rejoining local frames -/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sonatina.Sequent Sonatina.Binding Sonatina.Frontend Prelude
open Frontend.Stele Frontend.Stele.Internal Builder

variable {u : Site} {Γ D : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ}
    {ctrl : Control D} {ty : ResultKind} {i : Elem ty.shape D} {k : Tail D} {fuel : Nat}
    {l : Data} {e : EVM.State} {t : State} {out : Obs u D}
    {a b : Block} {expr : Stele.Expr} {xs ys : List Stele.Stmt}

theorem Post.widen {x w w' z} (post : Post u l w ty i k fuel ctrl x z)
    (incl : ∀ n ∈ w, n ∈ w') : Post u l w' ty i k fuel ctrl x z := by
  cases post with
  | normal al rest sy ns c r =>
    exact .normal al (fun n h => rest n (fun j => h (incl _ j))) sy ns c r
  | returned al rep => exact .returned al rep
  | broke al rest pk => exact .broke al (fun n h => rest n (fun j => h (incl _ j))) pk
  | continued al rest pk => exact .continued al (fun n h => rest n (fun j => h (incl _ j))) pk
  | reverted => exact .reverted
  | forbidden hp => exact .forbidden hp

private theorem eitherArm {g : Bool × B Γ} {x y : C D Γ}
    (yes : Correct u a (Seq u xs)) (no : Correct u b (Seq u ys))
    (al : Aligned u l e t) (frameOk : FrameSync s ρ l)
    (ev : Stele.evalExpr? u.cfg (u.fr l) e expr = .ok (.bool (asBool g.1 (prod g.2 ρ))))
    (arms : a.run s (.result ty i) ctrl k = .ok x ∧ b.run s (.result ty i) ctrl k = .ok y)
    (path : cmd (machineFor u.p) (Internal.choose g x y) ρ t fuel = some out) :
    ∃ result, S u (.ite expr xs ys) (u.fr l) e result ∧
      Post u l (a.writes ++ b.writes) ty i k fuel ctrl result out := by
  obtain ⟨sync,names⟩ := frameOk
  obtain ⟨left,right⟩ := arms
  rw [cmd_choose,test_eq] at path
  split at path
  next hg =>
    rw [hg] at ev
    obtain ⟨r,ex,post⟩ := yes al True.intro sync names ty i ctrl k left path
    exact ⟨r,.iteTrue ev ex,post.widen (fun _ h => List.mem_append_left _ h)⟩
  next hg =>
    rw [Bool.eq_false_iff.mpr hg] at ev
    obtain ⟨r,ex,post⟩ := no al True.intro sync names ty i ctrl k right path
    exact ⟨r,.iteFalse ev ex,post.widen (fun _ h => List.mem_append_right _ h)⟩

private theorem rejoin {w result z}
    {tail : TCons L (frame (locals w s)) D Γ}
    (frameOk : FrameSync s ρ l) (hu : unpack k (locals w s) s = .ok tail)
    (post : Post u l w ty (.there i) (Internal.resume (locals w s) .here) fuel ctrl.lift result z)
    (path : Fuel.resume (Sum.elim (cons (machineFor u.p) tail ρ) Fuel.ret) z fuel = some out) :
    Post u l w ty i k fuel ctrl result out := by
  generalize eq : ctrl.lift = ctrl' at post
  cases post with
  | reverted => cases path; exact .reverted
  | forbidden hp => cases path; exact .forbidden hp
  | returned al rep => cases path; exact .returned al rep
  | broke al rest pk =>
    cases ctrl <;> cases eq
    cases path
    exact .broke al rest pk
  | continued al rest pk =>
    cases ctrl <;> cases eq
    cases path
    exact .continued al rest pk
  | @normal _ Δ l' e' t' z s' ρ' d al rest sy ns build go =>
    rw [Internal.resume] at build
    cases eq : pack s' (locals w s) <;> rw [eq] at build <;> cases build
    rw [cmd_cut,cons_covar] at go
    cases go
    obtain ⟨_,_,_,_,h,sy',ns',run⟩ :=
      unpack_ok frameOk hu ⟨rest,pack_ok sy eq⟩ (machineFor u.p)
    exact .normal al rest sy' ns' h (by rw [← run]; exact path)

theorem branch_ok {pre : Assume} {test : Eval} {cond : Stele.Expr}
    (read : Reads u test cond pre) (yes : Correct u a (Seq u xs)) (no : Correct u b (Seq u ys)) :
    Correct u (branchBlock test a b) (S u (.ite cond xs ys)) pre := by
  intro l e t al valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
  dsimp only [branchBlock] at hc
  rcases asCond_ok (read al valid) sync hc run with
    ⟨ev,rfl⟩ | ⟨Δ,j,g,x,ρ',ht,sel,ev,path⟩
  · exact ⟨_,.iteCondRevert ev,.reverted⟩
  let scope := shift j s
  have sy : Sync scope ρ' l := sync.shift j sel
  have ns : Names scope := names.shift _
  split at ht
  · cases ay : a.run scope (.result ty i) ctrl k <;> rw [ay] at ht
    · cases ht
    cases by' : b.run scope (.result ty i) ctrl k <;> rw [by'] at ht <;> cases ht
    exact eitherArm yes no al ⟨sy,ns⟩ ev ⟨ay,by'⟩ path
  · let vs := locals (a.writes ++ b.writes) scope
    let next : Tail (frame vs :: D) := Internal.resume vs .here
    let ret : Exit (frame vs :: D) := Exit.result ty (.there i)
    dsimp only [Bind.bind,Except.bind,Pure.pure,Except.pure, Exit.lift] at ht
    cases hu : unpack k vs scope <;> rw [hu] at ht
    · cases ht
    cases ay : a.run scope ret ctrl.lift next <;> rw [ay] at ht
    · cases ht
    cases by' : b.run scope ret ctrl.lift next <;> rw [by'] at ht <;> cases ht
    rw [cmd_join] at path
    simp only [Fuel.bind] at path
    rename_i tail y n
    cases arm : cmd (machineFor al.ctx.p) (Internal.choose g y n) ρ' al.ctx.st fuel <;> rw [arm] at path
    · cases path
    obtain ⟨r,ex,post⟩ := eitherArm yes no al ⟨sy,ns⟩ ev ⟨ay,by'⟩ arm
    exact ⟨r,ex,rejoin ⟨sy,ns⟩ hu post path⟩

end SteleBridge.Elab
