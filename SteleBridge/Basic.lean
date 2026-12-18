import SteleBridge.Block

/-! # Local, storage and return statements -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (cmd prod)

variable {u : Site} {pre : Assume} {D Γ : Internal.Ctx} {f : Eval} {ex : Stele.Expr} {l : Data}
  {e : EVM.State} {t : State} {s : Locals Γ} {ρ : Env V Γ}
  {d : C D Γ} {fuel : Nat} {out : Obs u D}

abbrev WordCont (Γ D : Internal.Ctx) :=
  ∀ {Δ : Internal.Ctx}, Thin Γ Δ → RTy → P Δ → Checked (C D Δ)

theorem word_ok (read : Reads u f ex pre) (align : Aligned u l e t) (valid : pre l e)
    (sync : Sync s ρ l) (k : WordCont Γ D)
    (h : f s (fun i v => asWord v fun j => k (i.comp j)) = .ok d)
    (run : cmd (machineFor u.p) d ρ t fuel = some out) :
    (Stele.evalExpr? u.cfg (u.fr l) e ex = .revert ∧ out = .inl (revert u.p)) ∨
    ∃ (Δ : Internal.Ctx) (i : Thin Γ Δ) (ty : RTy) (a : P Δ) (d' : C D Δ) (ρ' : Env V Δ) (x : Stele.Value), k i ty a = .ok d' ∧
      i.select ρ' = ρ ∧ Stele.evalExpr? u.cfg (u.fr l) e ex = .ok x ∧
      Represents ty (prod a ρ') x ∧ cmd (machineFor u.p) d' ρ' t fuel = some out := by
  rcases read align valid s ρ sync (fun i v => asWord v fun j => k (i.comp j)) d fuel out h run with
    stop | ⟨Δ,i,v,d',ρ',x,hv,sel,hx,rep,path⟩
  · exact .inl stop
  obtain ⟨_,j,ty,a,_,ρ'',ok,eq,r,tr⟩ := asWord_ok (w := align.ctx)
    (k := fun j => k (i.comp j)) rep hv path
  exact .inr ⟨_, i.comp j,ty,a,_,ρ'',x,ok,by rw [Thin.selectComp,eq,sel],hx,r,tr⟩

theorem goodCheck {a b} (h : Internal.check a b = .ok ()) : a = b := by
  unfold Internal.check at h; split at h <;> first | assumption | contradiction

theorem returning_ok (read : Reads u f ex pre) : Correct u (returning f) (S u (.return [ex])) pre := by
  intro l e t align valid Γ D s ρ sync names ty i k d fuel out hc run
  have first : ∃ k : WordCont Γ D, (f s (fun j v => asWord v fun n => k (j.comp n)) = .ok d) ∧
      (∀ {Δ} (j : Thin Γ Δ) (b : RTy) (a : P Δ) d', k j b a = .ok d' → ty = some b ∧ d' = (Exit.envelope ty i).send a) := by
    cases ty with
    | none => exact ⟨fun _ _ _ => .error .invalidReturn,hc,by intros; contradiction⟩
    | some y =>
      refine ⟨fun _ b a => do Internal.check y b; return (Exit.envelope (some y) i).send a,hc,?_⟩
      intro Δ j b a t ok
      dsimp only at ok
      cases ch : Internal.check y b <;> rw [ch] at ok <;> cases ok
      exact ⟨congrArg some (goodCheck ch),rfl⟩
  obtain ⟨fn,fc,okfn⟩ := first
  rcases word_ok read align valid sync fn fc run with
    ⟨eq,rfl⟩ | ⟨Δ,j,b,a,d',ρ',x,ok,_,eq,rep,path⟩
  · refine ⟨_,.returnRevert ?_,.reverted⟩
    simp only [Stele.evalExprs?,eq,Stele.EvalResult.bind,bind]
  obtain ⟨rfl,rfl⟩ := okfn j b a d' ok
  simp only [Exit.send,Builder.cmd_cut,Builder.cons_covar,Builder.prod_pair,
    Builder.prod_lit, Fuel.ret] at path
  cases path
  refine ⟨_,.return ?_,.returned align (.scalar rep)⟩
  simp only [Stele.evalExprs?,eq,Stele.EvalResult.bind,bind,pure]

theorem void_ok : Correct u (stmt u.slots (.return [])) (S u (.return [])) pre := by
  intro l e t align valid Γ D s ρ sync names ty i k d fuel out hc run
  cases ty with
  | some _ => cases hc
  | none =>
    cases hc
    simp only [Exit.send,Builder.cmd_cut,Builder.cons_covar,Builder.prod_pair,
      Builder.prod_lit,Fuel.ret] at run
    cases run
    exact ⟨_,.return (by rw [Stele.evalExprs?]; rfl),.returned align .void⟩

theorem slot_ok (read : Reads u f ex pre) (n : String) :
    Correct u (setSlot u.slots n f) (S u (.assign .storage {base := n} ex)) pre := by
  intro l e t align valid Γ D s ρ sync names ty i k d fuel out hc run
  rcases word_ok read align valid sync (D := D) (fun j b a => do
    let entry ← scalarSlot u.slots n
    Internal.check entry.ty b
    return Sonatina.Frontend.perform (.inr (.inl .store)) (Sonatina.Frontend.pair (lit entry.slot) a)
      (Sonatina.Frontend.drop (← k (Internal.shift j s)))) hc run with
    ⟨eq,rfl⟩ | ⟨Δ,j,b,a,d',ρ',x,ok,sel,eq,rep,path⟩
  · exact ⟨_,.assignExprRevert eq,.reverted⟩
  cases sl : scalarSlot u.slots n with
  | error => rw [sl] at ok; cases ok
  | ok v =>
    rw [sl] at ok
    simp only [Except.bind, bind, pure] at ok
    cases ch : Internal.check v.ty b <;> rw [ch] at ok
    · cases ok
    obtain ⟨atSlot,empty⟩ := scalarSlot_ok sl
    obtain ⟨perm,bty,_,asgn,alg⟩ := align.write atSlot empty (prod a ρ')
    rw [← goodCheck ch,bty] at rep
    obtain ⟨_,hx⟩ := rep
    rw [Decode.unpack] at hx
    cases hx
    cases tail : k (Internal.shift j s) <;> rw [tail] at ok <;> cases ok
    rw [Builder.cmd_perform,Builder.prod_pair,Builder.prod_lit] at path
    rw [wrap256_of_lt (u.cells atSlot).2.2.1] at path
    clear run
    cases mode : u.p <;> rw [mode] at perm
    · have stop : out = .inl (violation u.p) := by
        revert out
        unfold Obs; rw [mode]
        intro out h; exact (Option.some.inj h).symm
      rw [stop]
      exact ⟨_,.assignStatic eq asgn perm.symm,.forbidden mode⟩
    · refine ⟨_,.assign (.inr perm.symm) eq asgn,.normal alg (fun _ _ => rfl)
        (sync.shift j sel) (names.shift j) tail ?_⟩
      revert out
      unfold Obs; rw [mode]
      intro _ h; exact h

private theorem local_frame (l : Data) (n : String) (x : Stele.Value) :
    Rest [n] l (l.insert n x) := by
  intro j h
  have ne : j ≠ n := by simpa using h
  simp [Data.get?,Data.insert,Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,Ne.symm ne]

set_option backward.match.sparseCases false in
theorem let_ok (read : Reads u f ex pre) (n : String) (a : Option RTy) (ty' : Option ABI.ABIType) (pub : secret n = false) :
    Correct u (setLocal n f a true) (S u (.letDecl n ty' ex)) pre := by
  intro l e t align valid Γ D s ρ sync names ty i k d fuel out hc run
  let cont : WordCont Γ D := fun j b p => do
    if let some r := a then Internal.check r b
    return Sonatina.Frontend.letBind p (← k (pushVar ⟨n,b⟩ (Internal.shift j s)))
  have hc' : f s (fun i v => asWord v fun j => cont (i.comp j)) = .ok d := by
    cases a <;> exact hc
  rcases word_ok read align valid sync cont hc' run with
    ⟨eq,rfl⟩ | ⟨Δ,j,b,p,d',ρ',x,ok,sel,eq,rep,path⟩
  · exact ⟨_,.letDeclRevert eq,.reverted⟩
  have tail : ∃ z, k (pushVar ⟨n,b⟩ (Internal.shift j s)) = .ok z ∧
      d' = Sonatina.Frontend.letBind p z := by
    dsimp only [cont] at ok
    cases a with
    | none =>
      cases c : k (pushVar ⟨n,b⟩ (Internal.shift j s)) <;> rw [c] at ok <;> cases ok
      exact ⟨_,rfl,rfl⟩
    | some a =>
      dsimp only at ok
      cases v : Internal.check a b <;> rw [v] at ok
      · cases ok
      cases c : k (pushVar ⟨n,b⟩ (Internal.shift j s)) <;> rw [c] at ok <;> cases ok
      exact ⟨_,rfl,rfl⟩
  obtain ⟨_,tail,rfl⟩ := tail
  rw [Builder.cmd_letBind] at path
  exact ⟨_,.letDecl eq,.normal (align.insert rep n) (local_frame l n x)
    ((sync.shift j sel).pushVar ⟨n,b⟩ rep pub) ((names.shift j).pushVar _) tail path⟩

theorem assign_ok (read : Reads u f ex pre) (n : String) (pub : secret n = false) :
    Correct u (setLocal n f none false) (S u (.assign .localVar {base := n} ex)) pre := by
  intro l e t align valid Γ D s ρ sync names ty i k d fuel out hc run
  rcases word_ok read align valid sync (D := D) (fun j b p => do
    Internal.check (← findVar s n).1.ty b
    return Sonatina.Frontend.letBind p (← k (pushVar ⟨n,b⟩ (Internal.shift j s)))) hc run with
    ⟨eq,rfl⟩ | ⟨Δ,j,b,p,d',ρ',x,ok,sel,eq,rep,path⟩
  · exact ⟨_,.assignExprRevert eq,.reverted⟩
  cases c : findVar s n <;> rw [c] at ok
  · cases ok
  rename_i v
  obtain ⟨_,get,_⟩ := sync.find c
  simp only [Data.get?,pub,Bool.false_eq_true,↓reduceIte] at get
  simp only [Except.bind,bind,pure] at ok
  cases ch : Internal.check v.1.ty b <;> rw [ch] at ok
  · cases ok
  cases tail : k (pushVar ⟨n,b⟩ (Internal.shift j s)) <;> rw [tail] at ok <;> cases ok
  rw [Builder.cmd_letBind] at path
  refine ⟨_,.assign (.inl rfl) eq ?_,.normal (align.insert rep n) (local_frame l n x)
    ((sync.shift j sel).pushVar ⟨n,b⟩ rep pub) ((names.shift j).pushVar _) tail path⟩
  simp only [Stele.assignStorageRef?,Site.fr,Data.insert,get,Stele.updateLocalPath?,Stele.EvalResult.bind,bind,pure]

end SteleBridge.Elab
