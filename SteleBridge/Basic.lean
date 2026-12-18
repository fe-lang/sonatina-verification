import SteleBridge.Block
import SteleBridge.FieldOps

/-! # Local, storage and return statements -/

set_option autoImplicit false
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
  intro l e t align valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
  rcases word_ok read align valid sync (D := D) (fun _ => (Exit.result ty i).value) hc run with
    ⟨eq,rfl⟩ | ⟨Δ,j,b,a,d',ρ',x,ok,_,eq,rep,path⟩
  · refine ⟨_,.returnRevert ?_,.reverted⟩
    simp only [Stele.evalExprs?,eq,Stele.EvalResult.bind,bind]
  rcases ty with ⟨_|r⟩|outs|vs|r
  · cases ok
  · change (Internal.check r b >>= fun _ => pure (returnABI (some r) i a)) = Except.ok d' at ok
    cases ch : Internal.check r b <;> rw [ch] at ok <;> cases ok
    cases goodCheck ch
    simp only [returnABI,Builder.cmd_cut,Builder.cons_covar,Builder.prod_pair,
      Builder.prod_lit, Fuel.ret] at path
    cases path
    refine ⟨_,.return ?_,.returned align (Return.scalar rep)⟩
    simp only [Stele.evalExprs?,eq,Stele.EvalResult.bind,bind,pure]
  · cases ok
  · cases ok
  · change (Internal.check r b >>= fun _ => pure (Sonatina.Frontend.cut a
      (Sonatina.Frontend.covar i))) = Except.ok d' at ok
    cases ch : Internal.check r b <;> rw [ch] at ok <;> cases ok
    cases goodCheck ch
    rw [Builder.cmd_cut,Builder.cons_covar] at path
    cases path
    refine ⟨_,.return ?_,.returned align (Exists.intro x ⟨rfl,rep⟩)⟩
    simp only [Stele.evalExprs?,eq,Stele.EvalResult.bind,bind,pure]

theorem void_ok : Correct u (stmt u.slots (.return [])) (S u (.return [])) pre := by
  intro l e t align valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
  have ret : Stele.ExecStmt u.cfg (u.fr l) e (.return []) (.returned (u.fr l) e (some [])) :=
    .return (by rw [Stele.evalExprs?]; rfl)
  rcases ty with ⟨_|r⟩|outs|vs|r
  · cases hc
    simp only [returnABI,Builder.cmd_cut,Builder.cons_covar,Builder.prod_pair,
      Builder.prod_lit,Fuel.ret] at run
    cases run
    exact ⟨_,ret,.returned align Return.void⟩
  · cases hc
  · change Internal.resume outs i s = .ok d at hc
    unfold Internal.resume at hc
    cases pk : pack s outs <;> rw [pk] at hc <;> cases hc
    rw [Builder.cmd_cut,Builder.cons_covar] at run
    cases run
    exact ⟨_,ret,.returned align (And.intro rfl (pack_ok sync pk))⟩
  · cases hc
  · cases hc

theorem slot_ok (read : Reads u f ex pre) (n : String) :
    Correct u (setSlot u.slots n f) (S u (.assign .storage {base := n} ex)) pre := by
  intro l e t align valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
  rcases word_ok read align valid sync (D := D) (fun j b a => do
    let entry ← scalarSlot u.slots n
    Internal.check entry.ty b
    return putSlot (.inr (.inl .load)) (.inr (.inl .store)) entry.range
      (lit entry.slot) a (← k (Internal.shift j s))) hc run with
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
    rw [← goodCheck ch] at rep
    obtain ⟨_,asgn,alg⟩ := align.write atSlot empty rep
    have perm := align.permission
    cases tail : k (Internal.shift j s) <;> rw [tail] at ok <;> cases ok
    have lt := (u.cells atSlot).2.1
    rw [putStorage rep.1,Builder.prod_lit,wrap256_of_lt lt,wrap256_of_lt lt] at path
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

theorem local_frame (l : Data) (n : String) (x : Stele.Value) :
    Rest [n] l (l.insert n x) := by
  intro j h
  have ne : j ≠ n := by simpa using h
  simp [Data.get?,Data.insert,Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,Ne.symm ne]

set_option backward.match.sparseCases false in
theorem let_ok (read : Reads u f ex pre) (n : String) (a : Option RTy) (ty' : Option ABI.ABIType) (pub : secret n = false) :
    Correct u (setLocal n f a true) (S u (.letDecl n ty' ex)) pre := by
  intro l e t align valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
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
  intro l e t align valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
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

/-- Stele's gas observation can choose the exact word supplied by the
current host session. No other source variable is affected. -/
theorem gas_ok (n : String) (pub : secret n = false) :
    Correct u (stmt u.slots (.letGas n)) (S u (.letGas n)) pre := by
  intro l e t align _ Γ D s ρ sync names ty i ctrl k d fuel out hc run
  let op : L.Eff .one W := .inr (.inr (.extra .gas))
  change (do return Sonatina.Frontend.call op Sonatina.Frontend.unit (← k (pushVar ⟨n,.uint256⟩ s))) = Except.ok d at hc
  cases tail : k (pushVar ⟨n,.uint256⟩ s) <;> rw [tail] at hc <;> cases hc
  have gas : machineFor u.p (⟨op,Builder.prod (Sonatina.Frontend.unit (Γ := Γ)) ρ⟩,t)
      = .inr t.gas := by cases u.p <;> rfl
  rw [Builder.cmd_call] at run
  simp only [Fuel.request,gas,Fuel.resume] at run
  have lt : t.gas.1 < wordMod := Nat.mod_lt _ (by decide)
  let v : EVM.Word := ⟨⟨t.gas.1,lt⟩⟩
  have rep : Represents .uint256 t.gas.1 (.int (Int.ofNat v.toNat)) := ⟨lt,rfl⟩
  exact ⟨_,.letGas v,.normal (align.afterGas.insert rep n) (local_frame l n _)
    (sync.pushVar ⟨n,.uint256⟩ rep pub) (names.pushVar _) tail run⟩

end SteleBridge.Elab
