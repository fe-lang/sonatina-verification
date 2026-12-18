import SteleBridge.Basic
import SteleBridge.ElabExpr

/-! # Mapping writes and event effects

A static violation occurs only after the arguments of the operation have
succeeded. For a storage assignment this means the right-hand side followed
by all the keys, from the outermost mapping to the leaf.
-/

set_option autoImplicit false
namespace SteleBridge.Elab
open Sonatina Sequent Binding Prelude Frontend.Stele Frontend.Stele.Internal
open Builder (cmd prod)

variable {u : Site} {pre : Assume} {f : Eval} {v : Stele.Expr}

theorem emit_ok {args : List Stele.Expr} {ys : List Expr} (name : String)
    (es : List.Forall₂ (fun x y => Reads u (expr u.slots y false) x pre) args ys) :
    Correct u (emitBlock u.slots ys) (S u (.emit name args)) pre := by
  induction es with
  | nil =>
    intro l e t align _ Γ D s ρ sync names ty i ctrl k d fuel out hc run
    change emitArgs u.slots [] s k = .ok d at hc
    rw [emitArgs] at hc
    cases tail : k s <;> rw [tail] at hc <;> cases hc
    rw [Builder.cmd_perform, Builder.prod_unit] at run
    have perm := align.permission
    cases mode : u.p <;> rw [mode] at perm
    · have stop : out = .inl (violation u.p) := by
        revert out
        rw [mode]
        intro out h; exact (Option.some.inj h).symm
      rw [stop]
      exact ⟨_,.emitStatic (vals := []) (by rw [Stele.evalExprs?]; rfl) perm.symm,.forbidden mode⟩
    · refine ⟨_,.emit (vals := []) perm.symm (by rw [Stele.evalExprs?]; rfl),
        .normal align (fun _ _ => rfl) sync names tail ?_⟩
      revert out
      rw [mode]
      intro _ h; exact h
  | cons read _ ih =>
    intro l e t align valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
    change emitArgs u.slots (_ :: _) s k = .ok d at hc
    rw [emitArgs] at hc
    rcases read align valid s ρ sync _ _ _ _ hc run with
      ⟨rev,rfl⟩ | ⟨Δ,j,_,_,ρ',X,ht,sel,eq,_,path⟩
    · change Stele.evalExpr? u.cfg (u.fr l) e _ = .revert at rev
      exact ⟨_,.emitArgsRevert (by rw [Stele.evalExprs?,rev]; rfl),.reverted⟩
    change Stele.evalExpr? u.cfg (u.fr l) e _ = .ok X at eq
    obtain ⟨r,ex,post⟩ := ih align valid (sync.shift j sel) (names.shift j) ty i ctrl k ht path
    cases ex with
    | emit perm ok =>
      rename_i vals
      refine ⟨_,.emit (vals := X :: vals) perm ?_,post⟩
      simp only [Stele.evalExprs?,eq,ok,Stele.EvalResult.bind,bind,pure]
    | emitStatic ok perm =>
      rename_i vals
      refine ⟨_,.emitStatic (vals := X :: vals) ?_ perm,post⟩
      simp only [Stele.evalExprs?,eq,ok,Stele.EvalResult.bind,bind,pure]
    | emitArgsRevert rev =>
      refine ⟨_,.emitArgsRevert ?_,post⟩
      simp only [Stele.evalExprs?,eq,rev,Stele.EvalResult.bind,bind,pure]

theorem map_ok {xs : List Stele.StorageRefStep} {ys : Keys} (name : String)
    (read : Reads u f v pre) (keys : Ingest.keysIn u.b xs = .ok ys)
    (checked : Admission.checkedKeysIn u.b ys = true) :
    Correct u (setMap u.slots name ys f) (S u (.assign .storage ⟨name,xs⟩ v)) pre := by
  rw [shapeKeys keys]
  intro l e t align valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
  rcases word_ok read align valid sync (D := D) (fun j b a => do
    let entry ← mappingSlot u.slots name
    Internal.check entry.ty b
    resolve u.slots ys entry.keys (Internal.shift j s) (lit entry.slot) fun m p => do
      return putSlot (.inr (.inl .load)) (.inr (.inl .store)) entry.range
        p (Sonatina.Frontend.rename m a) (← k (Internal.shift (j.comp m) s))) hc run with
    ⟨eq,rfl⟩ | ⟨Δ,j,b,a,d',ρ',x,ok,sel,eq,rep,path⟩
  · exact ⟨_,.assignExprRevert eq,.reverted⟩
  cases sl : mappingSlot u.slots name <;> rw [sl] at ok
  · cases ok
  rename_i entry
  dsimp only [Except.bind, bind] at ok
  cases ch : Internal.check entry.ty b <;> rw [ch] at ok
  · cases ok
  rw [← goodCheck ch] at rep
  dsimp only [Except.bind] at ok
  have result := resolve_ok (keySim align.ctx ys checked) _
    (Sync.cursor (sync.shift j sel) name entry) ok path
  dsimp only at result
  rcases result with
    ⟨rev,rfl⟩ | ⟨ks,Θ,m,ρ'',p,_,len,steps,back,pos,kb,done⟩
  · exact ⟨_,.assignStoreRevert eq (align.writeRevert rev _),.reverted⟩
  obtain ⟨_,asgn,alg⟩ := align.writeMap (mappingSlot_ok sl) len steps rep
  have perm := align.permission
  cases tail : k (Internal.shift (j.comp m) s) <;> rw [tail] at kb <;> cases kb
  have small : (show Nat from prod (Sonatina.Frontend.rename m a) ρ'') < wordMod := by
    rw [Builder.prod_rename,back]; exact rep.1
  rw [putStorage small,Builder.prod_rename,back,pos,
    wrap256_of_lt (show (ks.foldl Cells.dig (.ofNat entry.slot)).toNat < wordMod from Fin.isLt _)] at done
  have sel' : (j.comp m).select ρ'' = ρ := by rw [Thin.selectComp,back,sel]
  dsimp only [Aligned.ctx] at done
  clear run path
  cases mode : u.p <;> rw [mode] at perm
  · have stop : out = .inl (violation u.p) := by
      revert out
      rw [mode]
      intro out h; exact (Option.some.inj h).symm
    rw [stop]
    exact ⟨_,.assignStatic eq asgn perm.symm,.forbidden mode⟩
  · refine ⟨_,.assign (.inr perm.symm) eq asgn,.normal alg (fun _ _ => rfl)
      (sync.shift (j.comp m) sel') (names.shift (j.comp m)) tail ?_⟩
    revert out
    rw [mode]
    intro _ h; exact h

/- Transient assignments evaluate the RHS before the mapping keys. -/
private theorem update {entry : Frontend.Stele.StorageDecl} {ys : Keys}
    {l e t} (align : Aligned u l e t) (mem : entry ∈ u.b.transient)
    {ks : List Stele.KeyValue} (keys : ks.length = entry.keys.length ∧
      Stele.evalStorageRefSteps u.cfg (u.fr l) e entry.name [] (sourceKeys ys) =
      .ok (ks.map Stele.EvaledStorageRefStep.mindex)) {n x} (rep : Represents entry.ty n x) :
    ∃ e', Stele.assignStorageRef? u.cfg (u.fr l) e .transient ⟨entry.name,sourceKeys ys⟩ x =
      .ok (u.fr l,e') ∧
      let j := (ks.foldl Cells.dig (.ofNat entry.slot)).toNat
      Aligned u l e' (t.putTransient j (Packed.merge entry.range (wrap256 (t.aux.transient j)) n)) := by
  obtain ⟨len,steps⟩ := keys
  obtain ⟨layout,cfg,shape⟩ := u.temporary entry mem
  obtain ⟨ref,atKey⟩ := shape ks len
  let a := ks.foldl Cells.dig (.ofNat entry.slot)
  let val := Packed.merge entry.range (wrap256 (t.aux.transient a.toNat)) n
  refine ⟨Stele.EVM.transientStore e e.executionEnv.codeOwner a (Ethereum.UInt256.ofNat val),?_,?_⟩
  · have put := Packed.writeTransient e a entry rep.2 rep.1
    have temp := align.ctx.extra.2.2.1 a
    dsimp only [Aligned.ctx] at temp
    rw [temp] at put
    have write := Stele.solidityTransientStorageBackend_write_elem layout _ (scalarName entry.ty)
      _ _ _ _ atKey put
    simp only [Stele.assignStorageRef?,Stele.resolveTransientStorageRef?,Stele.evalTransientStorageRef,
      keySteps,steps,ref,cfg,Site.fr,Stele.EvalResult.ofOption,Stele.EvalResult.bind,bind,pure,
      write]
    rfl
  · refine ⟨align.clean,?_,align.fields,align.hash,?_,align.immutable,align.readImm,?_⟩
    · unfold Stele.EVM.transientStore
      cases e.lookupAccount e.executionEnv.codeOwner <;> exact align.env
    · rw [Site.memory, ← align.env]
      exact Cells.writeTransient_exact e a val align.exact
    · unfold Stele.EVM.transientStore
      cases e.lookupAccount e.executionEnv.codeOwner <;> exact align.input

theorem temp_ok {xs : List Stele.StorageRefStep} {ys : Keys}
    {entry : Frontend.Stele.StorageDecl} (mem : entry ∈ u.b.transient)
    (read : Reads u f v pre) (keys : Ingest.keysIn u.b xs = .ok ys)
    (checked : Admission.checkedKeysIn u.b ys = true) :
    Correct u (setTransient u.slots entry ys f) (S u (.assign .transient ⟨entry.name,xs⟩ v)) pre := by
  rw [shapeKeys keys]
  intro l e t align valid Γ D s ρ sync names ty i ctrl k d fuel out hc run
  rcases word_ok read align valid sync (D := D) (fun j b a => do
    Internal.check entry.ty b
    resolve u.slots ys entry.keys (Internal.shift j s) (lit entry.slot) fun m p => do
      return putSlot (.inr (.inr (.extra .tload))) (.inr (.inr (.extra .tstore))) entry.range
        p (Sonatina.Frontend.rename m a) (← k (Internal.shift (j.comp m) s))) hc run with
    ⟨eq,rfl⟩ | ⟨Δ,j,b,a,d',ρ',x,ok,sel,eq,rep,path⟩
  · exact ⟨_,.assignExprRevert eq,.reverted⟩
  dsimp only [Except.bind,bind] at ok
  cases ch : Internal.check entry.ty b <;> rw [ch] at ok
  · cases ok
  rw [← goodCheck ch] at rep
  have result := resolve_ok (keySim align.ctx ys checked) _
    (Sync.cursor (sync.shift j sel) entry.name entry) ok path
  dsimp only at result
  rcases result with
    ⟨rev,rfl⟩ | ⟨ks,Θ,m,ρ'',p,_,len,steps,back,pos,kb,done⟩
  · refine ⟨_,.assignStoreRevert eq ?_,.reverted⟩
    dsimp only [Aligned.ctx] at rev
    simp only [Stele.assignStorageRef?,Stele.resolveTransientStorageRef?,Stele.evalTransientStorageRef,
      keySteps,rev,Stele.EvalResult.bind,bind]
  obtain ⟨_,asgn,alg⟩ := update align mem ⟨len,steps⟩ rep
  have perm := align.permission
  cases tail : k (Internal.shift (j.comp m) s) <;> rw [tail] at kb <;> cases kb
  have small : (show Nat from prod (Sonatina.Frontend.rename m a) ρ'') < wordMod := by
    rw [Builder.prod_rename,back]; exact rep.1
  rw [putTransient small,Builder.prod_rename,back,pos,
    wrap256_of_lt (show (ks.foldl Cells.dig (.ofNat entry.slot)).toNat < wordMod from Fin.isLt _)] at done
  have sel' : (j.comp m).select ρ'' = ρ := by rw [Thin.selectComp,back,sel]
  dsimp only [Aligned.ctx] at done
  clear run path
  cases mode : u.p <;> rw [mode] at perm
  · have stop : out = .inl (violation u.p) := by
      revert out
      rw [mode]
      intro out h; exact (Option.some.inj h).symm
    rw [stop]
    exact ⟨_,.assignTransientStatic eq asgn perm.symm,.forbidden mode⟩
  · refine ⟨_,.assign (.inr perm.symm) eq asgn,.normal alg (fun _ _ => rfl)
      (sync.shift (j.comp m) sel') (names.shift (j.comp m)) tail ?_⟩
    revert out
    rw [mode]
    intro _ h; exact h

end SteleBridge.Elab
