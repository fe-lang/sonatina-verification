import SteleBridge.ElabABI
import SteleBridge.Basic
import SteleBridge.Encode

/-!
# Connecting whole-word storage and successful blocks to ABI observations
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Elab
open EvmBridge Sonatina Sonatina.Sequent Frontend.Stele Frontend.Stele.Internal
open SonatinaExamples.Stele (encodePair)
open Builder (cmd)

variable {layout : Layout} {c : Stele.ContractDecl} {src : ContractDecl}

private theorem localType_ok {t} (ing : Ingest.localType t = .ok .uint256) :
    t = .elem (.int Reuse.uint256Int) := by
  cases t <;> try contradiction
  rename_i e
  have ok := Ingest.abi_ok (x := .elem e) ing
  exact congrArg Stele.StorageType.elem (ABI.ABIType.elem.inj ok)

private theorem leaf_ok (loc : Stele.StorageLoc)
    (off : loc.offset.val = 0) (len : loc.size.val = 32) (bits : loc.bitOffset = none)
    (ing : Ingest.scalar loc.type = .ok .uint256) : loc = Cells.loc loc.slot := by
  obtain ⟨k,o,z,_,b,ty⟩ := loc
  have t : ty = .int Reuse.uint256Int :=
    ABI.ABIType.elem.inj (Ingest.abi_ok (x := .elem ty) ing)
  have e1 : o = ⟨0,by decide⟩ := Fin.ext off
  have e2 : z = ⟨32,by decide⟩ := Fin.ext len
  change b = none at bits
  subst o z b ty
  rfl

private theorem storage_ok {sl : Stele.StorageLayout} {d : Stele.StorageDecl} {v}
    (ok : Ingest.storage sl d = .ok v) (isWord : v.ty = .uint256) :
    d.name = v.name ∧ d.ty = .elem (.int Reuse.uint256Int) ∧
    ∃ key : Ethereum.UInt256, v.slot = key.toNat ∧
      sl ⟨v.name,[]⟩ = some (.leaf (Cells.loc key)) := by
  unfold Ingest.storage at ok
  cases ty : Ingest.localType d.ty <;> rw [ty] at ok <;> try contradiction
  rename_i t
  cases loc : sl ⟨d.name,[]⟩ <;> rw [loc] at ok <;> try contradiction
  rename_i l
  cases l <;> try contradiction
  rename_i leaf
  by_cases h : (leaf.offset.val == 0 && leaf.size.val == 32 && leaf.bitOffset.isNone) = true
  · cases sc : Ingest.scalar leaf.type <;>
      simp only [bind,Except.bind,h,↓reduceIte,pure,Except.pure,sc] at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
    change t = .uint256 at isWord
    subst_vars
    refine ⟨rfl,localType_ok ty,leaf.slot,rfl,?_⟩
    exact loc.trans (congrArg (some ∘ Stele.StorageAddr.leaf)
      (leaf_ok _ h.1.1 h.1.2 h.2 sc))
  · simp only [bind,Except.bind,h] at ok
    contradiction

private theorem lookup_ok {sl : Stele.StorageLayout} {ds : List Stele.StorageDecl}
    {slots : Slots} (compiled : ds.mapM (Ingest.storage sl) = .ok slots)
    (words : ∀ v ∈ slots, v.ty = .uint256) {name v} (h : slot slots name = .ok v) :
    ds ≠ [] ∧ v.ty = .uint256 ∧
    Stele.storageTypeAt? ds ⟨name,[]⟩ = some (.elem (.int Reuse.uint256Int)) ∧
    ∃ key : Ethereum.UInt256, v.slot = key.toNat ∧ sl ⟨name,[]⟩ = some (.leaf (Cells.loc key)) := by
  induction ds generalizing slots with
  | nil =>
    change Except.ok (ε := String) [] = _ at compiled
    cases compiled; cases h
  | cons a ds ih =>
    rw [List.mapM_cons] at compiled
    obtain ⟨b,bok,rest⟩ := Ingest.bind_ok compiled
    obtain ⟨bs,tail,last⟩ := Ingest.bind_ok rest
    change Except.ok (ε := String) (b::bs) = _ at last
    cases last
    have bw := words b (List.mem_cons_self ..)
    obtain ⟨hn,ht,k,off,key⟩ := storage_ok bok bw
    rw [slot,List.find?_cons] at h
    rw [Stele.storageTypeAt?, List.find?_cons]
    cases eq : b.name == name <;> simp only [hn,eq] at h ⊢
    · exact ⟨by simp,(ih tail (fun v hv => words _ (List.mem_cons_of_mem b hv)) h).2⟩
    · cases h
      obtain rfl := eq_of_beq eq
      refine ⟨by simp,bw,?_,k,off,key⟩
      exact congrArg some ht

private theorem words_ok (h : admit src = .ok ()) :
    ∀ v ∈ src.storage, v.ty = .uint256 := by
  unfold admit at h
  by_cases ok : src.storage.all (fun s => decide (s.ty = Frontend.Stele.Ty.uint256)) = true
  · simpa [List.all_eq_true] using ok
  · rw [if_neg ok] at h
    contradiction

private theorem matched {u : Site} {fr : Stele.Frame} {e : EVM.State} {s : State}
    {values conv} {result : Nat × Nat}
    (h : Stele.steleExec u.layout.cfg u.c ∅ u.x.σ u.x.σ₀ u.x.gas u.x.A u.x.I
      (.returned fr e values) conv)
    (mem : u.memory s.store e.accountMap)
    (eq : Stele.returnDataEquiv ⟨(encodePair result).toArray⟩ values conv) :
    Match u.x u.layout u.c u.p (.inr (.inl result, s)) := by
  cases mode : u.p with
  | false =>
    have ne : u.c.storage ≠ [] := by
      intro bad
      have m := u.mode
      simp [bad,mode] at m
    exact ⟨fr,e,values,conv,h,by simpa [Site.memory,ne] using mem,eq⟩
  | true =>
    refine ⟨fr,e,values,conv,h,?_,eq⟩
    rw [Site.memory] at mem
    split <;> rename_i cond <;> simpa only [cond,↓reduceIte] using mem

private theorem done_eq {Γ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ}
    {p k d ty} {σ : State} {out : Result p}
    (el : done (.envelope ty .here) s = .ok (d : C [Pair] Γ))
    (run : cmd (machineFor p) d ρ σ k = some out) :
    ty = none ∧ out = .inr (.inl ((0 : Nat),(0 : Nat)),σ) := by
  cases ty with
  | some => cases el
  | none =>
    cases el
    rw [Exit.send, Builder.cmd_cut, Builder.cons_covar, Builder.prod_pair] at run
    exact ⟨rfl, (Option.some.inj run).symm⟩

private theorem finish {u : Site} {t : Stele.TransitionDecl} {locals writes ty k r out}
    (dispatch : Stele.selectorDispatchMsg u.c u.x.I.calldata = some t)
    (decoded : u.layout.cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
      (Stele.transitionSignature t).paramTypes u.x.I.calldata = some locals)
    (types : Ingest.resultType Ingest.abi t.returnType = .ok ty)
    (exec : Seq u t.body (u.fr locals) u.x.state r)
    (post : Post (D := [Pair]) u locals writes ty .here
      (done (.envelope ty .here)) k r out) :
    Match u.x u.layout u.c u.p out := by
  have call : ∀ {r}, Stele.ExecFuncBody u.layout.cfg (u.fr locals) u.x.state t.body r →
      Stele.steleExec u.layout.cfg u.c ∅ u.x.σ u.x.σ₀ u.x.gas u.x.A u.x.I r (.abi t.returnType) :=
    fun h => .intro dispatch rfl decoded rfl h
  cases post with
  | normal align _ _ _ el run =>
    obtain ⟨rfl,rfl⟩ := done_eq el run
    exact matched (call (.execBlockOK exec)) align.store (fallthroughABI types)
  | returned align rep =>
    cases rep with
    | void => exact matched (call (.execBlockRet exec)) align.store (emptyABI types)
    | scalar v => exact matched (call (.execBlockRet exec)) align.store (returnedABI types v)
  | reverted =>
    cases u.p <;> exact ⟨_,_,call (.execBlockRevert exec),.guard⟩
  | forbidden hp =>
    rw [hp]
    exact ⟨_,call (.execBlockStatic exec)⟩

/-- A correct block on its validated Solidity layout supplies the complete
transition obligation, including the void fallthrough and both stop kinds. -/
theorem applyBody (ing : Ingest.contract c layout.storage layout.selectors = .ok src)
    (adm : admit src = .ok ()) {t : Stele.TransitionDecl} {ft : TransitionDecl}
    (i : Ingest.transition t ft.selector = .ok ft)
    (correct : ∀ u : Site, u.layout = layout → u.c = c → u.slots = src.storage →
      Correct u (Internal.stmts u.slots ft.body) (Seq u t.body)) :
    BodySound layout c src t ft := by
  intro x p st args mode store hit dec Γ s ρ sync names clean d el k out run
  obtain ⟨_,_,_,slots,_⟩ := Ingest.contract_ok ing
  let u : Site := ⟨layout,c,src.storage,x,p,mode,fun h => lookup_ok slots (words_ok adm) h⟩
  have env : Aligned u args x.state (initial x st (!c.storage.isEmpty) (!c.storage.isEmpty)) := by
    refine ⟨clean,rfl,rfl,?_⟩
    rw [Site.memory]
    split
    · rfl
    · rename_i h
      exact store (fun eq => h (List.isEmpty_iff.mpr eq))
  obtain ⟨r,exec,post⟩ := correct u rfl rfl rfl env sync names ft.returnType .here
    (done (.envelope ft.returnType .here)) el run
  exact finish (u := u) hit dec (Ingest.transition_ok i).2.2.2.1 exec post

end SteleBridge.Elab
