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

variable {cfg : Stele.Config} {layout : Layout} {c : Stele.ContractDecl} {src : ContractDecl}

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

/- All mapping indices select the declared type's next dimension. Keys
are already evaluated, so the storage type query cannot affect control. -/
set_option backward.match.sparseCases false in
private theorem types {t keys}
    (ing : Ingest.storageType t = .ok (keys,.uint256)) :
    Cells.depth t = keys.length ∧ ∀ ks : List Stele.KeyValue,
      ks.length = keys.length →
      (ks.map Stele.EvaledStorageRefStep.mindex).foldlM Stele.storageTypeStep? t =
        some (.elem (.int Reuse.uint256Int)) := by
  cases t <;> try contradiction
  case elem e =>
    change (do return ([], ← Ingest.scalar e)) =
      (Except.ok (keys,Frontend.Stele.Ty.uint256) : Except String (List Frontend.Stele.Ty × Frontend.Stele.Ty)) at ing
    obtain ⟨_,ty,ok⟩ := Ingest.bind_ok ing
    cases ok
    have eq := Ingest.abi_ok (x := .elem e) ty
    obtain rfl := ABI.ABIType.elem.inj eq
    exact ⟨rfl,by intro ks h; cases ks <;> first | rfl | contradiction⟩
  case mapping k v =>
    change (do
      let key ← Ingest.scalar k
      let rest ← Ingest.storageType v
      return (key :: rest.1,rest.2)) = Except.ok (keys,Frontend.Stele.Ty.uint256) at ing
    obtain ⟨_,_,rest⟩ := Ingest.bind_ok ing
    obtain ⟨⟨_,_⟩,ty,ok⟩ := Ingest.bind_ok rest
    cases ok
    obtain ⟨depth,shape⟩ := types ty
    refine ⟨congrArg Nat.succ depth,?_⟩
    rintro (_|⟨key,ks⟩) len
    · contradiction
    exact shape ks (Nat.succ.inj len)

set_option backward.match.sparseCases false in
private theorem storage_ok {layout : Layout} {c : Stele.ContractDecl}
    (maps : Cells.Covers layout.storage c.storage) {d} (m : d ∈ c.storage.zipIdx) {v}
    (ok : Ingest.storage layout.storage d = .ok v) (isWord : v.ty = .uint256) :
    d.1.name = v.name ∧ v.slot < wordMod ∧ ∀ ks : List Stele.KeyValue,
      ks.length = v.keys.length →
      (ks.map Stele.EvaledStorageRefStep.mindex).foldlM Stele.storageTypeStep? d.1.ty =
        some (.elem (.int Reuse.uint256Int)) ∧
      layout.storage ⟨v.name,ks.map Stele.EvaledStorageRefStep.mindex⟩ =
        some (.leaf (Cells.loc (ks.foldl Cells.dig (.ofNat v.slot)))) := by
  delta Ingest.storage at ok
  obtain ⟨⟨keys,ty⟩,ing,ok⟩ := Ingest.bind_ok ok
  cases keys with
  | nil =>
    dsimp only [List.isEmpty] at ok
    rw [if_pos rfl] at ok
    cases loc : layout.storage ⟨d.1.name,[]⟩ <;> rw [loc] at ok <;> try contradiction
    rename_i l
    cases l <;> try contradiction
    rename_i leaf
    by_cases h : (leaf.offset.val == 0 && leaf.size.val == 32 && leaf.bitOffset.isNone) = true
    · cases sc : Ingest.scalar leaf.type <;>
        simp only [bind,Except.bind,h,↓reduceIte,pure,Except.pure,sc] at ok <;> try contradiction
      rename_i actual
      by_cases eq : actual = ty
      · rw [if_pos eq] at ok
        cases ok
        simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at h
        change ty = .uint256 at isWord
        subst_vars
        refine ⟨rfl,leaf.slot.val.isLt,?_⟩
        intro ks len
        refine ⟨(types ing).2 ks len,?_⟩
        cases ks <;> try contradiction
        have recover : Ethereum.UInt256.ofNat leaf.slot.toNat = leaf.slot :=
          congrArg Ethereum.UInt256.mk (Fin.ext (wrap256_of_lt leaf.slot.val.isLt))
        rw [List.foldl_nil,recover]
        exact loc.trans (congrArg (some ∘ Stele.StorageAddr.leaf)
          (leaf_ok _ h.1.1 h.1.2 h.2 sc))
      rw [if_neg eq] at ok
      contradiction
    · simp only [bind,Except.bind,h] at ok
      contradiction
  | cons k keys =>
    dsimp only [List.isEmpty] at ok
    rw [if_neg (by decide)] at ok
    by_cases t : ty = .uint256
    case neg => rw [if_neg t] at ok; contradiction
    rw [if_pos t] at ok
    subst ty
    by_cases bound : d.2 < Nat.pow 2 256
    case neg => rw [if_neg bound] at ok; contradiction
    rw [if_pos bound] at ok
    cases ok
    obtain ⟨depth,shape⟩ := types ing
    refine ⟨rfl,bound,?_⟩
    intro ks len
    exact ⟨shape ks len,maps d m ks (by rintro rfl; contradiction) (len.trans depth.symm)⟩

private theorem lookup_ok {layout : Layout} {c : Stele.ContractDecl} {ds : List Stele.StorageDecl}
    (maps : Cells.Covers layout.storage c.storage) {n : Nat}
    (subset : ∀ d ∈ ds.zipIdx n, d ∈ c.storage.zipIdx)
    {slots : Slots} (compiled : (ds.zipIdx n).mapM (Ingest.storage layout.storage) = .ok slots)
    (words : ∀ v ∈ slots, v.ty = .uint256) {name v} (h : slot slots name = .ok v) :
    ds ≠ [] ∧ v.ty = .uint256 ∧ v.slot < wordMod ∧
    ∀ ks : List Stele.KeyValue, ks.length = v.keys.length →
      let ref := Stele.EvaledStorageRef.mk name (ks.map Stele.EvaledStorageRefStep.mindex)
      Stele.storageTypeAt? ds ref = some (.elem (.int Reuse.uint256Int)) ∧
      layout.storage ref = some (.leaf (Cells.loc (ks.foldl Cells.dig (.ofNat v.slot)))) := by
  induction ds generalizing slots n with
  | nil =>
    change Except.ok (ε := String) [] = _ at compiled
    cases compiled; cases h
  | cons a ds ih =>
    rw [List.zipIdx_cons] at subset compiled
    rw [List.mapM_cons] at compiled
    obtain ⟨b,bok,rest⟩ := Ingest.bind_ok compiled
    obtain ⟨bs,tail,last⟩ := Ingest.bind_ok rest
    change Except.ok (ε := String) (b::bs) = _ at last
    cases last
    have bw := words b (List.mem_cons_self ..)
    obtain ⟨hn,off,key⟩ := storage_ok maps (subset _ (List.mem_cons_self ..)) bok bw
    change a.name = b.name at hn
    rw [slot,List.find?_cons] at h
    cases eq : b.name == name <;> simp only [eq] at h
    · obtain ⟨_,word,small,steps⟩ := ih (fun _ m => subset _ (List.mem_cons_of_mem _ m))
        tail (fun v hv => words _ (List.mem_cons_of_mem b hv)) h
      refine ⟨by simp,word,small,?_⟩
      intro ks len
      obtain ⟨ty,loc⟩ := steps ks len
      refine ⟨?_,loc⟩
      unfold Stele.storageTypeAt? at ty ⊢
      simpa only [List.find?_cons,hn,eq,↓reduceIte,Bool.false_eq_true] using ty
    · cases h
      refine ⟨by simp,bw,off,?_⟩
      intro ks len
      obtain ⟨ty,loc⟩ := key ks len
      refine ⟨?_,(eq_of_beq eq) ▸ loc⟩
      unfold Stele.storageTypeAt?
      simp only [List.find?_cons,hn,eq]
      exact ty

private theorem words_ok (h : admit src = .ok ()) :
    ∀ v ∈ src.storage, v.ty = .uint256 := by
  unfold admit at h
  by_cases ok : src.storage.all (fun s => decide (s.ty = Frontend.Stele.Ty.uint256)) = true
  · simpa [List.all_eq_true] using ok
  · rw [if_neg ok] at h
    contradiction

private theorem matched {u : Site} {fr : Stele.Frame} {e : EVM.State} {s : State}
    {values conv} {result : Nat × Nat}
    (h : Stele.steleExec u.cfg u.c ∅ u.x.σ u.x.σ₀ u.x.gas u.x.A u.x.I
      (.returned fr e values) conv)
    (mem : u.memory s.store e.accountMap)
    (eq : Stele.returnDataEquiv ⟨(encodePair result).toArray⟩ values conv) :
    Match u.x u.cfg u.c u.p (.inr (.inl result, s)) := by
  cases u.p <;> refine ⟨fr,e,values,conv,h,?_,eq⟩ <;>
    by_cases empty : u.c.storage.isEmpty <;> simpa [Site.memory,empty] using mem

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
    (decoded : u.cfg.externalABI.decodeCalldata? (t.params.map Stele.Param.name)
      (Stele.transitionSignature t).paramTypes u.x.I.calldata = some locals)
    (types : Ingest.resultType Ingest.abi t.returnType = .ok ty)
    (exec : Seq u t.body (u.fr locals) u.x.state r)
    (post : Post (D := [Pair]) u locals writes ty .here
      (done (.envelope ty .here)) k r out) :
    Match u.x u.cfg u.c u.p out := by
  have call : ∀ {r}, Stele.ExecFuncBody u.cfg (u.fr locals) u.x.state t.body r →
      Stele.steleExec u.cfg u.c ∅ u.x.σ u.x.σ₀ u.x.gas u.x.A u.x.I r (.abi t.returnType) :=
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
theorem applyBody (agree : layout.Agrees cfg c) (ing : Ingest.contract c layout.storage layout.selectors = .ok src)
    (adm : admit src = .ok ()) {t : Stele.TransitionDecl} {ft : TransitionDecl}
    (i : Ingest.transition t ft.selector = .ok ft)
    (correct : ∀ u : Site, u.layout = layout → u.c = c → u.slots = src.storage →
      Correct u (Internal.stmts u.slots ft.body) (Seq u t.body)) :
    BodySound cfg c src t ft := by
  intro x p st args mode store hit dec Γ s ρ sync names clean d el k out run
  obtain ⟨_,_,_,slots,_⟩ := Ingest.contract_ok ing
  let u : Site := ⟨cfg,layout,c,src.storage,x,p,mode,agree,fun h =>
    lookup_ok agree.2.2.2 (fun _ m => m) slots (words_ok adm) h⟩
  have env : Aligned u args x.state (initial x st (!c.storage.isEmpty) (!c.storage.isEmpty)) := by
    refine ⟨clean,rfl,rfl,rfl,?_⟩
    rw [Site.memory]
    split
    · rfl
    · rename_i h
      exact store (fun eq => h (List.isEmpty_iff.mpr eq))
  obtain ⟨r,exec,post⟩ := correct u rfl rfl rfl env True.intro sync names ft.returnType .here
    (done (.envelope ft.returnType .here)) el run
  exact finish (u := u) hit dec (Ingest.transition_ok i).2.2.2.1 exec post

end SteleBridge.Elab
