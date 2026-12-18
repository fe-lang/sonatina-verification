import SteleBridge.BodySound
import SteleBridge.Immutable
import SteleBridge.Ingested
import SteleBridge.Basic
import SteleBridge.Encode

/-!
# Connecting storage layouts and successful blocks to ABI observations
-/

set_option autoImplicit false
namespace SteleBridge.Elab
open EvmBridge Sonatina Sonatina.Sequent Frontend.Stele Frontend.Stele.Internal
open SonatinaExamples.Stele (encodeABI)
open Builder (cmd)

variable {cfg : Stele.Config} {layout : Layout} {c : Stele.ContractDecl} {src : ExtendedDecl}

private theorem scalar_ok {e t} (ing : Ingest.scalar e = .ok t) : e = scalarName t := by
  have eq := Ingest.abi_ok (x := .elem e) ing
  cases t <;> exact ABI.ABIType.elem.inj eq

private theorem leaf_ok (loc : Stele.StorageLoc) {t} (bits : loc.bitOffset = none)
    (ing : Ingest.scalar loc.type = .ok t) (name : String) :
    loc = Packed.loc ⟨⟨name,t⟩,loc.slot.toNat,[],⟨loc.offset,loc.size,loc.hbound⟩⟩ loc.slot := by
  obtain ⟨k,o,z,_,b,ty⟩ := loc
  have eq : ty = scalarName t := scalar_ok ing
  change b = none at bits
  subst b ty
  rfl

/- All mapping indices select the declared type's next dimension. Keys
are already evaluated, so the storage type query cannot affect control. -/
set_option backward.match.sparseCases false in
private theorem types {t keys kind}
    (ing : Ingest.storageType t = .ok (keys,kind)) :
    Cells.depth t = keys.length ∧ ∀ ks : List Stele.KeyValue,
      ks.length = keys.length →
      (ks.map Stele.EvaledStorageRefStep.mindex).foldlM Stele.storageTypeStep? t =
        some (.elem (scalarName kind)) := by
  cases t <;> try contradiction
  case elem e =>
    change (do return ([], ← Ingest.scalar e)) =
      (Except.ok (keys,kind) : Except String (List Frontend.Stele.Ty × Frontend.Stele.Ty)) at ing
    obtain ⟨_,ty,ok⟩ := Ingest.bind_ok ing
    cases ok
    obtain rfl := scalar_ok ty
    exact ⟨rfl,by intro ks h; cases ks <;> first | rfl | contradiction⟩
  case mapping k v =>
    change (do
      let key ← Ingest.scalar k
      let rest ← Ingest.storageType v
      return (key :: rest.1,rest.2)) = Except.ok (keys,kind) at ing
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
    (ok : Ingest.storage layout.storage d = .ok v) :
    d.1.name = v.name ∧ v.slot < wordMod ∧ ∀ ks : List Stele.KeyValue,
      ks.length = v.keys.length →
      (ks.map Stele.EvaledStorageRefStep.mindex).foldlM Stele.storageTypeStep? d.1.ty =
        some (.elem (scalarName v.ty)) ∧
      layout.storage ⟨v.name,ks.map Stele.EvaledStorageRefStep.mindex⟩ =
        some (.leaf (Packed.loc v (ks.foldl Cells.dig (.ofNat v.slot)))) := by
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
    by_cases h : leaf.bitOffset.isNone = true
    · cases sc : Ingest.scalar leaf.type <;>
        simp only [bind,Except.bind,h,↓reduceIte,pure,Except.pure,sc] at ok <;> try contradiction
      rename_i actual
      by_cases eq : actual = ty
      · rw [if_pos eq] at ok
        cases ok
        simp only [Option.isNone_iff_eq_none] at h
        subst_vars
        refine ⟨rfl,leaf.slot.val.isLt,?_⟩
        intro ks len
        refine ⟨(types ing).2 ks len,?_⟩
        cases ks <;> try contradiction
        have recover : Ethereum.UInt256.ofNat leaf.slot.toNat = leaf.slot :=
          congrArg Ethereum.UInt256.mk (Fin.ext (wrap256_of_lt leaf.slot.val.isLt))
        rw [List.foldl_nil,recover]
        exact loc.trans (congrArg (some ∘ Stele.StorageAddr.leaf)
          (leaf_ok _ h sc d.1.name))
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

/-- The current suffix keeps the original slot indices and has already
passed layout translation. -/
private def SlotSuffix (layout : Layout) (c : Stele.ContractDecl) (ds : List Stele.StorageDecl)
    (n : Nat) (slots : Slots) : Prop :=
  (∀ d ∈ ds.zipIdx n, d ∈ c.storage.zipIdx) ∧
  (ds.zipIdx n).mapM (Ingest.storage layout.storage) = .ok slots

private theorem lookup_ok {ds : List Stele.StorageDecl} {n : Nat} {slots : Slots}
    (maps : Cells.Covers layout.storage c.storage) (suffix : SlotSuffix layout c ds n slots)
    {name v} (h : slot slots name = .ok v) :
    ds ≠ [] ∧ v.slot < wordMod ∧
    ∀ ks : List Stele.KeyValue, ks.length = v.keys.length →
      let ref := Stele.EvaledStorageRef.mk name (ks.map Stele.EvaledStorageRefStep.mindex)
      Stele.storageTypeAt? ds ref = some (.elem (scalarName v.ty)) ∧
      layout.storage ref = some (.leaf (Packed.loc v (ks.foldl Cells.dig (.ofNat v.slot)))) := by
  induction ds generalizing slots n with
  | nil =>
    have compiled := suffix.2
    change Except.ok (ε := String) [] = _ at compiled
    cases compiled; cases h
  | cons a ds ih =>
    obtain ⟨subset,compiled⟩ := suffix
    rw [List.zipIdx_cons] at subset compiled
    rw [List.mapM_cons] at compiled
    obtain ⟨b,bok,rest⟩ := Ingest.bind_ok compiled
    obtain ⟨bs,tail,last⟩ := Ingest.bind_ok rest
    change Except.ok (ε := String) (b::bs) = _ at last
    cases last
    obtain ⟨hn,off,key⟩ := storage_ok maps (subset _ (List.mem_cons_self ..)) bok
    change a.name = b.name at hn
    rw [slot,List.find?_cons] at h
    cases eq : b.name == name <;> simp only [eq] at h
    · obtain ⟨_,small,steps⟩ := ih (n := n+1) (slots := bs)
        ⟨fun _ m => subset _ (List.mem_cons_of_mem _ m),tail⟩ h
      refine ⟨by simp,small,?_⟩
      intro ks len
      obtain ⟨ty,loc⟩ := steps ks len
      refine ⟨?_,loc⟩
      unfold Stele.storageTypeAt? at ty ⊢
      simpa only [List.find?_cons,hn,eq,↓reduceIte,Bool.false_eq_true] using ty
    · cases h
      refine ⟨by simp,off,?_⟩
      intro ks len
      obtain ⟨ty,loc⟩ := key ks len
      refine ⟨?_,(eq_of_beq eq) ▸ loc⟩
      unfold Stele.storageTypeAt?
      simp only [List.find?_cons,hn,eq]
      exact ty

theorem distinct_ok {xs : List String} (ok : Ingest.distinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [Ingest.distinct] at ok
    obtain ⟨h,r⟩ := Bool.and_eq_true_iff.mp ok
    exact List.nodup_cons.mpr ⟨by simpa using h,ih r⟩

private theorem immutable_ok {is : List Stele.ImmutableDecl} {ps : List Param}
    (dups : (is.map Stele.ImmutableDecl.name).Nodup)
    (ing : is.mapM (fun d => do return (⟨d.name, ← Ingest.scalar d.ty⟩ : Param)) = .ok ps) :
    ∀ p ∈ ps, ∃ t, (is.find? (·.name == p.name)).map (·.ty) = some t ∧ Ingest.scalar t = .ok p.ty := by
  induction is generalizing ps with
  | nil => cases ing; simp
  | cons i is ih =>
    rw [List.mapM_cons] at ing
    obtain ⟨q,first,rest⟩ := Ingest.bind_ok ing
    obtain ⟨qs,tail,last⟩ := Ingest.bind_ok rest
    obtain ⟨_,kind,eq⟩ := Ingest.bind_ok first
    cases last; cases eq
    obtain ⟨no,nd⟩ := List.nodup_cons.mp dups
    intro p hp
    rcases List.mem_cons.mp hp with rfl|mem
    · exact ⟨_,by simp,kind⟩
    obtain ⟨t,get,ok⟩ := ih nd tail p mem
    refine ⟨t,?_,ok⟩
    by_cases bad : i.name = p.name
    · cases found : is.find? (·.name == p.name) with
      | none => rw [found] at get; contradiction
      | some d =>
        have h := List.find?_some found
        simp only [beq_iff_eq] at h
        exact (no (List.mem_map.mpr ⟨d,List.mem_of_find?_eq_some found,h.trans bad.symm⟩)).elim
    · simpa [bad] using get

private theorem locateTemp (agree : layout.Agrees cfg c) (h : Ingest.Parsed layout c src)
    (checked : Ingest.Admitted src) (v : Frontend.Stele.StorageDecl) (m : v ∈ src.transient) :
    AtTransient cfg c v := by
  have named := checked.temp v m
  have eq : slot src.transient v.name = .ok v := by
    unfold SteleBridge.named at named
    unfold slot
    split at named
    · rename_i e
      rw [e,of_decide_eq_true named]
    · contradiction
  obtain ⟨ne,_,ok⟩ := lookup_ok (layout := {layout with storage := layout.transient})
    (c := {c with storage := c.transient}) (n := 0) (ds := c.transient) agree.2.2.2.2.2
    ⟨fun _ m => m,h.temporary⟩ eq
  exact ⟨layout.transient,agree.2.2.2.2.1 ne,ok⟩

noncomputable def site (agree : layout.Agrees cfg c) (ing : Ingest.extended layout c = .ok src)
    (adm : admitExtended src = .ok ()) (x : Tx) (p : Bool) (mode : p = x.I.perm)
    (ctor : Bool) : Site :=
  let h := Ingest.parsed ing
  let a := Ingest.admitted adm
  let unique := distinct_ok h.unique
  ⟨{bindings src with ctor},cfg,layout,c,src.storage,x,p,mode,agree,(fun _ m => h.methods ▸ m),
    fun eq => lookup_ok (n := 0) (ds := c.storage) agree.2.2.2.1 ⟨fun _ m => m,h.slots⟩ eq,
    unique,locateTemp agree h a,(fun _ => h.procs),immutable_ok unique h.imms⟩

private theorem matched {imms} {u : Site} {fr : Stele.Frame} {e : EVM.State} {s : State}
    {values conv} {result : ExitVal V ABIExits}
    (h : Stele.steleExec u.cfg u.c imms u.x.σ u.x.σ₀ u.x.gas u.x.A u.x.I
      (.returned fr e values) conv)
    (resultOk : u.memory s e.accountMap ∧
      Stele.returnDataEquiv ⟨(encodeABI result).toArray⟩ values conv) :
    Match u.x u.cfg u.c imms u.p (.inr (result, s)) := by
  cases u.p <;> exact ⟨fr,e,values,conv,h,resultOk⟩

private theorem done_eq {Γ : Internal.Ctx} {s : Locals Γ} {ρ : Env V Γ}
    {p k d ty} {σ : State} {out : Result p}
    (el : done (.envelope ty) s = .ok (d : C Γ ABIExits))
    (run : cmd (machineFor p) d ρ σ k = some out) :
    ty = none ∧ out = .inr (.inl (),σ) := by
  cases ty with
  | some => cases el
  | none =>
    cases el
    rw [Builder.cmd_cut, Builder.cons_covar] at run
    exact ⟨rfl, (Option.some.inj run).symm⟩

private theorem finish {u : Site} {t : Stele.TransitionDecl} {locals writes ty k r out}
    {imms : Stele.Store}
    (call : Invoke u.x u.cfg u.c imms locals t)
    (types : Ingest.resultType Ingest.abi t.returnType = .ok ty)
    (exec : Seq u t.body (u.fr ⟨locals,imms⟩) u.x.state r)
    (post : Post (Δ := ABIExits) u ⟨locals,imms⟩ writes (.envelope ty)
      (done (.envelope ty)) k .outside r out) :
    Match u.x u.cfg u.c imms u.p out := by
  cases post with
  | normal align _ _ el run =>
    obtain ⟨rfl,rfl⟩ := done_eq el run
    exact matched (call (.execBlockOK exec)) ⟨align.store,fallthroughABI types⟩
  | returned align rep =>
    cases ty with
    | none =>
      change _ = [] at rep
      cases rep
      exact matched (result := .inl ()) (call (.execBlockRet exec)) ⟨align.store,emptyABI types⟩
    | some ty =>
      simp only [Exit.envelope, DeliveredTo, Delivered] at rep
      obtain ⟨x,rfl,v⟩ := rep
      exact matched (result := .inr (.inl _)) (call (.execBlockRet exec)) ⟨align.store,returnedABI types v⟩
  | reverted =>
    cases u.p <;> exact ⟨_,_,call (.execBlockRevert exec),.guard⟩
  | forbidden hp =>
    rw [hp]
    exact ⟨_,call (.execBlockStatic exec)⟩

/-- A correct block on its validated Solidity layout supplies the complete
transition obligation, including the void fallthrough and both stop kinds. -/
theorem applyBody (agree : layout.Agrees cfg c) (ing : Ingest.extended layout c = .ok src)
    (adm : admitExtended src = .ok ()) {imms : Stele.Store} (fit : Stele.immutablesFit c imms)
    {t : Stele.TransitionDecl} {ft : TransitionDecl}
    (i : Ingest.transitionIn (bindings src) t ft.selector = .ok ft)
    (correct : ∀ u : Site, u.b = bindings src →
      Correct u (Internal.stmts u.tables ft.body) (Seq u t.body)) :
    BodySound cfg c src t ft imms := by
  intro x p args mode call Γ s ρ decoded d el k out run
  obtain ⟨sync,clean⟩ := decoded
  let u := site agree ing adm x p mode false
  have env : Aligned u ⟨args,imms⟩ x.state (initial x imms src.procedures) :=
    ⟨clean,rfl,rfl,rfl,by unfold Site.memory; rw [show (initial x imms src.procedures).aux.token = encodeToken x.σ from rfl, decode_encodeToken]; exact inputs_entry x imms,fun _ => fit,
      immutableReads (b := u.b) fit u.declaration,⟨rfl,rfl,by rw [show (initial x imms src.procedures).aux.token = encodeToken x.σ from rfl, decode_encodeToken]; rfl⟩,fun _ => rfl⟩
  obtain ⟨r,exec,post⟩ := correct u rfl env True.intro sync (.envelope ft.returnType) .outside
    (done (.envelope ft.returnType)) el run
  exact finish (u := u) call (Ingest.transition_ok i).2.2.2.1 exec post

end SteleBridge.Elab
