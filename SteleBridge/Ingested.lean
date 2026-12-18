import SteleBridge.Decode
import SteleBridge.Admission

/-! Structural information carried by a successful ABI table ingestion. -/

set_option autoImplicit false
namespace SteleBridge.Ingest
open Frontend.Stele

theorem abi_ok {x : ABI.ABIType} {t : Ty} (h : abi x = .ok t) :
    x = Decode.scalar t := by
  cases x <;> try contradiction
  rename_i e
  cases e <;> try contradiction
  case int i =>
    cases i <;> try contradiction
    rename_i bits
    change (if bits.val = 256 then Except.ok Ty.uint256 else .error "expected uint256") = _ at h
    split at h <;> try contradiction
    cases h
    apply congrArg ABI.ABIType.elem
    apply congrArg ABI.ElemType.int
    apply congrArg ABI.IntType.uint
    apply Subtype.ext
    assumption
  all_goals cases h; rfl

theorem bind_ok {α β : Type} {e : Except String α} {f : α → Except String β}
    {y} (h : e >>= f = .ok y) : ∃ a, e = .ok a ∧ f a = .ok y := by
  cases e with
  | error => cases h
  | ok x => exact ⟨_,rfl,h⟩

private theorem params_ok {ps : List Stele.Param} {qs : List Param}
    (h : ps.mapM (fun p => do return (⟨p.name, ← abi p.ty⟩ : Param)) = .ok qs) :
    ps.map Stele.Param.name = qs.map Param.name ∧
    ps.map Stele.Param.ty = qs.map (Decode.scalar ∘ Param.ty) := by
  induction ps generalizing qs with
  | nil => change Except.ok (ε := String) [] = _ at h; cases h; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at h
    obtain ⟨q,hq,tail⟩ := bind_ok h
    obtain ⟨xs,rest,last⟩ := bind_ok tail
    obtain ⟨ty,ht,prop⟩ := bind_ok hq
    change Except.ok (ε := String) (q::xs) = _ at last
    change Except.ok (ε := String) (⟨p.name,ty⟩ : Param) = _ at prop
    cases last; cases prop
    obtain ⟨h₁,h₂⟩ := ih rest
    simp [h₁,h₂,abi_ok ht]

theorem transition_ok {b : Bindings} {t : Stele.TransitionDecl} {ft : TransitionDecl} {sel}
    (ing : transitionIn b t sel = .ok ft) :
    sel = ft.selector ∧
    t.params.map Stele.Param.name = ft.params.map Param.name ∧
    t.params.map Stele.Param.ty = ft.params.map (Decode.scalar ∘ Param.ty) ∧
    resultType abi t.returnType = .ok ft.returnType ∧ blockIn b t.body = .ok ft.body := by
  unfold transitionIn at ing
  obtain ⟨ps,eq,rest⟩ := bind_ok ing
  obtain ⟨ty,ret,rest⟩ := bind_ok rest
  obtain ⟨xs,b,done⟩ := bind_ok rest
  change Except.ok (ε := String) (⟨⟨t.name,ps,ty,xs⟩,sel⟩ : TransitionDecl) = _ at done
  cases done
  exact ⟨rfl, (params_ok eq).1, (params_ok eq).2, ret, b⟩

private theorem throw_bind {α β : Type} (e : String) (k : α → Except String β) :
    ((throw e) >>= k) = .error e := rfl

structure Parsed (layout : Layout) (c : Stele.ContractDecl) (src : ExtendedDecl) : Prop where
  len : layout.selectors.length = c.transitions.length
  methods : src.external = layout.external
  unique : distinct (c.immutables.map Stele.ImmutableDecl.name) = true
  imms : c.immutables.mapM (fun d => do return (⟨d.name, ← scalar d.ty⟩ : Param)) = .ok src.immutables
  temporary : c.transient.zipIdx.mapM (storage layout.transient) = .ok src.transient
  procs : c.functions.mapM procedure = .ok src.procedures
  slots : c.storage.zipIdx.mapM (storage layout.storage) = .ok src.storage
  rc : c.receive.mapM (handler (bindings src)) = .ok src.receive
  fb : c.fallback.mapM (handler (bindings src)) = .ok src.fallback
  table : (c.transitions.zip layout.selectors).mapM (fun (t,s) => transitionIn (bindings src) t s) =
    .ok src.transitions

variable {layout : Layout} {c : Stele.ContractDecl} {src : ExtendedDecl}

theorem parsed (ing : extended layout c = .ok src) : Parsed layout c src := by
  simp only [extended,pure_bind,throw_bind] at ing
  iterate 3 (split at ing <;> try contradiction)
  rename_i _ len unique
  obtain ⟨_,imms,ing⟩ := bind_ok ing
  obtain ⟨_,ts,ing⟩ := bind_ok ing
  obtain ⟨_,procs,ing⟩ := bind_ok ing
  obtain ⟨_,slots,ing⟩ := bind_ok ing
  obtain ⟨_,rc,ing⟩ := bind_ok ing
  obtain ⟨_,fb,ing⟩ := bind_ok ing
  obtain ⟨_,table,ing⟩ := bind_ok ing
  cases ing
  exact ⟨len,rfl,unique,imms,ts,procs,slots,rc,fb,table⟩

theorem imms_ok (ing : extended layout c = .ok src) :
    c.immutables.mapM (fun d => do return (⟨d.name, ← scalar d.ty⟩ : Param)) = .ok src.immutables :=
  (parsed ing).imms

structure Admitted (src : ExtendedDecl) : Prop where
  temp : ∀ v ∈ src.transient, named src.transient v = true
  rc : admitHandler (bindings src) src.receive = .ok ()
  fb : admitHandler (bindings src) src.fallback = .ok ()
  table : Admission.transitionsIn (bindings src) src.transitions = .ok ()

theorem admitted (adm : admitExtended src = .ok ()) : Admitted src := by
  simp only [admitExtended,pure_bind,throw_bind] at adm
  split at adm <;> try contradiction
  rename_i a
  obtain ⟨_,rc,adm⟩ := bind_ok adm
  obtain ⟨_,fb,table⟩ := bind_ok adm
  exact ⟨by simpa [List.all_eq_true] using a,rc,fb,table⟩

inductive Handler (b : Bindings) : Option Stele.TransitionDecl → Option FunctionDecl → Prop
  | none : Handler b none none
  | some {t f} (ing : transitionIn b t 0 = .ok ⟨f,0⟩) (ps : t.params = []) (ty : t.returnType = [])
      (fps : f.params = []) (fty : f.returnType = none)
      (ok : Admission.statementsIn b f.body = .ok ()) : Handler b (some t) (some f)

private theorem handler_ok {b : Bindings} {t : Option Stele.TransitionDecl} {f}
    (ing : t.mapM (handler b) = .ok f) (adm : admitHandler b f = .ok ()) : Handler b t f := by
  cases t with
  | none => cases ing; exact .none
  | some t =>
    change (do return some (← handler b t)) = Except.ok f at ing
    obtain ⟨_,ok,h⟩ := bind_ok ing
    cases h
    simp only [handler,pure_bind,throw_bind] at ok
    split at ok
    · rename_i good
      simp only [Bool.and_eq_true,List.isEmpty_iff] at good
      obtain ⟨⟨f,n⟩,imported,h⟩ := bind_ok ok
      cases h
      obtain ⟨hsel,params,_,ret,_⟩ := transition_ok imported
      change 0 = n at hsel; subst n
      rw [good.1,List.map_nil] at params
      rw [good.2] at ret
      exact .some imported good.1 good.2 (List.map_eq_nil_iff.mp params.symm) (Except.ok.inj ret.symm) adm
    · contradiction

theorem handlers (ing : extended layout c = .ok src) (adm : admitExtended src = .ok ()) :
    Handler (bindings src) c.receive src.receive ∧ Handler (bindings src) c.fallback src.fallback :=
  ⟨handler_ok (parsed ing).rc (admitted adm).rc,handler_ok (parsed ing).fb (admitted adm).fb⟩

inductive Rows (b : Bindings) : List Stele.TransitionDecl → List Nat → List TransitionDecl → Prop
  | nil : Rows b [] [] []
  | cons {t ft ts ids fs}
      (ing : transitionIn b t ft.selector = .ok (ft : TransitionDecl))
      (sel : ft.selector < 2^32)
      (len : 4 + 32 * ft.params.length < 2^255 + 4)
      (pub : ∀ p ∈ ft.params, secret p.name = false)
      (ok : Admission.statementsIn b ft.body = .ok ())
      (tail : Rows b ts ids fs) : Rows b (t :: ts) (ft.selector :: ids) (ft :: fs)

theorem Rows.bounds {b} {ts ids fs} (h : Rows b ts ids fs) : ∀ i ∈ ids, i < 2^32 := by
  induction h with
  | nil => simp
  | cons _ sel _ _ _ _ ih =>
    intro i m
    rcases List.mem_cons.mp m with rfl|mi
    · exact sel
    · exact ih _ mi

private theorem rowsAux {b} {ts : List Stele.TransitionDecl} {ids : List Nat} {fs}
    (len : ids.length = ts.length)
    (ing : (ts.zip ids).mapM (fun (t,s) => transitionIn b t s) = .ok fs)
    (adm : Admission.transitionsIn b fs = .ok ()) : Rows b ts ids fs := by
  induction ts generalizing ids fs with
  | nil =>
    cases ids <;> try contradiction
    change Except.ok (ε := String) [] = _ at ing; cases ing; exact .nil
  | cons t ts ih =>
    cases ids with
    | nil => contradiction
    | cons sel ids =>
      rw [List.zip_cons_cons, List.mapM_cons] at ing
      obtain ⟨ft,ht,rest⟩ := bind_ok ing
      obtain ⟨fs,hs,done⟩ := bind_ok rest
      change Except.ok (ε := String) (ft :: fs) = _ at done; cases done
      have eq := (transition_ok ht).1
      subst sel
      simp only [Admission.transitionsIn,pure_bind,throw_bind] at adm
      iterate 4 (split at adm <;> try contradiction)
      rename_i hi _ lo pub
      obtain ⟨_,ok,tail⟩ := bind_ok adm
      exact .cons ht hi lo (by simpa [List.all_eq_true] using pub) ok (ih (Nat.succ.inj len) hs tail)

theorem rows (ing : extended layout c = .ok src) (adm : admitExtended src = .ok ()) :
    Rows (bindings src) c.transitions layout.selectors src.transitions :=
  rowsAux (parsed ing).len (parsed ing).table (admitted adm).table

end SteleBridge.Ingest
