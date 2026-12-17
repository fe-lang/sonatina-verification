import SteleBridge.Decode
import SteleBridge.Admission

/-! Structural information carried by a successful ABI table ingestion. -/

set_option autoImplicit false
set_option genInjectivity false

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

theorem transition_ok {t : Stele.TransitionDecl} {ft : TransitionDecl} {sel}
    (ing : transition t sel = .ok ft) :
    sel = ft.selector ∧
    t.params.map Stele.Param.name = ft.params.map Param.name ∧
    t.params.map Stele.Param.ty = ft.params.map (Decode.scalar ∘ Param.ty) ∧
    resultType abi t.returnType = .ok ft.returnType ∧ block t.body = .ok ft.body := by
  unfold transition at ing
  obtain ⟨ps,eq,rest⟩ := bind_ok ing
  obtain ⟨ty,ret,rest⟩ := bind_ok rest
  obtain ⟨xs,b,done⟩ := bind_ok rest
  change Except.ok (ε := String) (⟨⟨t.name,ps,ty,xs⟩,sel⟩ : TransitionDecl) = _ at done
  cases done
  exact ⟨rfl, (params_ok eq).1, (params_ok eq).2, ret, b⟩

private theorem throw_bind {α β : Type} (e : String) (k : α → Except String β) :
    ((throw e) >>= k) = .error e := rfl

theorem contract_ok {layout : Layout} {c : Stele.ContractDecl} {src : ContractDecl}
    (ing : contract c layout.storage layout.selectors = .ok src) :
    c.fallback = none ∧ c.receive = none ∧
    layout.selectors.length = c.transitions.length ∧
    c.storage.zipIdx.mapM (storage layout.storage) = .ok src.storage ∧
    (c.transitions.zip layout.selectors).mapM (fun (t,s) => transition t s) = .ok src.transitions := by
  simp only [contract,pure_bind,throw_bind] at ing
  iterate 6 (split at ing <;> try contradiction)
  rename_i nofallback len
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at nofallback
  obtain ⟨st,es,rest⟩ := bind_ok ing
  obtain ⟨fs,_,rest⟩ := bind_ok rest
  obtain ⟨ts,et,done⟩ := bind_ok rest
  change Except.ok (ε := String) (⟨c.name,st,fs,ts⟩ : ContractDecl) = _ at done
  cases done
  exact ⟨nofallback.1,nofallback.2,len,es,et⟩

end SteleBridge.Ingest

namespace SteleBridge.Ingest
open Frontend.Stele

inductive Rows : List Stele.TransitionDecl → List Nat → List TransitionDecl → Prop
  | nil : Rows [] [] []
  | cons {t ft ts ids fs}
      (ing : transition t ft.selector = .ok (ft : TransitionDecl))
      (sel : ft.selector < 2^32)
      (len : 4 + 32 * ft.params.length < 2^255 + 4)
      (ok : Admission.statements ft.body = .ok ())
      (tail : Rows ts ids fs) : Rows (t :: ts) (ft.selector :: ids) (ft :: fs)

theorem Rows.bounds {ts ids fs} (h : Rows ts ids fs) : ∀ i ∈ ids, i < 2^32 := by
  induction h with
  | nil => simp
  | cons _ sel _ _ _ ih =>
    intro i m
    rcases List.mem_cons.mp m with rfl|mi
    · exact sel
    · exact ih _ mi

private theorem rowsAux {ts : List Stele.TransitionDecl} {ids : List Nat} {fs}
    (len : ids.length = ts.length)
    (ing : (ts.zip ids).mapM (fun (t,s) => transition t s) = .ok fs)
    (adm : Admission.transitions fs = .ok ()) : Rows ts ids fs := by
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
      simp only [Admission.transitions,pure_bind,throw_bind] at adm
      iterate 3 (split at adm <;> try contradiction)
      rename_i hi _ lo
      obtain ⟨_,ok,tail⟩ := bind_ok adm
      exact .cons ht hi lo ok (ih (Nat.succ.inj len) hs tail)

theorem rows {layout : Layout} {c : Stele.ContractDecl} {src : ContractDecl}
    (ing : contract c layout.storage layout.selectors = .ok src)
    (adm : admit src = .ok ()) : Rows c.transitions layout.selectors src.transitions := by
  obtain ⟨_,_,len,_,table⟩ := contract_ok ing
  simp only [admit,pure_bind,throw_bind] at adm
  iterate 3 (split at adm <;> try contradiction)
  exact rowsAux len table adm

end SteleBridge.Ingest
