import SteleBridgeAuto.Constructor.Arguments
import SteleBridgeAuto.Constructor.Loader
import SteleBridge.SetImmutable
import SteleBridge.Pack

/-! # Constructor entry environment

The decoded locals have pairwise distinct public names. The constructor
starts with zero-valued immutable locals, disjoint from those parameters.
-/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Creation
open Sonatina Sonatina.Sequent Sonatina.Binding Prelude
open Frontend.Stele Frontend.Stele.Internal Frontend.Stele.Constructor
open Elab

variable {ps : List Param} {args : List Stele.Value} {bs : Bytes} {off : Nat}
  {c : Stele.ContractDecl} {l : Data}

def privatize (p : Param) : Param := ⟨privateName p.name,p.ty⟩

theorem unique (h : validateParams ps = .ok ()) : (ps.map Param.name).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    rw [validateParams] at h
    split at h
    · contradiction
    · rename_i fresh
      refine List.nodup_cons.mpr ⟨?_,ih h⟩
      rintro hit
      obtain ⟨q,atQ,eq⟩ := List.mem_map.mp hit
      exact fresh (List.any_eq_true.mpr ⟨q,atQ,beq_iff_eq.mpr eq.symm⟩)

theorem names (xs : Bindings) : Names (scope xs) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih => cases a; exact ih.pushVar _

private theorem sync_input (xs : Bindings)
    (h : ∀ a ∈ xs, Field a.1 l (a.2.read (wordAt bs))) :
    Sync (scope xs) (Constructor.initial (wordAt bs) xs) l := by
  induction xs with
  | nil => exact Sync.empty
  | cons a xs ih =>
    obtain ⟨p,i⟩ := a
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact h _ (.head _)
    obtain ⟨⟨q,j⟩,mem,rfl⟩ := List.mem_map.mp hb
    change Field q l (All.lookup (Constructor.initial (wordAt bs) xs) ((Thin.id (ctx xs)).embed j))
    rw [Builder.lookup_embed]
    rw [Thin.selectId]
    exact ih (fun a m => h a (.tail _ m)) _ (List.mem_filter.mp mem).1

def pairs (ps : List Param) (args : List Stele.Value) := (ps.map Param.name).zip args

private theorem Values.clean (v : Values bs off ps args) :
    ∀ y ∈ pairs ps args, ∀ er ty, y.2 ≠ .storageRef er ty := by
  induction v with
  | nil => intro y h; cases h
  | @cons p x ps args off rep _ ih =>
    intro y h er ty
    rcases List.mem_cons.mp h with rfl|mem
    · intro eq
      change x = _ at eq
      rw [eq] at rep
      obtain ⟨_,bad⟩ := rep
      cases hty : p.ty <;> rw [hty] at bad <;> rw [Decode.unpack] at bad <;> first | cases bad | split at bad <;> cases bad
    · exact ih _ mem er ty

private theorem Values.sync (v : Values bs off ps args)
    (pub : ∀ p ∈ ps, secret p.name = false)
    (look : ∀ y ∈ pairs ps args, l.locals.get? y.1 = some y.2) :
    ∀ a ∈ arguments off ps, Field a.1 l (a.2.read (wordAt bs)) := by
  induction v with
  | nil => intro a h; cases h
  | @cons p x ps args off rep _ ih =>
    intro a h
    rcases List.mem_cons.mp h with rfl|mem
    · refine ⟨x,?_,rep⟩
      change l.get? p.name = some x
      rw [Data.get?,if_neg (by simp [pub p (.head _)])]
      exact look _ (.head _)
    · exact ih (fun a mem => pub a (.tail _ mem)) (fun y m => look y (.tail _ m)) _ mem

private theorem zero_imm {d : Stele.ImmutableDecl} (nd : (c.immutables.map Stele.ImmutableDecl.name).Nodup)
    (mem : d ∈ c.immutables) :
    (Stele.initialImmutables c).get? d.name = some (Stele.elemDefaultValue d.ty) := by
  let add := fun (a : Stele.Store) (v : Stele.ImmutableDecl) => a.insert v.name (Stele.elemDefaultValue v.ty)
  have skip (xs : List Stele.ImmutableDecl) (s : Stele.Store)
      (no : d.name ∉ xs.map Stele.ImmutableDecl.name) :
      (xs.foldl add s).get? d.name = s.get? d.name := by
    induction xs generalizing s with
    | nil => rfl
    | cons v xs ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at no
      rw [List.foldl_cons,ih _ no.2]
      simp [add,Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert,Ne.symm no.1]
  change (c.immutables.foldl add ∅).get? _ = _
  generalize (∅ : Stele.Store) = s
  generalize c.immutables = xs at *
  induction xs generalizing s with
  | nil => cases mem
  | cons v xs ih =>
    rw [List.foldl_cons]
    have h := List.nodup_cons.mp nd
    rcases List.mem_cons.mp mem with rfl | mem
    · rw [skip _ _ h.1]; simp [add]
    · exact ih _ h.2 mem

theorem default_rep {ty t} (sc : Ingest.scalar t = .ok ty) :
    Represents ty 0 (Stele.elemDefaultValue t) := by
  have eq := Ingest.abi_ok (x := .elem t) sc
  cases ty <;> cases eq <;> exact ⟨by decide,rfl⟩

abbrev ImmParams (c : Stele.ContractDecl) (imms : List Param) :=
  c.immutables.mapM (fun d => do return (⟨d.name, ← Ingest.scalar d.ty⟩ : Param)) = .ok imms

private theorem corresponding {imms : List Param} (ing : ImmParams c imms) :
    List.Forall₂ (fun (d : Stele.ImmutableDecl) p =>
      d.name = p.name ∧ Ingest.scalar d.ty = .ok p.ty) c.immutables imms := by
  unfold ImmParams at ing
  generalize c.immutables = xs at *
  induction xs generalizing imms with
  | nil => cases ing; exact .nil
  | cons p ps ih =>
    rw [List.mapM_cons] at ing
    obtain ⟨a,head,rest⟩ := Ingest.bind_ok ing
    obtain ⟨tail,ts,h⟩ := Ingest.bind_ok rest
    obtain ⟨ty,ok,e⟩ := Ingest.bind_ok head
    cases h
    cases e
    exact .cons ⟨rfl,ok⟩ (ih ts)

private theorem leftMem {α β : Type} {r : α → β → Prop} {xs ys y}
    (h : List.Forall₂ r xs ys) (mem : y ∈ ys) : ∃ x ∈ xs, r x y := by
  induction h with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,.head _,h⟩
    obtain ⟨x,m,r⟩ := ih mem
    exact ⟨x,.tail _ m,r⟩

private theorem rightMem {α β : Type} {r : α → β → Prop} {xs ys x}
    (h : List.Forall₂ r xs ys) (mem : x ∈ xs) : ∃ y ∈ ys, r x y := by
  induction h with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|mem
    · exact ⟨_,.head _,h⟩
    obtain ⟨x,m,r⟩ := ih mem
    exact ⟨x,.tail _ m,r⟩

noncomputable def entry (c : Stele.ContractDecl) (args : List Stele.Value) : Data :=
  ⟨Std.HashMap.ofList ((c.ctor.params.map Stele.Param.name).zip args), Stele.initialImmutables c⟩

theorem synced {imms : List Param} (ing : ImmParams c imms)
    (nd : (c.immutables.map Stele.ImmutableDecl.name).Nodup)
    (eq : c.ctor.params.map Stele.Param.name = ps.map Param.name)
    (pub : ps.all (fun p => !secret p.name)) (ok : validateParams ps = .ok ())
    (ar : args.length = c.ctor.params.length) (v : Values bs 0 ps args) :
    let xs := Frontend.Stele.Constructor.bindings ps (imms.map privatize)
    let l := entry c args
    Sync (scope xs) (Constructor.initial (wordAt bs) xs) l ∧ Stele.immutablesFit c l.imms ∧
      ∀ n er ty, l.locals.get? n ≠ some (.storageRef er ty) := by
  let l := entry c args
  have ar' : (ps.map Param.name).length ≤ args.length := by rw [← eq,List.length_map,ar]
  have nd' : ((pairs ps args).map Prod.fst).Nodup := by
    rw [pairs,List.map_fst_zip ar']
    exact unique ok
  have eq' : l.locals = Std.HashMap.ofList (pairs ps args) := by simp [l,entry,pairs,eq]
  have look (y) (m : y ∈ pairs ps args) : l.locals.get? y.1 = some y.2 := by
    rw [eq',Std.HashMap.get?_eq_getElem?]
    refine Std.HashMap.getElem?_ofList_of_mem (beq_self_eq_true _) ?_ m
    simpa [List.Nodup,List.pairwise_map] using nd'
  refine ⟨sync_input _ ?_,?_,?_⟩
  · intro a mem
    rcases List.mem_append.mp mem with p|q
    · exact v.sync (fun _ h => by simpa using List.all_eq_true.mp pub _ h) look _ p
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp q
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,mem,eqName,sc⟩ := leftMem (corresponding ing) mp
    refine ⟨Stele.elemDefaultValue d.ty,?_,default_rep sc⟩
    change l.get? (privateName p.name) = _
    rw [Data.private_get,← eqName]
    exact zero_imm nd mem
  · intro d m
    obtain ⟨p,_,_,sc⟩ := rightMem (corresponding ing) m
    exact ⟨_,zero_imm nd m,fit_of_rep sc (default_rep sc)⟩
  · intro n er ty h
    change l.locals.get? n = _ at h
    have mem : n ∈ l.locals := by
      rw [Std.HashMap.mem_iff_isSome_getElem?,← Std.HashMap.get?_eq_getElem?,h]; rfl
    rw [eq',Std.HashMap.mem_ofList,List.contains_iff_mem] at mem
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp mem
    exact v.clean _ m er ty (Option.some.inj ((look _ m).symm.trans h))

end SteleBridge.Creation
