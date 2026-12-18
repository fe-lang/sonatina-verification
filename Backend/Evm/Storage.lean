import Backend.Evm.Lower.Interface
import Sonatina.Resources.HeapMachine

/-! # Owned EVM storage

A source heap describes the slots available to the computation. The relation
compares represented cells as EVM words. A store preserves every other raw
slot, even when its value is not a word. The provider supplies the admission
and any clean stops. -/

set_option autoImplicit false
namespace Sonatina.Typed.WordStorage
open Prelude Sonatina.Sequent

universe u p e err w z b

abbrev Mem := Heap Nat Nat

def Refines (s : Mem) (st : Storage) : Prop :=
  ∀ a v, s a = some v → wrap256 (st a) = wrap256 v

/-- An instruction may read only when the provider supports reads. -/
def permits (reads : Prop) (owned : Nat → Prop) : Access → Prop
  | .sload q => reads ∧ owned q
  | .sstore q => owned q
  | .tload _ | .tstore _ | .selfbalance | .external _ | .query | .log => False

variable {L : Sig.{u,p,e}} {E : Type err}
    {m : Container.Machine (Eff L.Base L.Eff Lower.V) Mem E}
    {r : Container.DepPoly.{_,_,w,z} ((Eff L.Base L.Eff Lower.V).runtime Mem E)}

def runtime (ev : Container.Evidence r m) (reads : Prop) (clean : E → Bytes → Prop) :
    Lower.Runtime L Mem E where
  machine := m
  spec := r
  ev := ev
  Reverts := clean
  Refines s cd w := Refines s w.storage ∧ w.present cd = true
  Change s t a b := ∀ slot, s slot = none → t slot = none ∧ b.storage slot = a.storage slot
  Allowed s := permits reads fun q => s q ≠ none
  allowedMono change access owned := by
    cases access with
    | sload q => exact ⟨owned.1,fun free => owned.2 (change q free).1⟩
    | sstore q => exact fun free => owned (change q free).1
    | tload | tstore | selfbalance | external | query | log => exact owned
  refl _ h := ⟨h, rfl⟩
  trans ab bc slot h :=
    let x := ab slot h
    let y := bc slot x.1
    ⟨y.1, y.2.trans x.2⟩

theorem permitsFrame {sent frame whole : Mem} {reads : Prop} (σ : PRSA.Sep sent frame whole)
    (access : Access) (owns : permits reads (fun q => sent q ≠ none) access) :
    permits reads (fun q => sent q ≠ none ∧ frame q = none) access := by
  cases access with
  | sload q => exact ⟨owns.1, owns.2, PMap.frameFree (σ q) owns.2⟩
  | sstore q => exact ⟨owns, PMap.frameFree (σ q) owns⟩
  | tload | tstore | selfbalance | external | query | log => exact owns

def framing {ev : Container.Evidence r m} {reads : Prop} {clean : E → Bytes → Prop}
    {Bad : E → Type b} (loc : m.Local Bad)
    (safe : ∀ e data, clean e data → Bad e → False) :
    Lower.Framing (runtime ev reads clean) Bad where
  revertsSafe := safe
  locality := loc
  restrict := by
    intro s f t cd st split whole
    refine ⟨?_,whole.2⟩
    intro slot v own
    have free := PMap.frameFree (split slot) (fun empty => nomatch own.symm.trans empty)
    exact whole.1 slot v ((Heap.frameCell (PRSA.comm split) free).trans own)
  rejoin := by
    intro s s' f t t' cd st st' split split' whole sent' changed
    refine ⟨?_,sent'.2⟩
    intro slot v own
    cases hf : f slot with
    | none =>
      exact sent'.1 slot v ((Heap.frameCell (PRSA.comm split') hf).symm.trans own)
    | some _ =>
      have free := PMap.frameFree ((PRSA.comm split) slot) (fun e => nomatch hf.symm.trans e)
      have kept := changed slot free
      have same := Heap.keptCell split split' free kept.1
      exact (congrArg wrap256 kept.2).trans (whole.1 slot v (same.symm.trans own))

theorem storeRefines {sent : Mem} {st : Storage} (ref : Refines sent st) (key v : Nat) :
    Refines (sent.set (wrap256 key) (wrap256 v)) (Machine.store st key v) := by
  intro slot word own
  by_cases hit : slot = wrap256 key
  · subst slot
    rw [PMap.set_same] at own
    cases own
    rw [Machine.store_same]
  · rw [PMap.set_other _ hit] at own
    rw [Machine.store_other _ hit]
    exact ref slot word own

/-- Primitive step shared by arbitrary providers that write a single normalized cell. -/
theorem storeProtected (cd : CallData) {w : World} (present : w.present cd = true) (key v : Nat) {sent : Mem} {h : Nat}
    (reads : Prop) (own : sent (wrap256 key) ≠ none) (ref : Refines sent w.storage) :
    ∃ w' : World, Refines (sent.set (wrap256 key) (wrap256 v)) w'.storage ∧
      w'.present cd = true ∧
      (∀ q, sent q = none → sent.set (wrap256 key) (wrap256 v) q = none ∧ w'.storage q = w.storage q) ∧
      (∀ j, 64 ≤ j → w'.memory j = w.memory j) ∧
      ∀ (s : List Nat), s.length = h →
        RunsWith (.sstore (h := h)) cd (permits reads fun q => sent q ≠ none)
          (key :: v :: s) w s w' (some 22100) := by
  refine ⟨{w with storage := Machine.store w.storage key v}, storeRefines ref key v, present, ?_, fun _ _ => rfl,
    fun _ hs => RunsWith.sstorePresent hs w present own⟩
  intro slot free
  have ne : slot ≠ wrap256 key := fun e => own (e ▸ free)
  exact ⟨(PMap.set_other sent ne _).trans free, Machine.store_other w.storage ne v⟩

theorem store (cd : CallData) {w : World} (present : w.present cd = true) (key v : Nat) {sent : Mem} {h : Nat}
    (reads : Prop) (own : sent (wrap256 key) ≠ none) (ref : Refines sent w.storage) :
    ∃ w' : World, Refines (sent.set (wrap256 key) (wrap256 v)) w'.storage ∧
      w'.present cd = true ∧
      (∀ q, sent q = none → sent.set (wrap256 key) (wrap256 v) q = none ∧ w'.storage q = w.storage q) ∧
      ∀ (s : List Nat), s.length = h →
        RunsWith (.sstore (h := h)) cd (permits reads fun q => sent q ≠ none)
          (key :: v :: s) w s w' (some 22100) := by
  obtain ⟨w', valid, still, change, _, path⟩ := storeProtected (h := h) cd present key v reads own ref
  exact ⟨w', valid, still, change, path⟩

theorem spillSafe {ev : Container.Evidence r m} {reads : Prop} {clean : E → Bytes → Prop} :
    Lower.SpillSafe (runtime ev reads clean) 64 where
  preserve := by
    intro s cd w t ref stable _
    have eq := congrArg World.storage stable
    change t.storage = w.storage at eq
    have hp := congrArg (fun u : World => u.present cd) stable
    exact ⟨⟨by change Refines s t.storage; rw [eq]; exact ref.1,hp.trans ref.2⟩,
      fun q h => ⟨h,congrFun eq q⟩⟩

end Sonatina.Typed.WordStorage
