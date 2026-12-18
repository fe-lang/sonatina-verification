import Backend.Reg.Pure

/-! # Owned register-machine cells and clean aborts

The tagged machine uses exact natural-number addresses and values. The
runtime relates only owned slots to the total target store. -/

set_option autoImplicit false
namespace Sonatina.Reg
open Prelude Sequent Backend

universe u v p₁ p₂ e₁ e₂ r err h z b

variable {S : Type u} {V : S → Type v}
  {P₁ : Ty S → Ty S → Type p₁} {P₂ : Ty S → Ty S → Type p₂}
  {E₁ : Ty S → Ty S → Type e₁} {E₂ : Ty S → Ty S → Type e₂}
  {R : Type r} {E : Type err} {enc : Encoding V} {lib : Library}

def EffectCompiler.sum (rt : Runtime regMachine (Sig.sum P₁ E₁ P₂ E₂) V R E)
    (left : EffectCompiler enc (rt.restrict (P₁ := P₁) (E₁ := E₁) Sum.inl) lib)
    (right : EffectCompiler enc (rt.restrict (P₁ := P₂) (E₁ := E₂) Sum.inr) lib) :
    EffectCompiler enc rt lib
  | _, _, .inl op => (left op).map fun p => ⟨p.instr,p.sound,p.abort⟩
  | _, _, .inr op => (right op).map fun p => ⟨p.instr,p.sound,p.abort⟩

/-- A zero response cannot resume. Every clean stop has the same target code. -/
def compileAbort (rt : Runtime regMachine ⟨S,P₁,Abort⟩ V R E)
    (code : Nat) (exactCode : ∀ e n, rt.Reverts e n → n = code) :
    EffectCompiler enc rt lib
  | _, _, .revert => some ⟨.abort code, (by
      intro _ _ _ y
      exact PEmpty.elim y), (by
      intro _ _ _ e n _ _ _ clean _
      cases exactCode e n clean
      exact ⟨1,.abort⟩)⟩

namespace Cells

def Refines (s : Mem) (w : World) : Prop := ∀ i x, s i = some x → w i = x

def Allows (s : Mem) : Access → Prop
  | .load k | .store k => s k ≠ none

variable {L : Sig} {carrier : L.Base → Type v}
    {m : Container.Machine (Eff L.Base L.Eff carrier) Mem E}
    {specification : Container.DepPoly.{_,_,h,z} ((Eff L.Base L.Eff carrier).runtime Mem E)}

def runtime (ev : Container.Evidence specification m) (clean : E → Nat → Prop) :
    Runtime regMachine L carrier Mem E where
  machine := m
  spec := specification
  ev := ev
  Reverts := clean
  Refines s _ w := Refines s w
  Change s t a b := ∀ k, s k = none → t k = none ∧ b k = a k
  Allowed := Allows
  allowedMono ch i own := by
    cases i <;> exact fun free => own (ch _ free).1
  refl _ free := ⟨free,rfl⟩
  trans h g k free :=
    let x := h k free
    let y := g k x.1
    ⟨y.1,y.2.trans x.2⟩

def framing {ev : Container.Evidence specification m} {clean : E → Nat → Prop}
    {bad : E → Type b} (loc : m.Local bad) (safe : ∀ e n, clean e n → bad e → False) :
    Framing (runtime (L := L) ev clean) bad where
  revertsSafe := safe
  locality := loc
  restrict := by
    intro s f t cd w split whole k v own
    have free := PMap.frameFree (split k) (fun empty => nomatch own.symm.trans empty)
    exact whole k v ((Heap.frameCell (PRSA.comm split) free).trans own)
  rejoin := by
    intro s s' f t t' cd w w' split split' whole fresh ch k v own
    cases hf : f k with
    | none => exact fresh k v ((Heap.frameCell (PRSA.comm split') hf).symm.trans own)
    | some _ =>
      have free := PMap.frameFree ((PRSA.comm split) k) (fun e => nomatch hf.symm.trans e)
      have kept := ch k free
      exact kept.2.trans (whole k v ((Heap.keptCell split split' free kept.1).symm.trans own))

private theorem update {s : Mem} {w : World} (ref : Refines s w) (k x : Nat) :
    Refines (s.set k x) (write w k x) := by
  intro i v own
  unfold write
  by_cases hit : i = k
  · subst i
    rw [PMap.set_same] at own
    cases own
    exact if_pos rfl
  · rw [PMap.set_other _ hit] at own
    exact (if_neg hit).trans (ref i v own)

private theorem noClean {X : Type} {fault : Unit → E} {clean : E → Nat → Prop}
    {e : E} {n : Nat} {out : Unit ⊕ X} (distinct : ∀ n, clean (fault ()) n → False)
    (stop : Sum.map fault id out = .inl e) : clean e n → False := by
  cases out with
  | inr => cases stop
  | inl _ => cases stop; exact distinct n

abbrev KV (P : Ty Kind → Ty Kind → Type p₁) : Sig := ⟨Kind,P,KVStorage Kind.nat .nat⟩

/-- Both singleton-footprint and exact provider contracts compile with
the same instructions. A successful provider step implies ownership. -/
def compileKV {P : Ty Kind → Ty Kind → Type p₁}
    {m : Container.Machine (Eff (KV P).Base (KV P).Eff Value) Mem E}
    {r : Container.DepPoly.{_,_,h,z} ((Eff (KV P).Base (KV P).Eff Value).runtime Mem E)}
    (ev : Container.Evidence r m) (clean : E → Nat → Prop) (fault : Unit → E)
    (provider : ∀ req, m req = Sum.map fault id
      (KVStorage.machine (V := Value) (k := .nat) (v := .nat) id id req))
    (distinct : ∀ n, clean (fault ()) n → False) :
    EffectCompiler tags (runtime (L := KV P) ev clean) lib
  | _, _, .load => some ⟨.load, (by
      intro cd k sent y t w pre h ref
      change m (⟨.load,k⟩,sent) = .inr (y,t) at h
      rw [provider, KVStorage.loadStep] at h
      cases own : sent (id k) with
      | none => rw [own] at h; cases h
      | some x =>
        rw [own] at h
        cases h
        refine ⟨1,w,ref,(runtime (L := KV P) ev clean).refl,?_⟩
        change Invoke _ _ _ (.nat k) w 1 (.ret 0 (.nat x) w)
        rw [← ref _ _ own]
        exact .load (fun free => nomatch own.symm.trans free)), (by
      intro _ _ _ _ _ _ _ stop revert
      exact False.elim (noClean distinct ((provider _).symm.trans stop) revert))⟩
  | _, _, .store => some ⟨.store, (by
      rintro cd ⟨k,v⟩ sent y t w pre h ref
      change m (⟨.store,(k,v)⟩,sent) = .inr (y,t) at h
      rw [provider, KVStorage.storeStep] at h
      cases own : sent (id k) with
      | none => rw [own] at h; cases h
      | some x =>
        rw [own] at h
        cases h
        refine ⟨1,write w k v,update ref k v,?_,.store (fun free => nomatch own.symm.trans free)⟩
        intro j free
        have ne : j ≠ k := by intro eq; subst j; exact nomatch own.symm.trans free
        exact ⟨(PMap.set_other sent ne _).trans free,if_neg ne⟩), (by
      intro _ _ _ _ _ _ _ stop revert
      exact False.elim (noClean distinct ((provider _).symm.trans stop) revert))⟩

def clean (e : Stop) (code : Nat) : Prop := e = .inr () ∧ code = 1

abbrev provider := runtime evidence clean

def law : Framing provider Bad :=
  framing localMachine (by rintro _ _ ⟨rfl,_⟩ h; exact Empty.elim h)

def compileEffects : EffectCompiler tags provider lib :=
  EffectCompiler.sum provider
    (compileKV (P := Scalar) (m := (KVStorage.machine id id).mapStop Sum.inl)
      ((KVStorage.evidence (V := Value) (k := .nat) (v := .nat) id id).mapStop Sum.inl)
      clean Sum.inl (fun _ => rfl) (fun _ h => nomatch h.1))
    (compileAbort (provider.restrict (P₁ := fun _ _ => Empty) (E₁ := Abort) Sum.inr) 1 (fun _ _ h => h.2))

def compilePure : PureCompiler (L := Lang) tags ops :=
  PureCompiler.sum (E₁ := KVStorage Kind.nat .nat) (E₂ := Abort)
    compileScalar (fun op => nomatch op)

end Cells
end Sonatina.Reg
