import Backend.Evm.Storage
import Sonatina.Dialects.KVStorage

/-! # Lowering normalized key/value operations

A successful access requires the normalized slot to be owned. The surrounding
runtime decides whether reads are enabled and distinguishes an ownership
fault from any clean stop. -/

set_option autoImplicit false
namespace Sonatina.Typed.Lower
open Sequent Prelude

universe u p err
variable {B : Type u} {P : Ty B → Ty B → Type p} {E : Type err}
  (k v : B) (fault : Unit → E) (reads : Prop) (clean : E → Bytes → Prop)

abbrev storageRuntime : Runtime ⟨B,P,KVStorage k v⟩ WordStorage.Mem E :=
  WordStorage.runtime ((KVStorage.evidence (V := V) wrap256 wrap256).mapStop fault) reads clean

private theorem notRevert {X : Type} {e : E} {data : Bytes} {out : Unit ⊕ X}
    (distinct : ∀ data, clean (fault ()) data → False)
    (stopped : Sum.map fault id out = .inl e) : clean e data → False := by
  cases out with
  | inr => cases stopped
  | inl => cases stopped; exact distinct data

section Provider

universe w z
variable {m : Container.Machine (Eff B (KVStorage k v) V) WordStorage.Mem E}
    {r : Container.DepPoly.{_,_,w,z} ((Eff B (KVStorage k v) V).runtime WordStorage.Mem E)}
    (ev : Container.Evidence r m)
    (provider : ∀ req, m req = Sum.map fault id
      (KVStorage.machine (V := V) (k := k) (v := v) wrap256 wrap256 req))

include provider in
private def loadCode (distinct : ∀ data, clean (fault ()) data → False) (canRead : reads) (h : Nat) :
    EffectCode ((WordStorage.runtime (L := ⟨B,P,KVStorage k v⟩) ev reads clean).protect 64) .load h :=
  ⟨.returning .sload (some 2100) (by
    rintro cd x sent y sent' w _ step ref
    change m (⟨.load,x⟩,sent) = .inr (y,sent') at step
    rw [provider, KVStorage.loadStep] at step
    cases own : sent (wrap256 x) with
    | none => rw [own] at step; cases step
    | some z =>
      rw [own] at step
      cases step
      refine ⟨w,ref,((WordStorage.runtime (L := ⟨B,P,KVStorage k v⟩) ev reads clean).protect 64).refl,?_⟩
      intro s hs
      change RunsWith _ cd _ (x :: s) w (wrap256 z :: s) w _
      rw [← ref.1 _ _ own]
      exact RunsWith.sload hs w ⟨canRead,fun bad => nomatch own.symm.trans bad⟩)
    (fun _ _ _ _ stopped => notRevert fault clean distinct ((provider _).symm.trans stopped))⟩

include provider in
private def storeCode (distinct : ∀ data, clean (fault ()) data → False) (h : Nat) :
    EffectCode ((WordStorage.runtime (L := ⟨B,P,KVStorage k v⟩) ev reads clean).protect 64) .store h :=
  ⟨.returning .sstore (some 22100) (by
    rintro cd ⟨key,val⟩ sent y sent' w _ step ref
    change m (⟨.store,(key,val)⟩,sent) = .inr (y,sent') at step
    rw [provider, KVStorage.storeStep] at step
    cases own : sent (wrap256 key) with
    | none => rw [own] at step; cases step
    | some _ =>
      rw [own] at step
      cases step
      obtain ⟨dst,valid,present,ch,keep,path⟩ := WordStorage.storeProtected (h := h) cd ref.2 key val reads
        (fun bad => nomatch own.symm.trans bad) ref.1
      exact ⟨dst,⟨valid,present⟩,⟨ch,keep⟩,path⟩)
    (fun _ _ _ _ stopped => notRevert fault clean distinct ((provider _).symm.trans stopped))⟩

/-- Different admission policies can share the same primitive proof.
Ownership follows from success of the normalized provider itself. -/
def compileKVWith [Decidable reads] (noRevert : ∀ data, clean (fault ()) data → False) :
    EffectCompiler ((WordStorage.runtime (L := ⟨B,P,KVStorage k v⟩) ev reads clean).protect 64)
  | _, _, .load, h => if ok : reads then
      some (loadCode (P := P) k v fault reads clean ev provider noRevert ok h) else none
  | _, _, .store, h => some (storeCode (P := P) k v fault reads clean ev provider noRevert h)

end Provider

def compileKVProtected [Decidable reads] (noRevert : ∀ data, clean (fault ()) data → False) :
    EffectCompiler ((storageRuntime (P := P) k v fault reads clean).protect 64) :=
  compileKVWith k v fault reads clean _ (fun _ => rfl) noRevert

def compileKV [Decidable reads] (noRevert : ∀ data, clean (fault ()) data → False) :
    EffectCompiler (storageRuntime (P := P) k v fault reads clean) :=
  EffectCompiler.unprotect (compileKVProtected k v fault reads clean noRevert)

end Sonatina.Typed.Lower
