import Backend.Evm.Storage
import Sonatina.Dialects.KVStorage

/-! # Lowering normalized key/value operations

Every compiled access has a singleton ownership witness. The surrounding
runtime decides whether reads are enabled and distinguishes an ownership
fault from any clean stop. -/

set_option autoImplicit false
set_option genInjectivity false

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

private def loadCode (distinct : ∀ data, clean (fault ()) data → False) (canRead : reads) (h : Nat) :
    EffectCode ((storageRuntime (P := P) k v fault reads clean).protect 64) .load h :=
  ⟨.returning .sload (some 2100) (by
    rintro cd x sent y sent' w ⟨z,owns⟩ step ref
    change Sum.map fault id (KVStorage.machine (V := V) (P := P) (k := k) (v := v)
      wrap256 wrap256 (⟨.load,x⟩,sent)) = .inr (y,sent') at step
    rw [KVStorage.loadStep, owns.cell] at step
    cases step
    refine ⟨w,ref,((storageRuntime (P := P) k v fault reads clean).protect 64).refl,?_⟩
    intro s hs
    change RunsWith _ cd _ (x :: s) w (wrap256 z :: s) w _
    rw [← ref _ _ owns.cell]
    exact RunsWith.sload hs w ⟨canRead,fun bad => nomatch owns.cell.symm.trans bad⟩)
    (fun _ _ _ _ stopped => notRevert fault clean distinct stopped)⟩

private def storeCode (distinct : ∀ data, clean (fault ()) data → False) (h : Nat) :
    EffectCode ((storageRuntime (P := P) k v fault reads clean).protect 64) .store h :=
  ⟨.returning .sstore (some 22100) (by
    rintro cd ⟨key,val⟩ sent y sent' w ⟨_,owns⟩ step ref
    have own : sent (wrap256 key) ≠ none := fun eq => nomatch owns.cell.symm.trans eq
    change Sum.map fault id (KVStorage.machine (V := V) (P := P) (k := k) (v := v)
      wrap256 wrap256 (⟨.store,(key,val)⟩,sent)) = .inr (y,sent') at step
    rw [KVStorage.storeStep, owns.cell] at step
    cases step
    obtain ⟨dst,valid,ch,keep,path⟩ := WordStorage.storeProtected (h := h) cd key val reads own ref
    exact ⟨dst,valid,⟨ch,keep⟩,path⟩)
    (fun _ _ _ _ stopped => notRevert fault clean distinct stopped)⟩

def compileKVProtected [Decidable reads] (noRevert : ∀ data, clean (fault ()) data → False) :
    EffectCompiler ((storageRuntime (P := P) k v fault reads clean).protect 64)
  | _, _, .load, h => if ok : reads then some (loadCode k v fault reads clean noRevert ok h) else none
  | _, _, .store, h => some (storeCode k v fault reads clean noRevert h)

def compileKV [Decidable reads] (noRevert : ∀ data, clean (fault ()) data → False) :
    EffectCompiler (storageRuntime (P := P) k v fault reads clean) :=
  EffectCompiler.unprotect (compileKVProtected k v fault reads clean noRevert)

end Sonatina.Typed.Lower
