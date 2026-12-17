import SonatinaExamples.StorageLoop.Source
import Backend.Evm.Storage

/-! # Lowering a local store and clean rollback

The stop type distinguishes an unowned store from a source REVERT.
Both clients use the same relation between owned cells and EVM storage. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Typed

def runtime : Lower.Runtime L Mem Stop :=
  WordStorage.runtime evidence False (fun err data => err = .inr () ∧ data = [])

def framing : Lower.Framing runtime Bad :=
  WordStorage.framing localMachine (by
    intro err data clean
    cases clean.1
    exact fun bad => nomatch bad)

private theorem prevWord (x : Nat) :
    prev x = wrap256 (wordMod + wrap256 x - 1) := by
  have bound : wrap256 x < wordMod := Nat.mod_lt _ (by decide : 0 < wordMod)
  unfold prev
  generalize wrap256 x = n at *
  cases n with
  | zero => rfl
  | succ n =>
    have dec := wrap256_pred bound
    rw [wrap256_of_lt bound] at dec
    exact dec.symm

private def subOne (h : Nat) : Lower.PureCode (L := L) ops .pred h where
  code := predWord
  gas := 9
  sound cd x s hs := by
    change Runs _ cd (x :: s) (prev x :: s) 9
    rw [prevWord]
    exact Runs.predWord (x := x) hs

private def isZero (h : Nat) : Lower.PureCode (L := L) ops .iszero h where
  code := .iszero
  gas := 3
  sound cd x s hs := by
    have eq : Lower.enc Bit (ops .iszero x) = [if wrap256 x = 0 then 1 else 0] := by
      change Lower.enc Bit (if wrap256 x = 0 then .inr () else .inl ()) = _
      by_cases test : wrap256 x = 0
      · rw [if_pos test,if_pos test]; rfl
      · rw [if_neg test,if_neg test]; rfl
    rw [eq]
    intro _ _ _ st p
    exact Runs.iszero (x := x) hs st p

def compilePure : Lower.PureCompiler (L := L) ops
  | _, _, .zero, _ => some ⟨.push0,2,fun _ _ _ hs => Runs.push0 hs⟩
  | _, _, .one, _ => some ⟨.push ⟨0, by decide⟩ 1,3,fun _ _ _ hs => Runs.push ⟨0, by decide⟩ 1 hs⟩
  | _, _, .pred, h => some (subOne h)
  | _, _, .iszero, h => some (isZero h)

private def store (h : Nat) : Lower.EffectCode runtime Op.store h :=
  ⟨.returning .sstore (some 22100) (by
    rintro cd ⟨k,v⟩ sent y sent' w ⟨_,owns⟩ step ref
    have own : sent (wrap256 k) ≠ none := fun eq => nomatch owns.cell.symm.trans eq
    change machine (⟨.store,(k,v)⟩,sent) = .inr (y,sent') at step
    rw [storeStep k v own] at step
    cases step
    exact WordStorage.store cd k v False own ref) (by
    rintro ⟨k,v⟩ s e bytes stopped ⟨rfl,rfl⟩
    change machine (⟨.store,(k,v)⟩,s) = .inl (.inr ()) at stopped
    rw [storeResult] at stopped
    cases h : s (wrap256 k) <;> rw [h] at stopped <;> cases stopped)⟩

def compileEffect : Lower.EffectCompiler runtime
  | _, _, .store, h => some (store h)
  | _, _, .revert, _ => some ⟨.emptyRevert (fun _ _ clean => clean.2)⟩

end Sonatina.Examples.StorageLoop
