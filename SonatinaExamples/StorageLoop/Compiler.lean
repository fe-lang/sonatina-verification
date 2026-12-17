import SonatinaExamples.StorageLoop.Source
import SonatinaExamples.Storage.Compiler

/-! # Lowering a local store and clean rollback

The stop type distinguishes an unowned store from a source REVERT.
Both clients use the same relation between owned cells and EVM storage. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Typed

def runtime : Lower.Runtime L Mem Stop where
  machine := machine
  Refines := Storage.Refines
  Change := Storage.runtime.Change
  Reverts err := err = .inr ()
  Allowed := Storage.runtime.Allowed
  allowedMono := Storage.runtime.allowedMono
  refl := Storage.runtime.refl
  trans := Storage.runtime.trans

def framing : Lower.Framing runtime Bad where
  locality := localMachine
  revertsSafe := by intro err clean; cases clean; exact fun bad => nomatch bad
  Untouched := Storage.framing.Untouched
  restrict := Storage.framing.restrict
  preserves := Storage.framing.preserves
  rejoin := Storage.framing.rejoin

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
  args := .word
  code := predWord
  gas := 9
  sound cd x s hs := by
    change Runs _ cd (x :: s) (prev x :: s) 9
    rw [prevWord]
    exact Runs.predWord (x := x) hs

private def isZero (h : Nat) : Lower.PureCode (L := L) ops .iszero h where
  args := .word
  code := .iszero
  gas := 3
  sound cd x s hs := by
    have eq : Lower.pack Bit (ops .iszero x) = (if wrap256 x = 0 then 1 else 0) := by
      change Lower.pack Bit (if wrap256 x = 0 then .inr () else .inl ()) = _
      by_cases test : wrap256 x = 0
      · rw [if_pos test,if_pos test]; rfl
      · rw [if_neg test,if_neg test]; rfl
    rw [eq]
    intro _ _ _ st p
    exact Runs.iszero (x := x) hs st p

def compilePure : Lower.PureCompiler (L := L) ops
  | _, _, .zero, _ => some ⟨.unit,.push0,2,fun _ _ _ hs => Runs.push0 hs⟩
  | _, _, .one, _ => some ⟨.unit,.push ⟨0, by decide⟩ 1,3,fun _ _ _ hs => Runs.push ⟨0, by decide⟩ 1 hs⟩
  | _, _, .pred, h => some (subOne h)
  | _, _, .iszero, h => some (isZero h)

private theorem storeFault {s : Mem} (k v : Nat) (free : s (wrap256 k) = none) :
    machine (⟨.store,(k,v)⟩,s) = .inl (.inl ()) := by
  change Sum.map Sum.inl id (Heap.storeOut (s (wrap256 k)) _) = _
  rw [free]
  rfl

private def store (h : Nat) : Lower.EffectCode runtime Op.store h :=
  ⟨.pair .word .word, .returning .unit .sstore 22100 (by
    rintro ⟨k,v⟩ sent y sent' st step ref
    change machine (⟨.store,(k,v)⟩,sent) = .inr (y,sent') at step
    by_cases own : sent (wrap256 k) = none
    · rw [storeFault k v own] at step; cases step
    rw [storeStep k v own] at step
    cases step
    refine ⟨Machine.store st k v,Storage.storeRefines ref k v,?_,
      fun _ _ hs => RunsWith.sstore (x := k) (y := v) hs (World.entry st) own⟩
    intro slot free
    have ne : slot ≠ wrap256 k := fun eq => own (eq ▸ free)
    exact ⟨(PMap.set_other sent ne _).trans free,Machine.store_other st ne v⟩) (by
    rintro ⟨k,v⟩ s e stopped clean
    cases clean
    change machine (⟨.store,(k,v)⟩,s) = .inl (.inr ()) at stopped
    by_cases owned : s (wrap256 k) = none
    · rw [storeFault _ _ owned] at stopped; cases stopped
    · rw [storeStep _ _ owned] at stopped; cases stopped)⟩

def compileEffect : Lower.EffectCompiler runtime
  | _, _, .store, h => some (store h)
  | _, _, .revert, _ => some ⟨.unit, .zero⟩

def closed : Lower.Input ([] : Ctx Unit) :=
  ⟨fun _ => ⟨⟩,.skip,0,by
    intro _ _ _ _ _ p
    cases p.skip
    exact .refl _⟩

end Sonatina.Examples.StorageLoop
