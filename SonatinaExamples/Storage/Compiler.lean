import Backend.Evm.Dialects.KVStorage
import Backend.Evm.Dialects.WordArith
import SonatinaExamples.Storage.Source

/-!
# From owned words to EVM storage

The resource machine stops on unowned requests. A successful instruction
uses the same normalized key on the heap and in EVM storage. The compiler
preserves the raw contents of all locations outside the sent heap, even
those outside the caller's frame.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Storage

open Prelude Sonatina.Binding Sonatina.Sequent Sonatina.Typed

open WordStorage (Refines)

def runtime : Lower.Runtime L Mem Unit :=
  WordStorage.runtime callEvidence True (fun _ _ => False)

def framing : Lower.Framing runtime (fun _ => Unit) :=
  WordStorage.framing machineLocal (fun _ _ bad => bad.elim)

def compilePure : Lower.PureCompiler (L := L) ops :=
  fun op h => (Lower.compileWord () op h).map fun p => ⟨p.code, p.gas, p.sound⟩

def compileEffect : Lower.EffectCompiler runtime :=
  Lower.EffectCompiler.unprotect (Lower.compileKVWith () () id True (fun _ _ => False)
    callEvidence (fun req => by change machine req = Sum.map id id (machine req); cases machine req <;> rfl) (fun _ h => h.elim))

/-! ## Calldata at offsets 0, 32 and 64 -/

private def empty : {Γ : Ctx Unit} → Thin Γ [] → Lower.Input Γ
  | _, .nil => .empty

/-- Build the tail first. Keeping this position loads its word on top
of the suffix. Skipping the position emits no instructions. -/
private def slot {Ω : Ctx Unit} (offset : Fin 256)
    (next : ∀ {Γ : Ctx Unit}, Thin Γ Ω → Lower.Input Γ) :
    {Γ : Ctx Unit} → Thin Γ (T :: Ω) → Lower.Input Γ
  | _, .skip t => next t
  | _, .keep t =>
    let rest := next t
    let push := if offset.val = 0 then Fragment.push0 else Fragment.push ⟨0, by decide⟩ offset.val
    ⟨fun cd => (wrap256 (cd.word offset.val), rest.read cd),
      rest.code.before (push.before .calldataload),
      rest.gas + ((if offset.val = 0 then 2 else 3) + 3), fun cd => by
        have hs := Lower.stack_length (rest.read cd)
        apply Runs.then (rest.sound cd)
        have start : Runs push cd (Lower.stack (rest.read cd))
            (offset.val :: Lower.stack (rest.read cd)) (if offset.val = 0 then 2 else 3) := by
          unfold push
          by_cases eq : offset.val = 0
          · rw [if_pos eq, if_pos eq, eq]
            exact Runs.push0 hs
          · rw [if_neg eq, if_neg eq]
            have fits : offset.val < 256 ^ (0+1) := offset.isLt
            intro st placed
            have reached := Runs.push (cd := cd) ⟨0, by decide⟩ offset.val hs st placed
            rw [immediate_exact (w := ⟨0, by decide⟩) fits] at reached
            exact reached
        intro _ _ _ st p
        exact Runs.then start (Runs.calldataload hs) st p⟩

/-- Compile exactly the calldata positions retained by the term. -/
def loader (d : Term) : Lower.Input d.supp :=
  slot ⟨0, by decide⟩ (slot ⟨32, by decide⟩ (slot ⟨64, by decide⟩ empty)) d.thin

theorem loader_read (d : Term) (cd : CallData) :
    (loader d).read cd = d.thin.select (inputs cd) := by
  cases d with
  | mk _ t _ =>
    cases t <;> rename_i t <;> cases t <;> rename_i t <;> cases t <;> rename_i t <;> cases t <;> rfl

/-- Tie the selected operands to their original calldata positions. -/
def selectedInput (d : Term) : Lower.Input d.supp where
  read cd := d.thin.select (inputs cd)
  code := (loader d).code
  gas := (loader d).gas
  sound cd := by rw [← loader_read]; exact (loader d).sound cd

end Sonatina.Examples.Storage
