import Backend.Evm.Storage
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

private theorem pushWord {h : Nat} {s : List Nat} {cd : CallData} (n : Nat) (hs : s.length = h) :
    Runs (.push (h := h) ⟨31, by decide⟩ n) cd s (wrap256 n :: s) 3 := by
  have same : n % 256 ^ (31 + 1) = wrap256 n :=
    congrArg (n % ·) (show 256 ^ (31 + 1) = wordMod from rfl)
  rw [← same]
  intro _ _ _ st p
  exact Runs.push ⟨31, by decide⟩ n hs st p

/-- Zero and one use compact encodings. Other constants use a full word.
No input slot is allocated for unit. -/
private def constant : (n h : Nat) → Lower.PureCode (L := L) ops (Sym.constant n) h
  | 0, _ => ⟨.push0, 2, fun _ _ _ hs => Runs.push0 hs⟩
  | 1, _ => ⟨.push ⟨0, by decide⟩ 1, 3, fun cd _ s hs => by
      change Runs _ cd s (1 :: s) 3
      exact Runs.push ⟨0, by decide⟩ 1 hs⟩
  | n+2, _ => ⟨.push ⟨31, by decide⟩ (n+2), 3,
      fun _ _ _ hs => pushWord (n+2) hs⟩

def compilePure : Lower.PureCompiler (L := L) ops
  | _, _, .constant n, h => some (constant n h)

private def load (h : Nat) : Lower.EffectCode runtime Req.load h :=
  ⟨.returning .sload (some 2100) (by
    intro cd x sent y sent' w _ step ref
    change machine (⟨Req.load, x⟩, sent) = .inr (y, sent') at step
    rw [loadStep] at step
    cases own : sent (wrap256 x) with
    | none => rw [own] at step; cases step
    | some v =>
      rw [own] at step
      cases step
      refine ⟨w, ref, runtime.refl, ?_⟩
      intro s hs
      change RunsWith _ cd (runtime.Allowed sent) (x :: s) w (wrap256 v :: s) w (some 2100)
      rw [← ref _ _ own]
      exact RunsWith.sload hs w ⟨trivial,fun bad => nomatch own.symm.trans bad⟩)
    (fun _ _ _ _ _ no => no.elim)⟩

private def store (h : Nat) : Lower.EffectCode runtime Req.store h :=
  ⟨.returning .sstore (some 22100) (by
    rintro cd ⟨key, v⟩ sent y sent' w _ step ref
    change machine (⟨Req.store, (key, v)⟩, sent) = .inr (y, sent') at step
    rw [storeStep] at step
    cases own : sent (wrap256 key) with
    | none => rw [own] at step; cases step
    | some _ =>
      rw [own] at step
      cases step
      exact WordStorage.store cd key v True (fun bad => nomatch own.symm.trans bad) ref)
    (fun _ _ _ _ _ no => no.elim)⟩

def compileEffect : Lower.EffectCompiler runtime
  | _, _, .load, h => some (load h)
  | _, _, .store, h => some (store h)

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
