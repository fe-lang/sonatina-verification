import Backend.Evm.Lower.Interface
import Sonatina.Dialects.CallEnv

/-! # Lowering the call environment

The environment must answer each request with the corresponding field of
the executing call. The provider can share its runtime with other slices. -/

set_option autoImplicit false
set_option genInjectivity false

universe u r e

namespace Sonatina.Typed.Lower
open Sequent

/-- EVM reads use byte offsets and return normalized words. -/
def callFields (cd : CallData) : CallEnv.Fields Nat :=
  ⟨wrap256 cd.caller, wrap256 cd.callvalue, wrap256 cd.size, fun i => wrap256 (cd.word i)⟩

variable {Base : Type u} {w : Base} {R : Type r} {E : Type e}

/-- Each read leaves the source state and target world unchanged.
The absence of clean stops is required even for a provider with faults. -/
def compileCallEnv (rt : Runtime (CallEnv.sig w) R E)
    (reads : ∀ (req : Request (CallEnv.sig w) V) {s cd world}, rt.Refines s cd world →
      rt.machine (req,s) = .inr (CallEnv.read (V := V) (callFields cd) req.op req.arg,s))
    (never : ∀ req s e data, rt.machine (req,s) = .inl e → rt.Reverts e data → False) :
    EffectCompiler rt :=
  let field {A : Ty Base} (op : CallEnv w A (.base w)) (h : Nat)
      (code : Closed (h + width A) (h + 1)) (gas : Nat)
      (run : ∀ cd x (s : List Nat), s.length = h →
        Runs code cd (enc A x ++ s) (CallEnv.read (V := V) (callFields cd) op x :: s) gas) :
      EffectCode rt op h :=
    ⟨.returning code (some gas) (by
      intro cd x s y t world _ actual ref
      rw [reads _ ref] at actual
      cases actual
      exact ⟨world, ref, rt.refl, fun l hs => Runs.withWorld (run cd x l hs) world⟩)
      (fun x => never ⟨op,x⟩)⟩
  fun op h =>
    match op with
    | .caller => some (field .caller h (.plain .caller) 2 (by
        rintro cd _ s rfl
        exact Runs.plain .caller (h := s.length) rfl rfl rfl))
    | .callvalue => some (field .callvalue h (.plain .callvalue) 2 (by
        rintro cd _ s rfl
        exact Runs.plain .callvalue (h := s.length) rfl rfl rfl))
    | .calldatasize => some (field .calldatasize h (.plain .calldatasize) 2 (by
        rintro cd _ s rfl
        exact Runs.plain .calldatasize (h := s.length) rfl rfl rfl))
    | .calldataload => some (field .calldataload h .calldataload 3
        (fun _ x _ hs => Runs.calldataload (x := x) hs))

end Sonatina.Typed.Lower
