import SonatinaExamples.StorageLoop.Source
import Backend.Evm.Dialects.Compose
import Backend.Evm.Dialects.WordArith
import Backend.Evm.Dialects.KVStorage
import Backend.Evm.Dialects.Abort

/-! # Lowering a local store and clean rollback

The stop type distinguishes an unowned store from a source REVERT.
Both clients use the same relation between owned cells and EVM storage. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Typed

private def clean (err : Stop) (data : Bytes) := err = .inr () ∧ data = []

def runtime : Lower.Runtime L Mem Stop :=
  WordStorage.runtime evidence False clean

def framing : Lower.Framing runtime Bad :=
  WordStorage.framing localMachine (by
    intro err data clean
    cases clean.1
    exact fun bad => nomatch bad)

def compilePure : Lower.PureCompiler (L := L) ops :=
  Lower.PureCompiler.sum (E₁ := (WordArith.sig ()).Eff) (E₂ := Abort)
    (P₂ := (Abort.sig Unit).Pure) (g := fun op => Empty.elim op)
    (Lower.compileWord ()) (fun op => nomatch op)

def compileEffect : Lower.EffectCompiler runtime :=
  Lower.EffectCompiler.sum runtime
    (Lower.compileKV () () (Sum.inl : Unit → Stop) False clean (fun _ h => nomatch h.1))
    (Lower.compileAbort _ (by intro e data h; exact h.2))

end Sonatina.Examples.StorageLoop
