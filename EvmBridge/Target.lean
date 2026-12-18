import EvmBridge.Full
import Backend.Evm.Lower.Interface

/-! # Forward refinement of a fresh Cancun execution frame -/

set_option autoImplicit false
set_option genInjectivity false

namespace EvmBridge
open Sonatina Sonatina.Typed.Lower Ethereum Ethereum.EVM

/-- The entry state must have fresh memory and no local logs. Storage,
call data and the permissions of the executing account satisfy the same
relations as the single-frame refinement theorem. -/
noncomputable def cancunBridge : Backend.TargetBridge evmMachine where
  OracleEnv := ExecutionEnv
  OracleState := AccountMap × AccountMap × UInt256 × Substate
  OracleOut := FrameResult
  SideCond cd code allowed w I f :=
    w = World.entry w.storage ∧ (encode code).length < wordMod ∧ I.code = codeBytes code ∧
    EnvRel cd I ∧ cd.present = true ∧ StorageRel I.codeOwner w.storage f.1 ∧ LegacyPerm allowed I
  Matches I f g out result :=
    let gas := f.2.2.1
    (gas.toNat < g ∧ result = .error .OutOfGass) ∨
    FullMatches I.codeOwner f.1 f.2.2.2.logSeries gas g out result
  oracle I f := Ξ f.1 f.2.1 f.2.2.1 f.2.2.2 I
  refine := by
    rintro cd code allowed w I ⟨σ,σ₀,gas,A⟩ g out ⟨entry,len,bytes,env,present,storage,perm⟩ path
    rw [entry] at path
    exact endsIn_to_Ξ_words σ σ₀ gas A I len bytes env present storage perm path

end EvmBridge
