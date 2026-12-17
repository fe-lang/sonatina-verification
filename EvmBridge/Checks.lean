import EvmBridge
import EvmBridge.Checks.Fixture
import EvmBridge.Checks.Cancun
import EvmBridge.Checks.Calls

/-! The compiler supplies the confined path. The deterministic local gas
calculation sharpens its static bound for each arm. -/

namespace EvmBridge.Checks

open Sonatina Ethereum Ethereum.EVM

def cost (flag : Bool) : Nat := if flag then 56 else 45

private theorem exactPath (flag : Bool) :
    Machine.EndsIn (CallData.ofWords 0 0 []) (code flag) (fun _ => False)
      ⟨0, [], World.entry (fun _ => 0)⟩ (cost flag)
      (if flag then .returned (beBytes 32 1) (fun _ => 0) [] else .reverted []) := by
  obtain ⟨g, _, path⟩ := fixture_endsIn flag (CallData.ofWords 0 0 []) (fun _ => 0)
  have eq : g = cost flag := by
    have price : (Machine.run (CallData.ofWords 0 0 []) (code flag) 20
        ⟨0, [], World.entry (fun _ => 0)⟩).map Prod.fst = some (cost flag) := by
      cases flag <;> decide +kernel
    obtain ⟨⟨_, _⟩, result, eq⟩ := Option.map_eq_some_iff.mp price
    exact (path.toEnds.det (Machine.run_sound _ _ _ _ result)).1.trans eq
  exact eq ▸ path

variable (σ σ₀ : AccountMap) (gas : UInt256) (A : Substate) (I : ExecutionEnv)

/-- The fall-through path reloads slot 64 and returns one 32-byte word. -/
theorem compiledReturn (bytes : I.code = codeBytes (code true)) (enough : 56 ≤ gas.toNat) :
    ∃ σ' gas' A', Ξ σ σ₀ gas A I = .ok (.success (σ', gas', A') ⟨(beBytes 32 1).toArray⟩) ∧
      gas'.toNat + 56 = gas.toNat :=
  endsIn_to_Ξ_of_gas σ σ₀ gas A I (fixture_core true) (fixture_size true) bytes
    (exactPath true) enough

/-- The taken edge jumps to the REVERT block at byte 21. -/
theorem compiledRevert (bytes : I.code = codeBytes (code false)) (enough : 45 ≤ gas.toNat) :
    ∃ gas', Ξ σ σ₀ gas A I = .ok (.revert gas' ⟨#[]⟩) ∧ gas'.toNat + 45 = gas.toNat :=
  endsIn_to_Ξ_of_gas σ σ₀ gas A I (fixture_core false) (fixture_size false) bytes
    (exactPath false) enough

theorem compiledBudget (flag : Bool) (bytes : I.code = codeBytes (code flag)) :
    Ξ σ σ₀ gas A I = .error .OutOfGass ↔ gas.toNat < cost flag :=
  endsIn_outOfGas_iff σ σ₀ gas A I (fixture_core flag) (fixture_size flag) bytes (exactPath flag)

end EvmBridge.Checks
