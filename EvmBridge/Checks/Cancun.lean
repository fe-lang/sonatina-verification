import EvmBridge.Full
import EvmBridge.Checks.Account

/-! A compiled balance update, its value guard and a static balance lookup.
The entry account, original account map, substate and calldata are arbitrary
subject to the bridge relations. -/

namespace EvmBridge.Checks.Account

open Sonatina Ethereum Ethereum.EVM

variable {cd : CallData} {st : Sonatina.Storage} (σ σ₀ : AccountMap)
  (gas : UInt256) (A : Substate) (I : ExecutionEnv)

private theorem mutable (perm : I.perm = true) : LegacyPerm (access true) I :=
  ⟨fun _ _ => perm, fun _ => perm, fun _ h => h, fun _ h => h, fun h => h⟩

/-- Successful credit of the caller's hashed slot and one LOG1 event. -/
theorem compiledCredit (bytes : I.code = codeBytes updateCode) (env : EnvRel cd I) (present : cd.present = true)
    (store : StorageRel I.codeOwner st σ) (perm : I.perm = true)
    (ok : wrap256 cd.callvalue = 0) (enough : 25345 ≤ gas.toNat) :
    ∃ σ' gas' A', Ξ σ σ₀ gas A I =
        .ok (.success (σ', gas', A') ⟨(beBytes 32 (amount cd st)).toArray⟩) ∧
      gas.toNat ≤ gas'.toNat + 25345 ∧ gas'.toNat ≤ gas.toNat ∧
      StorageRel I.codeOwner (Machine.store st (key cd) (amount cd st)) σ' ∧
      Others I.codeOwner σ σ' ∧
      A'.logSeries = A.logSeries ++ #[encodeLog I.codeOwner (event cd st)] := by
  obtain ⟨g, cap, path⟩ := update_endsIn cd st present ok
  obtain ⟨σ', gas', A', done, paid, le, sr, others, logs⟩ :=
    endsIn_to_Ξ_full_of_gas ⟨σ,σ₀,gas,A,I⟩ ⟨update_size,bytes,env⟩ present store (mutable I perm)
      path (cap.trans enough)
  exact ⟨σ', gas', A', done, paid.trans (Nat.add_le_add_left cap _), le, sr, others, logs⟩

theorem compiledRejectValue (bytes : I.code = codeBytes updateCode) (env : EnvRel cd I) (present : cd.present = true)
    (store : StorageRel I.codeOwner st σ) (perm : I.perm = true)
    (bad : wrap256 cd.callvalue ≠ 0) (enough : 25345 ≤ gas.toNat) :
    ∃ gas', Ξ σ σ₀ gas A I = .ok (.revert gas' ⟨#[]⟩) ∧
      gas.toNat ≤ gas'.toNat + 25345 ∧ gas'.toNat ≤ gas.toNat := by
  obtain ⟨g, cap, path⟩ := revert_endsIn cd st present bad
  obtain ⟨gas', done, paid, le⟩ :=
    endsIn_to_Ξ_full_of_gas ⟨σ,σ₀,gas,A,I⟩ ⟨update_size,bytes,env⟩ present store (mutable I perm)
      path (cap.trans enough)
  exact ⟨gas', done, paid.trans (Nat.add_le_add_left cap _), le⟩

/-- The compiled lookup actually runs with write permission disabled. -/
theorem compiledStatic (bytes : I.code = codeBytes readCode) (env : EnvRel cd I) (present : cd.present = true)
    (store : StorageRel I.codeOwner st σ) (enough : 2115 ≤ gas.toNat) :
    ∃ σ' gas' A', Ξ σ σ₀ gas A { I with perm := false } =
        .ok (.success (σ', gas', A') ⟨(beBytes 32 (wrap256 (st (wrap256 cd.caller)))).toArray⟩) ∧
      gas.toNat ≤ gas'.toNat + 2115 ∧ gas'.toNat ≤ gas.toNat ∧
      StorageRel I.codeOwner st σ' ∧ Others I.codeOwner σ σ' ∧ A'.logSeries = A.logSeries := by
  obtain ⟨g, cap, path⟩ := read_endsIn cd st present
  have ro : LegacyPerm (access false) { I with perm := false } :=
    ⟨fun _ h => (nomatch h), fun h => (nomatch h), fun _ h => h, fun _ h => h, fun h => h⟩
  obtain ⟨σ', gas', A', done, paid, le, sr, others, logs⟩ :=
    endsIn_to_Ξ_full_of_gas ⟨σ,σ₀,gas,A,{ I with perm := false }⟩ ⟨read_size,bytes,by
      obtain ⟨h1, h2, h3, h4, h5⟩ := env
      refine ⟨h1, h2, h3, h4, ?_⟩
      cases h5
      constructor <;> assumption⟩ present store ro
      path (cap.trans enough)
  exact ⟨σ', gas', A', done, paid.trans (Nat.add_le_add_left cap _), le, sr, others,
    by simpa [LogsRel] using logs⟩

end EvmBridge.Checks.Account
