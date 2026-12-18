import EvmBridge.Prefix

/-! Exact account-map refinement for arbitrary storage reads and writes. -/

namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

variable {cd : CallData} {code : List Opcode} {P : Access → Prop}
  {m : Machine} {g : Nat} {out : Outcome} {st : Sonatina.Storage}

def ExactMatches (owner : AccountAddress) (σ : AccountMap) (init : LogSeries)
    (available : UInt256) (g : Nat) (out : Outcome) (result : FrameResult) : Prop :=
  match out with
  | .returned data st logs _ _ =>
    ∃ σ' gas' A', result = .ok (.success (σ', gas', A') ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat ∧
      ExactStorage owner σ st σ' ∧ LogsRel owner init logs A'
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat

/-- Use `ExactStorage.entry` at frame entry. `ExactStorage.unique` identifies
the returned account map with any map implementing the same slot updates,
including deletion of zero and preservation of untouched explicit zeros. -/
theorem endsIn_to_Ξ_exact (x : OracleEntry) (load : x.Loaded cd code)
    (present : cd.present = true)
    (store : ExactStorage x.I.codeOwner x.σ st x.σ) (perm : LegacyPerm P x.I)
    (path : Machine.EndsIn cd code P ⟨0, [], World.entry st⟩ g out) :
    (x.gas.toNat < g ∧ x.result = .error .OutOfGass) ∨
    ExactMatches x.I.codeOwner x.σ x.A.logSeries x.gas g out x.result := by
  obtain ⟨len,bytes,env⟩ := load
  have tail := env.2.2.2.2.tail
  rcases endsIn_to_Ξ_full (cd := cd) (tr := fun _ => 0) (view := .slots) x
    ⟨len,by rw [tail]; exact bytes,by rw [tail]; exact env⟩
    ⟨present,perm.2.2,store⟩ perm.perm path with low | ⟨last,bound,le,final,done⟩
  · exact .inl low
  right
  cases out with
  | returned => exact ⟨_,_,_,done,bound,le,final.1.2.2,final.2⟩
  | reverted => exact ⟨_,done,bound,le⟩

end EvmBridge
