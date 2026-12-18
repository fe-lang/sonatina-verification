import EvmBridge.Bridge
import EvmBridge.FullStep
import EvmBridge.FullRun

/-! A fresh execution frame with arbitrary code suffix, persistent and transient
maps. The strong account observation includes absent owners. A weaker word-only
view remains available when auxiliary state is never consulted. -/
namespace EvmBridge
open Sonatina Ethereum Ethereum.EVM

def FullMatches (owner : AccountAddress) (σ : AccountMap) (init : LogSeries)
    (available : UInt256) (g : Nat) (out : Outcome) (result : FrameResult) : Prop :=
  match out with
  | .returned data st logs _ =>
    ∃ σ' gas' A', result = .ok (.success (σ', gas', A') ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat ∧
      StorageRel owner st σ' ∧ Others owner σ σ' ∧ LogsRel owner init logs A'
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat

def ImageMatches (owner : AccountAddress) (σ : AccountMap) (present : Bool) (init : LogSeries)
    (available : UInt256) (g : Nat) (out : Outcome) (result : FrameResult) : Prop :=
  match out with
  | .returned data st logs tr =>
    ∃ σ' gas' A', result = .ok (.success (σ', gas', A') ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat ∧
      ExactAccount owner σ present st tr σ' ∧ LogsRel owner init logs A'
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat

variable {cd : CallData} {code : List Opcode} {P : Access → Prop} {view : Observation}
  {st tr : Sonatina.Storage} {g : Nat} {out : Outcome}

theorem frame_entry (σ σ₀ : AccountMap) (gas : UInt256) (A : Substate) (I : ExecutionEnv)
    (bytes : I.code = image code cd.codeTail)
    (env : EnvRel cd I cd.codeTail) (rel : AccountRel view cd P σ I.codeOwner st tr σ)
    (perm : PermRel P I) :
    FullStateRel cd code P σ A.logSeries ⟨0, [], { World.entry st with transient := tr }⟩
      (fresh σ σ₀ gas A I) view := by
  refine ⟨⟨⟨Nat.zero_le _, (fun _ h => nomatch h), fun _ _ => rfl⟩, bytes, ?_, rfl, ?_, rfl⟩,
      env, perm, rel, show LogsRel I.codeOwner A.logSeries [] A from by simp [LogsRel]⟩
  · change _ = UInt256.ofNat (offset code 0)
    rw [offset_zero]
    rfl
  · intro i
    change (#[] : Array UInt8)[i]?.getD 0 = 0
    simp

/-- Every confined terminating computation refines a fresh Cancun frame.
Storage tariffs are upper bounds, including access warming and the stipend. -/
theorem endsIn_to_Ξ_full (σ σ₀ : AccountMap) (gas : UInt256) (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = image code cd.codeTail)
    (env : EnvRel cd I cd.codeTail) (rel : AccountRel view cd P σ I.codeOwner st tr σ)
    (perm : PermRel P I)
    (path : Machine.EndsIn cd code P ⟨0, [], { World.entry st with transient := tr }⟩ g out) :
    (gas.toNat < g ∧ Ξ σ σ₀ gas A I = .error .OutOfGass) ∨
    ∃ last : State, gas.toNat ≤ last.machineState.gasAvailable.toNat + g ∧
      last.machineState.gasAvailable.toNat ≤ gas.toNat ∧
      FinalWorld view cd P I.codeOwner σ A.logSeries out last ∧
      Ξ σ σ₀ gas A I = .ok (match out with
        | .returned data _ _ _ => .success
            (last.accountMap,last.machineState.gasAvailable.toUInt256,last.substate) ⟨data.toArray⟩
        | .reverted data => .revert last.machineState.gasAvailable.toUInt256 ⟨data.toArray⟩) := by
  have run := endsIn_sim_full (fun {_ _ _} => step_sim_full len)
    (frame_entry σ σ₀ gas A I bytes env rel perm) path (fuel := gas.toNat + 1) (Nat.lt_succ_self _)
  unfold runImage at run
  rw [← bytes] at run
  unfold fresh at run
  rw [Ξ.eq_1]
  rcases run with ⟨low, oog⟩ | ⟨last, bound, le, final, done⟩
  · rw [oog]; exact .inl ⟨low,rfl⟩
  · rw [done]
    refine .inr ⟨last,bound,le,final,?_⟩
    cases out <;> rfl

theorem endsIn_to_Ξ_image (σ σ₀ : AccountMap) (gas : UInt256) (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = image code cd.codeTail)
    (env : EnvRel cd I cd.codeTail) (store : ExactAccount I.codeOwner σ cd.present st tr σ)
    (balance : BalanceRel cd I.codeOwner σ) (perm : PermRel P I)
    (path : Machine.EndsIn cd code P ⟨0, [], { World.entry st with transient := tr }⟩ g out) :
    (gas.toNat < g ∧ Ξ σ σ₀ gas A I = .error .OutOfGass) ∨
    ImageMatches I.codeOwner σ cd.present A.logSeries gas g out (Ξ σ σ₀ gas A I) := by
  rcases endsIn_to_Ξ_full (view := .account) σ σ₀ gas A I len bytes env ⟨store,balance⟩ perm path
    with low | ⟨last,bound,le,final,done⟩
  · exact .inl low
  right
  cases out with
  | returned => exact ⟨_,_,_,done,bound,le,final.1.1,final.2⟩
  | reverted => exact ⟨_,done,bound,le⟩

theorem endsIn_to_Ξ_words (σ σ₀ : AccountMap) (gas : UInt256) (A : Substate) (I : ExecutionEnv)
    (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I) (present : cd.present = true)
    (store : StorageRel I.codeOwner st σ) (perm : LegacyPerm P I)
    (path : Machine.EndsIn cd code P ⟨0, [], World.entry st⟩ g out) :
    (gas.toNat < g ∧ Ξ σ σ₀ gas A I = .error .OutOfGass) ∨
    FullMatches I.codeOwner σ A.logSeries gas g out (Ξ σ σ₀ gas A I) := by
  have tail := env.2.2.2.2.tail
  rcases endsIn_to_Ξ_full (cd := cd) (tr := fun _ => 0) (view := .words) σ σ₀ gas A I len
    (by rw [tail]; exact bytes) (by rw [tail]; exact env)
    ⟨present,perm.2.2,store,fun _ _ => rfl⟩ perm.perm path with low | ⟨last,bound,le,final,done⟩
  · exact .inl low
  right
  cases out with
  | returned => exact ⟨_,_,_,done,bound,le,final.1.2.2.1,final.1.2.2.2,final.2⟩
  | reverted => exact ⟨_,done,bound,le⟩

theorem endsIn_to_Ξ_full_of_gas (σ σ₀ : AccountMap) (gasAvail : UInt256) (A : Substate)
    (I : ExecutionEnv) (len : (encode code).length < wordMod) (bytes : I.code = codeBytes code)
    (env : EnvRel cd I) (present : cd.present = true)
    (store : StorageRel I.codeOwner st σ) (perm : LegacyPerm P I)
    (path : Machine.EndsIn cd code P ⟨0, [], World.entry st⟩ g out)
    (enough : g ≤ gasAvail.toNat) :
    FullMatches I.codeOwner σ A.logSeries gasAvail g out (Ξ σ σ₀ gasAvail A I) :=
  (endsIn_to_Ξ_words σ σ₀ gasAvail A I len bytes env present store perm path).resolve_left
    (fun h => Nat.not_lt_of_ge enough h.1)

end EvmBridge
