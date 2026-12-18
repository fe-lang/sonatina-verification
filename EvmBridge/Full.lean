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
  | .returned data st logs _ _ =>
    ∃ σ' gas' A', result = .ok (.success (σ', gas', A') ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat ∧
      StorageRel owner st σ' ∧ Others owner σ σ' ∧ LogsRel owner init logs A'
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat

def ImageMatches (owner : AccountAddress) (σ : AccountMap) (present : Bool) (init : LogSeries)
    (available : UInt256) (g : Nat) (out : Outcome) (result : FrameResult) : Prop :=
  match out with
  | .returned data st logs tr _ =>
    ∃ σ' gas' A', result = .ok (.success (σ', gas', A') ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat ∧
      ExactAccount owner σ present st tr σ' ∧ LogsRel owner init logs A'
  | .reverted data =>
    ∃ gas', result = .ok (.revert gas' ⟨data.toArray⟩) ∧
      available.toNat ≤ gas'.toNat + g ∧ gas'.toNat ≤ available.toNat

variable {cd : CallData} {code : List Opcode} {P : Access → Prop} {view : Observation}
  {st tr : Sonatina.Storage} {g : Nat} {out : Outcome}

theorem frame_entry (x : OracleEntry) (load : x.Loaded cd code cd.codeTail)
    (rel : AccountRel view cd P x.σ x.I.codeOwner st tr x.σ)
    (perm : PermRel P x.I) :
    FullStateRel cd code P x.σ x.A.logSeries ⟨0, [], { World.entry st with transient := tr }⟩
      (fresh x.σ x.σ₀ x.gas x.A x.I) view := by
  obtain ⟨len,bytes,env⟩ := load
  refine ⟨⟨⟨Nat.zero_le _, (fun _ h => nomatch h), fun _ _ => rfl⟩, bytes, ?_, rfl, ?_, rfl⟩,
      env, perm, rel, show LogsRel x.I.codeOwner x.A.logSeries [] x.A from by simp [LogsRel],⟨rfl,rfl,rfl⟩⟩
  · change _ = UInt256.ofNat (offset code 0)
    rw [offset_zero]
    rfl
  · intro i
    change (#[] : Array UInt8)[i]?.getD 0 = 0
    simp

/-- Every confined terminating computation refines a fresh Cancun frame.
Storage tariffs are upper bounds, including access warming and the stipend. -/
theorem endsIn_to_Ξ_full (x : OracleEntry) (load : x.Loaded cd code cd.codeTail)
    (rel : AccountRel view cd P x.σ x.I.codeOwner st tr x.σ)
    (perm : PermRel P x.I)
    (path : Machine.EndsIn cd code P ⟨0, [], { World.entry st with transient := tr }⟩ g out) :
    (x.gas.toNat < g ∧ x.result = .error .OutOfGass) ∨
    ∃ last : State, x.gas.toNat ≤ last.machineState.gasAvailable.toNat + g ∧
      last.machineState.gasAvailable.toNat ≤ x.gas.toNat ∧
      FinalWorld view cd P x.I.codeOwner x.σ x.A.logSeries out last ∧
      x.result = .ok (match out with
        | .returned data _ _ _ _ => .success
            (last.accountMap,last.machineState.gasAvailable.toUInt256,last.substate) ⟨data.toArray⟩
        | .reverted data => .revert last.machineState.gasAvailable.toUInt256 ⟨data.toArray⟩) := by
  let ctx : FrameCtx := ⟨view,cd,code,P,x.σ,x.A.logSeries⟩
  have run := endsIn_sim_full ctx (fun {_ _ _} => step_sim_full ctx load.1)
    (frame_entry x load rel perm) path (fuel := x.gas.toNat + 1) (Nat.lt_succ_self _)
  unfold runImage at run
  rw [← load.2.1] at run
  unfold fresh at run
  rw [OracleEntry.result, Ξ.eq_1]
  rcases run with ⟨low, oog⟩ | ⟨last, bound, le, final, done⟩
  · rw [oog]; exact .inl ⟨low,rfl⟩
  · rw [done]
    refine .inr ⟨last,bound,le,final,?_⟩
    cases out <;> rfl

theorem endsIn_to_Ξ_image (x : OracleEntry) (load : x.Loaded cd code cd.codeTail)
    (store : ExactAccount x.I.codeOwner x.σ cd.present st tr x.σ)
    (balance : BalanceRel cd x.I.codeOwner x.σ) (perm : PermRel P x.I)
    (path : Machine.EndsIn cd code P ⟨0, [], { World.entry st with transient := tr }⟩ g out) :
    (x.gas.toNat < g ∧ x.result = .error .OutOfGass) ∨
    ImageMatches x.I.codeOwner x.σ cd.present x.A.logSeries x.gas g out x.result := by
  rcases endsIn_to_Ξ_full (view := .account) x load ⟨store,balance⟩ perm path
    with low | ⟨last,bound,le,final,done⟩
  · exact .inl low
  right
  cases out with
  | returned => exact ⟨_,_,_,done,bound,le,final.1.1,final.2⟩
  | reverted => exact ⟨_,done,bound,le⟩

theorem endsIn_to_Ξ_words (x : OracleEntry) (load : x.Loaded cd code)
    (present : cd.present = true)
    (store : StorageRel x.I.codeOwner st x.σ) (perm : LegacyPerm P x.I)
    (path : Machine.EndsIn cd code P ⟨0, [], World.entry st⟩ g out) :
    (x.gas.toNat < g ∧ x.result = .error .OutOfGass) ∨
    FullMatches x.I.codeOwner x.σ x.A.logSeries x.gas g out x.result := by
  obtain ⟨len,bytes,env⟩ := load
  have tail := env.2.2.2.2.tail
  rcases endsIn_to_Ξ_full (cd := cd) (tr := fun _ => 0) (view := .words) x
    ⟨len,by rw [tail]; exact bytes,by rw [tail]; exact env⟩
    ⟨present,perm.2.2,store,fun _ _ => rfl⟩ perm.perm path with low | ⟨last,bound,le,final,done⟩
  · exact .inl low
  right
  cases out with
  | returned => exact ⟨_,_,_,done,bound,le,final.1.2.2.1,final.1.2.2.2,final.2⟩
  | reverted => exact ⟨_,done,bound,le⟩

theorem endsIn_to_Ξ_full_of_gas (x : OracleEntry) (load : x.Loaded cd code)
    (present : cd.present = true)
    (store : StorageRel x.I.codeOwner st x.σ) (perm : LegacyPerm P x.I)
    (path : Machine.EndsIn cd code P ⟨0, [], World.entry st⟩ g out)
    (enough : g ≤ x.gas.toNat) :
    FullMatches x.I.codeOwner x.σ x.A.logSeries x.gas g out x.result :=
  (endsIn_to_Ξ_words x load present store perm path).resolve_left
    (fun h => Nat.not_lt_of_ge enough h.1)

end EvmBridge
