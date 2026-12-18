import EvmBridge.Message
import EvmBridge.Host

/-! # Realizing message responses

The request records only the low 160 bits of the destination. The script
supplies the oracle's gas and warmed substate at this interaction index.
A skipped call has the original accounts and an empty response. -/
namespace EvmBridge.Script

open Sonatina Ethereum Ethereum.EVM

variable {cd : CallData} {code : List Opcode} {m : Machine} {s v : State}
  {t : Sonatina.Step} {h : Session} {suffix : Sonatina.Bytes} {flag : UInt256} {script : Script}

private theorem address (x : Nat) :
    AccountAddress.ofUInt256 (.ofNat (x % 2^160)) = AccountAddress.ofUInt256 (.ofNat x) := by
  apply Fin.ext
  change ((x % 2^160) % UInt256.size % AccountAddress.size) % AccountAddress.size =
    (x % UInt256.size % AccountAddress.size) % AccountAddress.size
  rw [Nat.mod_mod_of_dvd _ (show AccountAddress.size ∣ UInt256.size by decide),
    Nat.mod_mod_of_dvd _ (show AccountAddress.size ∣ UInt256.size by decide)]
  exact congrArg (· % AccountAddress.size) (Nat.mod_mod _ _)

private theorem balance (σ : AccountMap) (a : AccountAddress) :
    (σ.get? a).option (⟨0⟩ : UInt256) (·.balance) =
    (σ.get? a).elim (⟨0⟩ : UInt256) (·.balance) := by
  cases σ.get? a <;> rfl

private theorem depth (d : Fin 1025) : d < 1024 ↔ d ≠ 1024 := by omega

private theorem accepted {v avail : UInt256} {d : Fin 1025}
    (ok : v ≤ avail ∧ d ≠ 1024) (z : Bool) :
    (if (!z || decide (v > avail) || d == 1024) then (⟨0⟩ : UInt256) else ⟨1⟩) =
      (if z then ⟨1⟩ else ⟨0⟩) := by
  have hf : ¬ v > avail := Nat.not_lt_of_ge ok.1
  have hd : (d == 1024) = false := by simp [ok.2]
  rw [decide_eq_false hf, hd]
  cases z <;> rfl

theorem message_reply (b : MessageFrame) (a : AtStep cd code m s (.host b.op) t suffix)
    (stk : m.stack = b.args) (host : h.host = script.host s.σ₀ s.executionEnv)
    (accounts : ExactAccount s.executionEnv.codeOwner (decodeToken (m.world.view cd).token)
      (m.world.view cd).present m.world.storage m.world.transient s.accountMap)
    (fwd : script.forwarded h.index = b.forwarded s)
    (warm : script.substate h.index = b.warmed s)
    (run : b.invoke s = .ok (flag,v)) :
    b.Matches cd m h flag v ∧
    b.reply cd m h = reply s.executionEnv.codeOwner v.accountMap (b.reply cd m h).success
      v.machineState.returnData := by
  have recover : b.reply cd m h =
      script.send s.σ₀ s.executionEnv h.index b.op (b.message m) s.accountMap := by
    rw [MessageFrame.reply, host, Script.host]
    exact congrArg (script.send s.σ₀ s.executionEnv h.index b.op (b.message m)) (recoverMap (v := m.world.view cd) accounts)
  have dest : AccountAddress.ofUInt256 (.ofNat (b.message m).target) =
      AccountAddress.ofUInt256 (.ofNat b.target) := address _
  have sender : (if b.op == .delegatecall then s.executionEnv.source else s.executionEnv.codeOwner) =
      AccountAddress.ofUInt256 (if b.op = .delegatecall then .ofNat s.executionEnv.source
                                else .ofNat s.executionEnv.codeOwner) := by
    simp only [beq_iff_eq]; split <;> exact (AccountAddress.ofUInt256_ofNat _).symm
  have recipient : (if b.op == .delegatecall then s.executionEnv.codeOwner
                    else AccountAddress.ofUInt256 (.ofNat b.target)) =
      AccountAddress.ofUInt256 (if b.op = .delegatecall then .ofNat s.executionEnv.codeOwner
                                else .ofNat b.target) := by
    simp only [beq_iff_eq]; split
    · exact (AccountAddress.ofUInt256_ofNat _).symm
    · rfl
  have permit : (b.op != .staticcall && s.executionEnv.perm) =
      (if b.op = .staticcall then false else s.executionEnv.perm) := by
    by_cases eq : b.op = .staticcall <;> simp [eq]
  rw [MessageFrame.invoke, call.eq_1, balance] at run
  generalize result : (if UInt256.ofNat b.value ≤ ((b.charged s).accountMap.get? (b.charged s).executionEnv.codeOwner).elim
      (⟨0⟩ : UInt256) (·.balance) ∧ (b.charged s).executionEnv.depth < 1024
      then Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ else _) = packet at run
  obtain ⟨σ,g,A,z,o⟩ := packet
  injection run with pair
  cases pair
  simp only [Script.send] at recover
  have delegatedValue : (if b.op == .delegatecall then s.executionEnv.weiValue
                         else UInt256.ofNat (b.message m).value) =
      (if b.op = .delegatecall then s.executionEnv.weiValue else .ofNat b.value) := by
    simp only [beq_iff_eq]; rfl
  split at result
  · rename_i made
    rw [depth] at made
    change UInt256.ofNat (b.message m).value ≤ (s.accountMap.get? s.executionEnv.codeOwner).elim ⟨0⟩ (·.balance) ∧ s.executionEnv.depth ≠ 1024 at made
    rw [if_pos made, warm, fwd, dest, sender, recipient, permit, delegatedValue, ← b.input a stk] at recover
    have response : b.reply cd m h = reply s.executionEnv.codeOwner σ z o := by
      refine recover.trans ?_
      exact congrArg (fun r : AccountMap × UInt256 × Substate × Bool × ByteArray =>
        reply s.executionEnv.codeOwner r.1 r.2.2.2.1 r.2.2.2.2) result
    unfold MessageFrame.Matches
    rw [response]
    exact ⟨⟨accepted made z,rfl⟩,rfl⟩
  · rename_i skipped
    rw [depth] at skipped
    cases result
    change ¬ (UInt256.ofNat (b.message m).value ≤ (s.accountMap.get? s.executionEnv.codeOwner).elim ⟨0⟩ (·.balance) ∧ s.executionEnv.depth ≠ 1024) at skipped
    rw [if_neg skipped] at recover
    unfold MessageFrame.Matches
    rw [recover]
    exact ⟨⟨rfl,rfl⟩,rfl⟩

end EvmBridge.Script
