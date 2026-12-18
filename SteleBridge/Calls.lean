import Ethereum.Theory.OpcodeLemmas
import Ethereum.Theory.GasLemmas
import Stele.Semantics

/-! # Account and block queries

The two execution states agree on the account map, transaction snapshot
and environment. Warming an account can change the substate independently. -/

namespace SteleBridge.Calls
open Ethereum Ethereum.EVM

def Aligned (s evm : State) : Prop :=
  s.accountMap = evm.accountMap ∧ s.σ₀ = evm.σ₀ ∧ s.executionEnv = evm.executionEnv

namespace Aligned

variable {s evm : State} {cfg : Stele.Config} {f : Stele.Frame} {e : Stele.Expr}
  {a : AccountAddress}

theorem balanceOf (h : Aligned s evm) (arg : Stele.evalExpr? cfg f evm e = .ok (.address a)) :
    Aligned (s.balance (.ofNat a)).1 evm ∧
    Stele.evalExpr? cfg f evm (.balanceOf e) =
      .ok (.int (Int.ofNat (s.balance (.ofNat a)).2.toNat)) := by
  refine ⟨⟨h.1,h.2.1,h.2.2⟩, ?_⟩
  rw [Stele.evalExpr?, arg]
  rw [State.balance, AccountAddress.ofUInt256_ofNat, h.1]
  change Stele.EvalResult.ok (Stele.Value.int (Int.ofNat ((evm.lookupAccount a).option
    (EVM.Word.ofNat 0) (·.balance)).toNat)) = _
  unfold State.lookupAccount
  cases evm.accountMap.get? a <;> rfl

theorem extCodeSize (h : Aligned s evm) (arg : Stele.evalExpr? cfg f evm e = .ok (.address a)) :
    Aligned (s.extCodeSize (.ofNat a)).1 evm ∧
    Stele.evalExpr? cfg f evm (.extCodeSize e) =
      .ok (.int (Int.ofNat (s.extCodeSize (.ofNat a)).2.toNat)) := by
  refine ⟨⟨h.1,h.2.1,h.2.2⟩, ?_⟩
  rw [Stele.evalExpr?, arg]
  rw [State.extCodeSize, AccountAddress.ofUInt256_ofNat,
    State.lookupAccount, h.1]
  change Stele.EvalResult.ok (Stele.Value.int (Int.ofNat (EVM.Word.ofNat
    ((evm.accountMap.get? a).option 0 (fun acc => acc.code.size))).toNat)) = _
  cases evm.accountMap.get? a <;> rfl

theorem extCodeHash (h : Aligned s evm) (arg : Stele.evalExpr? cfg f evm e = .ok (.address a)) :
    Aligned (s.extCodeHash (.ofNat a)).1 evm ∧
    Stele.evalExpr? cfg f evm (.extCodeHash e) =
      .ok (.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE (s.extCodeHash (.ofNat a)).2)) := by
  simp only [State.extCodeHash, AccountAddress.ofUInt256_ofNat, State.lookupAccount, h.1]
  rw [Stele.evalExpr?, arg]
  change _ ∧ Stele.EvalResult.ok (Stele.Value.fixedBytes ⟨31, by decide⟩
    (EVM.Word.toBytesBE (if State.dead evm.accountMap a then ⟨0⟩ else
      (evm.lookupAccount a).option ⟨0⟩ Account.codeHash))) = _
  cases hd : State.dead evm.accountMap a <;> exact ⟨⟨h.1,h.2.1,h.2.2⟩, rfl⟩

theorem blockhash (h : Aligned s evm) {n : Nat}
    (arg : Stele.evalExpr? cfg f evm e = .ok (.int (Int.ofNat n))) :
    Stele.evalExpr? cfg f evm (.blockhash e) =
      .ok (.fixedBytes ⟨31, by decide⟩ (EVM.Word.toBytesBE (s.blockHash (.ofNat n)))) := by
  rw [Stele.evalExpr?, arg]
  rw [State.blockHash, h.2.2]
  rfl

end Aligned

end SteleBridge.Calls
