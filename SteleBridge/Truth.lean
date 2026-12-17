import SteleBridge.Runtime
import SonatinaExamples.Stele.Truth

/-! # Truth on all incoming frames, including accounts absent from the initial map -/

set_option autoImplicit false
namespace SteleBridge.Truth
open Sonatina Stele EvmBridge Ethereum
open SonatinaExamples.Stele.Truth (artifact runABI)

private theorem checked (x : Tx) (code : x.I.code = EvmBridge.codeBytes artifact.val.code)
    (len : x.I.calldata.size < UInt256.size) : x.Bounded truthConfig truthContract 103 := by
  obtain ⟨g, cost, path⟩ := runABI _ (World.entry (fun _ => 0)) (x.size len)
  have limit : artifact.val.metrics.gas = some 103 := by decide +kernel
  rw [limit] at cost
  have small : (encode artifact.val.code).length < wordMod := by decide +kernel
  refine Tx.passive small code path cost ?_
  rw [x.value]
  have dispatch := dispatchTruth x.I
  by_cases pick : 4 ≤ (frameData x.I).size ∧ readBE 4 (frameData x.I).bytes = 0x9e9f51d2
  · rw [if_pos pick] at dispatch
    have hit := Tx.selected (x := x) rfl rfl dispatch
    have args := decodeEmpty x.I
    rw [if_pos pick.1] at args
    by_cases free : x.I.weiValue.toNat = 0
    · rw [if_pos ⟨pick.1,pick.2,free⟩]
      rintro ⟨gas,A,done,_⟩
      obtain ⟨f,run⟩ := Bodies.truth x.state free
      exact ⟨_,_,.intro hit rfl args rfl run,
        .success done rfl rfl (.abi (.returned rfl encodeTruth))⟩
    · rw [if_neg (fun ok => free ok.2.2)]
      rintro ⟨gas,done,_⟩
      exact ⟨_,_,.intro hit rfl args rfl (Bodies.truthPaid x.state free),.revert done rfl⟩
  · rw [if_neg pick] at dispatch
    rw [if_neg (fun ok => pick ⟨ok.1,ok.2.1⟩)]
    rintro ⟨gas,done,_⟩
    exact ⟨_,_,.noMatch dispatch,.noMatch done rfl⟩

theorem refines : runtimeRefinement truthConfig (EvmBridge.codeBytes artifact.val.code) truthContract :=
  .intro fun σ σ₀ g A I code size => (checked ⟨σ,σ₀,g,A,I⟩ code size).refinement

theorem sufficientGas (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (code : I.code = EvmBridge.codeBytes artifact.val.code) (size : I.calldata.size < UInt256.size)
    (gas : 103 ≤ g.toNat) :
    Tx.Matched ⟨σ,σ₀,g,A,I⟩ truthConfig truthContract ∧
      Ethereum.EVM.Ξ σ σ₀ g A I ≠ .error .OutOfGass :=
  (checked ⟨σ,σ₀,g,A,I⟩ code size).enough gas

end SteleBridge.Truth
