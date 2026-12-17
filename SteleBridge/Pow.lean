import SteleBridge.Runtime
import SteleBridge.PowGas
import SonatinaExamples.Stele.Pow

/-! # Guarded exponentiation over a decoded unsigned ABI word -/

set_option autoImplicit false
namespace SteleBridge.Pow
open Sonatina Stele EvmBridge Ethereum
open SonatinaExamples.Stele.Pow (artifact runABI)
open _root_.Pow (powContract)

private theorem checked (x : Tx) (code : x.I.code = EvmBridge.codeBytes artifact.val.code)
    (len : x.I.calldata.size < UInt256.size) :
    x.Bounded powConfig powContract (254 + 85 * min ((frameData x.I).word 4) 255) := by
  obtain ⟨g, _, path⟩ := runABI _ (World.entry (fun _ => 0)) (x.size len)
  have small : (encode artifact.val.code).length < wordMod := by decide +kernel
  refine Tx.passive small code path (powGasCap path) ?_
  rw [x.value]
  have dispatch := dispatchPow x.I
  let n := (frameData x.I).word 4
  by_cases pick : 4 ≤ (frameData x.I).size ∧ readBE 4 (frameData x.I).bytes = 0x442b7ffb
  · rw [if_pos pick] at dispatch
    have hit := Tx.selected (x := x) rfl rfl dispatch
    have args := decodeWord x.I "n"
    by_cases dec : 36 ≤ (frameData x.I).size ∧ (frameData x.I).size < 2^255+4
    · rw [if_pos dec] at args
      by_cases free : x.I.weiValue.toNat = 0
      · by_cases h : n < 256
        · rw [if_pos ⟨dec,pick.2,free,h⟩]
          rintro ⟨gas,A,done,_⟩
          obtain ⟨f,run⟩ := Bodies.pow x.state n free h
          have fits : 2^n < wordMod := Nat.pow_lt_pow_right (by decide : 1 < 2) h
          exact ⟨_,_,.intro hit rfl args rfl run,
            .success done rfl rfl (.abi (.returned rfl (encodeWord _ fits)))⟩
        · rw [if_neg (fun ok => h ok.2.2.2)]
          rintro ⟨gas,done,_⟩
          exact ⟨_,_,.intro hit rfl args rfl (Bodies.powLarge x.state n free (Nat.le_of_not_lt h)),
            .revert done rfl⟩
      · rw [if_neg (fun ok => free ok.2.2.1)]
        rintro ⟨gas,done,_⟩
        exact ⟨_,_,.intro hit rfl args rfl (Bodies.powPaid x.state n free),.revert done rfl⟩
    · rw [if_neg dec] at args
      rw [if_neg (fun ok => dec ok.1)]
      rintro ⟨gas,done,_⟩
      exact ⟨_,_,.decodingFailed hit args,.decodingFailed done rfl⟩
  · rw [if_neg pick] at dispatch
    rw [if_neg (fun ok => pick ⟨Nat.le_trans (by decide) ok.1.1,ok.2.1⟩)]
    rintro ⟨gas,done,_⟩
    exact ⟨_,_,.noMatch dispatch,.noMatch done rfl⟩

theorem refines : runtimeRefinement powConfig (EvmBridge.codeBytes artifact.val.code) powContract :=
  .intro fun σ σ₀ g A I code size => (checked ⟨σ,σ₀,g,A,I⟩ code size).refinement

theorem sufficientGas (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (code : I.code = EvmBridge.codeBytes artifact.val.code) (size : I.calldata.size < UInt256.size)
    (gas : 254 + 85 * min ((frameData I).word 4) 255 ≤ g.toNat) :
    Tx.Matched ⟨σ,σ₀,g,A,I⟩ powConfig powContract ∧
      Ethereum.EVM.Ξ σ σ₀ g A I ≠ .error .OutOfGass :=
  (checked ⟨σ,σ₀,g,A,I⟩ code size).enough gas

end SteleBridge.Pow
