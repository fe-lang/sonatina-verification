import SteleBridge.Keccak
import Examples.Truth.Spec
import Examples.Pow.Spec
import Examples.Reuse.Spec

/-! # Runtime selectors computed by the pinned Keccak implementation -/

set_option autoImplicit false
namespace SteleBridge

theorem truthSelector :
    (Ethereum.KEC (String.toByteArray (Stele.transitionSigStr truthTransition))).extract 0 4
      = ⟨#[0x9e,0x9f,0x51,0xd2]⟩ := by apply SteleBridge.Selector.check <;> decide +kernel

theorem powSelector :
    (Ethereum.KEC (String.toByteArray (Stele.transitionSigStr Pow.powTransition))).extract 0 4
      = ⟨#[0x44,0x2b,0x7f,0xfb]⟩ := by
  have sig : Stele.transitionSigStr Pow.powTransition = "pow2(uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, Stele.transitionSignature,
      Pow.powTransition, Pow.uint256, ABI.abiToSigStr, ABI.elemToSigStr,
      ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [sig]
  apply SteleBridge.Selector.check <;> decide +kernel

theorem fSelector :
    (Ethereum.KEC (String.toByteArray (Stele.transitionSigStr Reuse.fTransition))).extract 0 4
      = ⟨#[0xb3,0xde,0x64,0x8b]⟩ := by
  have sig : Stele.transitionSigStr Reuse.fTransition = "f(uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, Stele.transitionSignature,
      Reuse.fTransition, Reuse.uint256, Reuse.uint256Int, ABI.abiToSigStr, ABI.elemToSigStr,
      ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [sig]
  apply SteleBridge.Selector.check <;> decide +kernel

theorem gSelector :
    (Ethereum.KEC (String.toByteArray (Stele.transitionSigStr Reuse.gTransition))).extract 0 4
      = ⟨#[0xe4,0x20,0x26,0x4a]⟩ := by
  have sig : Stele.transitionSigStr Reuse.gTransition = "g(uint256)" := by
    simp [Stele.transitionSigStr, ABI.printSignature, Stele.transitionSignature,
      Reuse.gTransition, Reuse.uint256, Reuse.uint256Int, ABI.abiToSigStr, ABI.elemToSigStr,
      ABI.intTypeToSigStr, show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [sig]
  apply SteleBridge.Selector.check <;> decide +kernel

end SteleBridge
