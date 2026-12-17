import SteleBridge.Compiler
import SteleBridge.Fixtures

/-! # Scalar runtime certificates from selector agreement and compilation -/

set_option autoImplicit false

namespace SteleBridge.Auto
open Fixtures

theorem truth : Stele.runtimeRefinement truthLayout.cfg (EvmBridge.codeBytes truthCode) truthContract :=
  compile_refines_stateless truthAgrees rfl truthCompiled

theorem power : Stele.runtimeRefinement checkedPowLayout.cfg (EvmBridge.codeBytes checkedPowCode) checkedPow :=
  compile_refines_stateless checkedPowAgrees rfl checkedPowCompiled

theorem counter : Stele.runtimeRefinementWithWF ownerPresent Stele.noGasBound
    vaultLayout.cfg (EvmBridge.codeBytes vaultCode) vault :=
  compile_refines vaultAgrees vaultCompiled

theorem spin : Stele.runtimeRefinement spinLayout.cfg (EvmBridge.codeBytes spinCode) Fixtures.spin :=
  compile_refines_stateless spinAgrees rfl spinCompiled

end SteleBridge.Auto
