import SteleBridge.ERC20
import SteleBridge.Compiler
import SteleBridge.Fixtures

/-! # Runtime certificates from layout agreement and compilation -/

set_option autoImplicit false

namespace SteleBridge.Auto
open Fixtures

theorem truth : Stele.runtimeRefinement truthLayout.cfg (EvmBridge.codeBytes truthCode) truthContract :=
  compile_refines_empty truthAgrees rfl truthCompiled

theorem power : Stele.runtimeRefinement checkedPowLayout.cfg (EvmBridge.codeBytes checkedPowCode) checkedPow :=
  compile_refines_empty checkedPowAgrees rfl checkedPowCompiled

theorem counter : Stele.runtimeRefinement
    vaultLayout.cfg (EvmBridge.codeBytes vaultCode) vault :=
  compile_refines_empty vaultAgrees rfl vaultCompiled

theorem spin : Stele.runtimeRefinement spinLayout.cfg (EvmBridge.codeBytes spinCode) Fixtures.spin :=
  compile_refines_empty spinAgrees rfl spinCompiled

theorem erc20 : Stele.runtimeRefinement
    erc20Config (EvmBridge.codeBytes erc20Code) ERC20.erc20Contract :=
  compile_refines_empty erc20Agrees rfl erc20Compiled

end SteleBridge.Auto
