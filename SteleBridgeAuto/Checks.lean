import SteleBridgeAuto
import SteleBridgeAuto.Checks.Transient
import SteleBridgeAuto.Checks.Control

/-! # Publication through a nested early constructor return

The mutable local and the immutable deliberately have the same name. The
first read sees the zero initializer. Only a fallthrough copies the local. -/

set_option autoImplicit false

namespace SteleBridge.Auto.Early
open Stele

def contract : ContractDecl :=
  { name := "Early"
    storage := []
    immutables := [⟨"scale",.int Reuse.uint256Int⟩]
    ctor := { params := [⟨"early",TinyImmutable.boolTy⟩]
              body := [
                .letDecl "scale" (some Pow.uint256) (.intLit 99),
                .while (.binary .lt (.immutable "scale") (.intLit 2)) [
                  .setImmutable "scale" (.inRange Reuse.uint256Int
                    (.binary .add (.immutable "scale") (.intLit 1))),
                  .ite (.var "early") [.return []] [] ],
                .setImmutable "scale" (.var "scale")] }
    transitions := [{ Extended.peek with body := [.return [.immutable "scale"]] }] }

def layout : Layout := ⟨fun _ => none, [0x59e02dd7], fun _ => none, []⟩

noncomputable def config : Config :=
  { storageBackend := solidityStorageBackend layout.storage
    externalABI := defaultExternalCallABI
    selfDeployment := genSolidityConstructorDeployment contract.ctor.params }

theorem agrees : layout.Agrees config contract := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,(by intro d h; cases h),fun h => (h rfl).elim,by intro d h; cases h⟩
  change [(Ethereum.KEC (String.toByteArray (transitionSigStr Extended.peek))).extract 0 4] = _
  rw [Extended.peek_selector]
  rfl

def image : Creation.Output :=
  (Creation.build layout contract).toOption.get (by decide +kernel)

theorem refines : Stele.contractRefinement config image.initcode contract :=
  compileContract_refines agrees rfl (built (layout := layout) rfl rfl _)

end SteleBridge.Auto.Early
