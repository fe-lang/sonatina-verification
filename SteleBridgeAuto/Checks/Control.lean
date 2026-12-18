import SteleBridgeAuto.Constructors
import SteleBridgeAuto.Extended

/-! # Control transfer through open loops

The shared post block invokes a private subroutine even on continue,
stops before the update at four, and retains the constructor's seed.
The second transition exercises direct account observations and each
message mode before returning the callee's balance after payment.
-/
set_option autoImplicit false
namespace SteleBridge.Auto.Control
open Stele

def increment : FunctionDecl :=
  { name := "advance"
    params := [⟨"x",.elem (.int Reuse.uint256Int)⟩]
    returnType := [.elem (.int Reuse.uint256Int)]
    body := [.return [.inRange Reuse.uint256Int (.binary .add (.var "x") (.intLit 1))]] }

def modes : TransitionDecl :=
  { Extended.test with
    name := "modes"
    returnType := [Pow.uint256]
    body := [
      .letGas "gas",
      .require (.binary .gt (.var "gas") (.intLit 0)),
      .require (.binary .eq (.extCodeSize (.env .caller)) (.intLit 0)),
      .letDecl "hash" (some Pow.uint256) (.cast (.extCodeHash (.env .caller)) Pow.uint256),
      .letDecl "block" (some Pow.uint256) (.cast (.blockhash (.intLit 0)) Pow.uint256),
      .lowLevelCall (.env .caller) (.intLit 0) (.newBytes (.intLit 0)) "staticOK" "raw" false,
      .require (.var "staticOK"),
      .delegateCall (.env .caller) (.newBytes (.intLit 0)) "delegateOK" "raw",
      .require (.var "delegateOK"),
      .lowLevelCall (.env .caller) (.var "n") (.newBytes (.intLit 0)) "paid" "raw",
      .require (.var "paid"),
      .return [.balanceOf (.env .caller)]] }

private theorem modes_selector :
    (Ethereum.KEC (String.toByteArray (transitionSigStr modes))).extract 0 4
      = ⟨#[0x87,0xfa,0x72,0xe1]⟩ := by
  have sig : transitionSigStr modes = "modes(uint256)" := by
    simp [transitionSigStr, ABI.printSignature, transitionSignature, modes, Extended.test, Pow.uint256,
      ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr,
      show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [sig]
  apply SteleBridge.Selector.check <;> decide +kernel

def contract : ContractDecl :=
  { name := "Control"
    storage := []
    functions := [increment]
    immutables := [⟨"seed",.int Reuse.uint256Int⟩]
    ctor := { params := []
              body := [
                .setImmutable "seed" (.inRange Reuse.uint256Int
                  (.binary .add (.immutable "seed") (.intLit 1))),
                .return []] }
    transitions := [{ Extended.test with
      returnType := [Pow.uint256]
      body := [
        .letDecl "sum" (some Pow.uint256) (.immutable "seed"),
        .for [.letDecl "i" (some Pow.uint256) (.intLit 0)]
          (.binary .lt (.var "i") (.var "n"))
          [.internalCall "advance" [.var "i"] "i"]
          [.ite (.binary .eq (.var "i") (.intLit 1)) [.continue] [],
           .ite (.binary .eq (.var "i") (.intLit 4)) [.break] [],
           .assign .localVar {base := "sum"}
             (.inRange Reuse.uint256Int (.binary .add (.var "sum") (.var "i")))],
        .return [.var "sum"]] }, modes] }

def layout : Layout := ⟨fun _ => none, [0x29e99f07,0x87fa72e1], fun _ => none, []⟩

noncomputable def config : Config :=
  { storageBackend := solidityStorageBackend layout.storage
    externalABI := defaultExternalCallABI
    selfDeployment := genSolidityConstructorDeployment contract.ctor.params }

theorem agrees : layout.Agrees config contract := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,(by intro d h; cases h),fun h => (h rfl).elim,by intro d h; cases h⟩
  change [(Ethereum.KEC (String.toByteArray (transitionSigStr Extended.test))).extract 0 4,
    (Ethereum.KEC (String.toByteArray (transitionSigStr modes))).extract 0 4] = _
  rw [Extended.test_selector,modes_selector]
  rfl

def image : Creation.Output :=
  (Creation.build layout contract).toOption.get (by decide +kernel)

theorem refines : Stele.contractRefinement config image.initcode contract :=
  compileContract_refines agrees rfl (built (layout := layout) rfl rfl _)

end SteleBridge.Auto.Control
