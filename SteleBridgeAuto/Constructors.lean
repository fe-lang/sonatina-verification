import SteleBridge.Keccak
import SteleBridgeAuto.Deploy
import SteleBridge.Fixtures
import SteleBridge.ERC20
import Examples.CtorTruth.Spec
import Examples.CtorStore.Spec
import Examples.TinyImmutable.Spec

/-! # Automatic creation certificates from the EquiVM specifications -/
set_option autoImplicit false
open private inputs from SteleBridge.ERC20
private def tokenLayout : SteleBridge.Layout := inputs

namespace SteleBridge.Auto
open Fixtures

theorem built {c : Stele.ContractDecl} {layout actual : Layout}
    (ing : Ingest.extended actual c = Ingest.extended layout c)
    {result : Except String Creation.Output} (link : result = Creation.build layout c)
    (h : result.toOption.isSome) :
    compileContract actual c = .ok (result.toOption.get h).initcode := by
  unfold compileContract
  have same : Creation.build actual c = Creation.build layout c := by unfold Creation.build; rw [ing]
  rw [same,← link]
  cases result <;> first | rfl | cases h

noncomputable def ctorTruthLayout : Layout :=
  { storage := ctorTruthConfig.storageBackend.locate?, selectors := truthLayout.selectors }

private theorem truthDeployment : ctorTruthLayout.Agrees ctorTruthConfig CtorTruth.contract :=
  ⟨truthAgrees.1,rfl,⟨rfl,by intro m hm; cases hm⟩,(by intro d h; cases h),fun h => (h rfl).elim,by intro d h; cases h⟩

open Frontend.Stele in
private theorem sameTruth : compile truthLayout CtorTruth.contract = .ok truthCode := by
  let c : ExtendedDecl := { toContractDecl := { truth with name := "CtorTruth" } }
  let r : ExtendedDecl := { toContractDecl := truth }
  have eq : elaborateExtended c = elaborateExtended r := by with_unfolding_all rfl
  have ready : prepare c = prepare r := by
    unfold prepare
    rw [eq, show admitExtended c = admitExtended r by rfl, show c.procedures = r.procedures by rfl]
  have same : compile truthLayout CtorTruth.contract = compile truthLayout truthContract := by
    unfold compile compileWith
    rw [show Ingest.extended truthLayout CtorTruth.contract = .ok c by rfl,
      show Ingest.extended truthLayout truthContract = .ok r by rfl]
    have via (a b : ExtendedDecl) (eq : prepare a = prepare b) :
        ((Except.ok a).bind prepare).map (·.code) = ((Except.ok b).bind prepare).map (·.code) := by
      change (prepare a).map _ = (prepare b).map _
      rw [eq]
    exact via c r ready
  exact same.trans truthCompiled

def ctorTruthImage : Creation.Output :=
  (Creation.buildWith truthLayout CtorTruth.contract truthRuntime).toOption.get
    (by decide +kernel)

theorem ctorTruth : Stele.contractRefinement ctorTruthConfig ctorTruthImage.initcode CtorTruth.contract :=
  compileContract_refines truthDeployment rfl
    (built rfl (Creation.buildWith_eq truthRuntime sameTruth) _)

noncomputable def ctorStoreLayout : Layout :=
  { storage := ctorStoreConfig.storageBackend.locate?, selectors := [] }

private def storeInput : Layout :=
  { storage := fun _ => some (.leaf
      { slot := ⟨⟨0,by decide⟩⟩, offset := ⟨0,by decide⟩, size := ⟨32,by decide⟩, hbound := by decide,
        type := .int (.uint ⟨256,by decide⟩) })
    selectors := [] }

private theorem store : ctorStoreLayout.Agrees ctorStoreConfig CtorStore.contract := by
  refine ⟨rfl,rfl,⟨rfl,by intro m hm; cases hm⟩,?_,fun h => (h rfl).elim,by intro d h; cases h⟩
  intro d h ks ne len
  change d ∈ [(_,0)] at h
  rw [List.mem_singleton] at h
  subst d
  exact (ne (List.length_eq_zero_iff.mp len)).elim

def ctorStoreImage : Creation.Output :=
  (Creation.build storeInput CtorStore.contract).toOption.get (by decide +kernel)

theorem ctorStore : Stele.contractRefinement ctorStoreConfig ctorStoreImage.initcode CtorStore.contract :=
  compileContract_refines store rfl (built (layout := storeInput) rfl rfl _)

theorem empty_runtime : ctorStoreImage.runtime = [.push0,.push0,.revert] := by decide +kernel

namespace Tiny
open Sonatina Stele EvmBridge Ethereum TinyImmutable

def ownerId := 0x8da5cb5b
def quoteId := 0xed1bd76c
def scaleId := 0xf51e181a
private def ids : List Nat := [ownerId,quoteId,scaleId]
private def bytes (n : Nat) := ByteArray.mk (beBytes 4 n).toArray
private theorem ownerHash :
    (KEC (String.toByteArray "owner()")).extract 0 4 = bytes ownerId := by apply SteleBridge.Selector.check <;> decide +kernel
private theorem quoteHash :
    (KEC (String.toByteArray "quote(uint256)")).extract 0 4 = bytes quoteId := by apply SteleBridge.Selector.check <;> decide +kernel
private theorem scaleHash :
    (KEC (String.toByteArray "scale()")).extract 0 4 = bytes scaleId := by apply SteleBridge.Selector.check <;> decide +kernel

private theorem selectors : Layout.Agrees { storage := config.storageBackend.locate?, selectors := ids } config contract := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,(by intro d h; cases h),fun h => (h rfl).elim,by intro d h; cases h⟩
  change [_root_.Ethereum.KEC (String.toByteArray (transitionSigStr ownerTransition)) |>.extract 0 4,
    (KEC (String.toByteArray (transitionSigStr quoteTransition))).extract 0 4,
    (KEC (String.toByteArray (transitionSigStr scaleTransition))).extract 0 4] = _
  have sig : transitionSigStr quoteTransition = "quote(uint256)" := by
    simp [transitionSigStr,ABI.printSignature,transitionSignature,quoteTransition,uint256,uint256Int,
      ABI.abiToSigStr,ABI.elemToSigStr,ABI.intTypeToSigStr,show Nat.repr 256 = "256" by decide +kernel]
    decide +kernel
  rw [sig,show transitionSigStr ownerTransition = "owner()" from rfl,
    show transitionSigStr scaleTransition = "scale()" from rfl,ownerHash,quoteHash,scaleHash]
  rfl

private def input : Layout := { storage := fun _ => none, selectors := ids }

/-- Expose the definitionally equal, axiom-free natural power in the
executable input. EquiVM's generic power instance depends on propext. -/
@[defeq] private theorem modulus : EVM.wordModulus = Nat.pow 2 256 := rfl

private def source : ContractDecl :=
  dsimp% only [contract, transitions, quoteTransition, TinyImmutable.wrap256, modulus] contract

theorem source_eq : source = TinyImmutable.contract := rfl
end Tiny

def tinyImmutableImage : Creation.Output :=
  (Creation.build Tiny.input Tiny.source).toOption.get (by decide +kernel)

theorem tinyImmutable :
    Stele.contractRefinement TinyImmutable.config tinyImmutableImage.initcode TinyImmutable.contract :=
  compileContract_refines Tiny.selectors rfl (built (layout := Tiny.input) rfl rfl _)

private theorem tokenCompiled : compile tokenLayout ERC20.erc20Contract = .ok erc20Code := by
  have ing : Ingest.extended tokenLayout ERC20.erc20Contract =
      Ingest.extended erc20Layout ERC20.erc20Contract := rfl
  have h := erc20Compiled
  unfold compile compileWith at h ⊢
  rw [ing]
  exact h

def erc20Image : Creation.Output :=
  (Creation.buildWith tokenLayout ERC20.erc20Contract erc20Runtime).toOption.get
    (by decide +kernel)

theorem erc20Deployment :
    Stele.contractRefinement erc20Config erc20Image.initcode ERC20.erc20Contract :=
  compileContract_refines erc20Agrees rfl
    (built rfl (Creation.buildWith_eq erc20Runtime tokenCompiled) _)

end SteleBridge.Auto
