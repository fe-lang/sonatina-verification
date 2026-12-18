import SteleBridge.Keccak
import Examples.ERC20.Spec
import SteleBridge.Admission
import SteleBridge.Relocation

/-! # ERC20 runtime input
The selectors follow declaration order. The layout check quantifies over
all mapping keys, including aliased owners and spenders. -/

set_option autoImplicit false

namespace SteleBridge.Fixtures
open ERC20 Stele

private def selectors : List Nat :=
  [0xa9059cbb,0x095ea7b3,0x23b872dd,0x70a08231,0xdd62ed3e,0x18160ddd]

/-- The specification computes the concrete location for arbitrary keys. -/
noncomputable def erc20Layout : Layout := ⟨erc20StorageLayout,selectors, fun _ => none, []⟩

/-- At compile time only totalSupply requires a scalar lookup. The two mapping
bases follow declaration order and the keys are hashed at run time. -/
private def inputs : Layout :=
  ⟨fun ref => if ref.base == "totalSupply" && ref.steps.isEmpty then
    some (.leaf { slot := ⟨⟨2,by decide⟩⟩, offset := ⟨0,by decide⟩, size := ⟨32,by decide⟩,
                  hbound := by decide, type := .int ERC20.uint256Int })
    else none, selectors, fun _ => none, []⟩

private theorem erc20Covers : Cells.Covers erc20StorageLayout erc20StorageDecls := by
  intro row mem ks ne len
  change row ∈ [(_,0),(_,1),(_,2)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl
  · change ks.length = 1 at len
    rcases ks with _|⟨x,_|xs⟩ <;> first | rfl | simp at len
  · change ks.length = 2 at len
    rcases ks with _|⟨x,_|⟨y,_|xs⟩⟩ <;> first | rfl | simp at len
  · exact (ne (List.length_eq_zero_iff.mp len)).elim

-- Check each Keccak reduction independently to bound kernel replay memory.
private def selectorBytes (n : Nat) := ByteArray.mk (Sonatina.beBytes 4 n).toArray

private theorem transferSelector :
    (Ethereum.KEC (String.toByteArray "transfer(address,uint256)")).extract 0 4 =
      selectorBytes 0xa9059cbb := by apply SteleBridge.Selector.check <;> decide +kernel

private theorem approveSelector :
    (Ethereum.KEC (String.toByteArray "approve(address,uint256)")).extract 0 4 =
      selectorBytes 0x095ea7b3 := by apply SteleBridge.Selector.check <;> decide +kernel

private theorem transferFromSelector :
    (Ethereum.KEC (String.toByteArray "transferFrom(address,address,uint256)")).extract 0 4 =
      selectorBytes 0x23b872dd := by apply SteleBridge.Selector.check <;> decide +kernel

private theorem balanceOfSelector :
    (Ethereum.KEC (String.toByteArray "balanceOf(address)")).extract 0 4 =
      selectorBytes 0x70a08231 := by apply SteleBridge.Selector.check <;> decide +kernel

private theorem allowanceSelector :
    (Ethereum.KEC (String.toByteArray "allowance(address,address)")).extract 0 4 =
      selectorBytes 0xdd62ed3e := by apply SteleBridge.Selector.check <;> decide +kernel

private theorem totalSupplySelector :
    (Ethereum.KEC (String.toByteArray "totalSupply()")).extract 0 4 =
      selectorBytes 0x18160ddd := by apply SteleBridge.Selector.check <;> decide +kernel

theorem erc20Agrees : erc20Layout.Agrees erc20Config erc20Contract := by
  refine ⟨?_,rfl,⟨rfl,by intro m hm; cases hm⟩,erc20Covers,fun h => (h rfl).elim,by intro row h; cases h⟩
  simp only [erc20Contract, List.map_cons, List.map_nil, transitionSigStr, ABI.printSignature,
    transitionSignature, transferTransition, approveTransition, transferFromTransition,
    balanceOfTransition, allowanceTransition, totalSupplyTransition, ERC20.uint256, ERC20.addr,
    ABI.abiToSigStr, ABI.elemToSigStr, ABI.intTypeToSigStr, ERC20.uint256Int,
    show Nat.repr 256 = "256" by decide +kernel]
  change [(Ethereum.KEC (String.toByteArray "transfer(address,uint256)")).extract 0 4,
    (Ethereum.KEC (String.toByteArray "approve(address,uint256)")).extract 0 4,
    (Ethereum.KEC (String.toByteArray "transferFrom(address,address,uint256)")).extract 0 4,
    (Ethereum.KEC (String.toByteArray "balanceOf(address)")).extract 0 4,
    (Ethereum.KEC (String.toByteArray "allowance(address,address)")).extract 0 4,
    (Ethereum.KEC (String.toByteArray "totalSupply()")).extract 0 4] = _
  rw [transferSelector, approveSelector, transferFromSelector, balanceOfSelector,
    allowanceSelector, totalSupplySelector]
  rfl

def erc20Runtime : Template.Ready :=
  ⟨⟨1843,[]⟩,compile inputs erc20Contract,by decide +kernel⟩

def erc20Code : List Sonatina.Opcode := erc20Runtime.code

theorem erc20Compiled : compile erc20Layout erc20Contract = .ok erc20Code := by
  have same : compile erc20Layout erc20Contract = compile inputs erc20Contract := by
    have ingestion : Ingest.extended erc20Layout erc20Contract =
        Ingest.extended inputs erc20Contract := by rfl
    unfold compile compileWith
    rw [ingestion]
  rw [same]
  have ready := erc20Runtime.compiled
  unfold erc20Code erc20Runtime
  unfold erc20Runtime at ready
  dsimp only at ready
  exact ready

end SteleBridge.Fixtures
