import SteleBridgeAuto.Constructors
import Examples.Caller.Spec
import Examples.SimpleAuction.Spec

/-! # External and low-level calls in the pinned EquiVM specifications

The type of each certificate uses the specification's own ABI and storage
layout. Only the calldata selectors and the executable layout tables are
provided to the compiler. -/

set_option autoImplicit false

namespace SteleBridge.Auto
open Ethereum Stele

private def bytes (n : Nat) := ByteArray.mk (Sonatina.beBytes 4 n).toArray

private theorem runHash :
    (KEC (String.toByteArray "run(address,uint256)")).extract 0 4 = bytes 0x381fd190 := by
  apply SteleBridge.Selector.check <;> decide +kernel

private def pow2 : Frontend.Stele.External := ⟨"pow2",0x442b7ffb,[.uint256]⟩

private theorem pow2ABI : MatchesABI callerConfig pow2 := by
  refine ⟨?_,fun _ => rfl⟩
  intro vs ns encoded
  change Encoded [.uint256] vs ns at encoded
  cases encoded with
  | cons lt rep tail =>
    cases tail
    rename_i v n
    change some (.int n : Value) = some _ at rep
    cases rep
    change some (Caller.pow2Selector ++ (EVM.wordOfInt n).toByteArray) = _
    have eq : (EVM.wordOfInt n).toNat = n := by
      rw [EVM.wordOfInt,if_neg (by omega)]
      exact UInt256.toNat_ofNat_of_lt lt
    rw [EvmBridge.word_bytes,eq]
    have concat (a b : List UInt8) : ByteArray.mk a.toArray ++ ByteArray.mk b.toArray =
        ByteArray.mk (a ++ b).toArray := by
      apply ByteArray.ext
      rw [ByteArray.data_append]
      simp
    rw [show Caller.pow2Selector = bytes 0x442b7ffb from rfl]
    unfold bytes
    rw [concat]
    simp only [payload,pow2,Option.elim,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private def callerInput : Layout :=
  { storage := fun _ => some (.leaf
      { slot := ⟨⟨0,by decide⟩⟩, offset := ⟨0,by decide⟩, size := ⟨32,by decide⟩, hbound := by decide,
        type := .int (.uint ⟨256,by decide⟩) })
    selectors := [0x381fd190]
    external := [pow2] }

private noncomputable def callerLayout : Layout :=
  {callerInput with storage := Caller.callerStorageLayout}

private theorem callerAgrees : callerLayout.Agrees callerConfig Caller.callerContract := by
  refine ⟨?_,rfl,⟨rfl,?_⟩,?_,fun h => (h rfl).elim,by intro d h; cases h⟩
  · simp only [Caller.callerContract,List.map_cons,List.map_nil,transitionSigStr,ABI.printSignature,
      transitionSignature,Caller.runTransition,Caller.uint256,Caller.addr,ABI.abiToSigStr,
      ABI.elemToSigStr, ABI.intTypeToSigStr,show Nat.repr 256 = "256" by decide +kernel]
    change [(KEC (String.toByteArray "run(address,uint256)")).extract 0 4] = _
    rw [runHash]
    rfl
  · intro m h
    change m ∈ [pow2] at h
    obtain rfl := List.mem_singleton.mp h
    exact pow2ABI
  · intro d h ks ne len
    change d ∈ [(_,0)] at h
    obtain rfl := List.mem_singleton.mp h
    exact (ne (List.length_eq_zero_iff.mp len)).elim

open SimpleAuction

private def atSlot (slot : UInt256) (size : Fin 33) (ty : ABI.ElemType) : StorageLoc :=
  { slot, offset := ⟨0,by decide⟩, size, type := ty
    hbound := by
      change 0 + size.val - 1 < 32
      rw [Nat.zero_add]
      exact Nat.lt_of_le_of_lt (Nat.sub_le_sub_right (Nat.le_of_lt_succ size.isLt) 1) (by decide) }

private def auctionInput : Layout :=
  { storage := fun ref =>
      if ref.base == "beneficiary" then some (.leaf (atSlot ⟨⟨0,by decide⟩⟩ ⟨20,by decide⟩ .address))
      else if ref.base == "auctionEndTime" then some (.leaf (atSlot ⟨⟨1,by decide⟩⟩ ⟨32,by decide⟩ (.int uint256Int)))
      else if ref.base == "highestBidder" then some (.leaf (atSlot ⟨⟨2,by decide⟩⟩ ⟨20,by decide⟩ .address))
      else if ref.base == "highestBid" then some (.leaf (atSlot ⟨⟨3,by decide⟩⟩ ⟨32,by decide⟩ (.int uint256Int)))
      else if ref.base == "ended" then some (.leaf (atSlot ⟨⟨5,by decide⟩⟩ ⟨1,by decide⟩ .bool))
      else none
    selectors := [0x1998aeef,0x3ccfd60b,0x2a24f46c,0x38af3eed,0x4b449cba,0x91f90157,0xd57bde79] }

private noncomputable def auctionLayout : Layout :=
  {auctionInput with storage := simpleAuctionStorageLayout}

private theorem auctionCovers : Cells.Covers simpleAuctionStorageLayout storageDecls := by
  intro row mem ks ne len
  change row ∈ [(_,0),(_,1),(_,2),(_,3),(_,4),(_,5)] at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals try exact (ne (List.length_eq_zero_iff.mp len)).elim
  change ks.length = 1 at len
  rcases ks with _|⟨x,_|xs⟩ <;> first | rfl | simp at len

private theorem bidHash :
    (KEC (String.toByteArray "bid()")).extract 0 4 = bytes 0x1998aeef := by
  apply SteleBridge.Selector.check <;> decide +kernel

private theorem withdrawHash :
    (KEC (String.toByteArray "withdraw()")).extract 0 4 = bytes 0x3ccfd60b := by
  apply SteleBridge.Selector.check <;> decide +kernel

private theorem auctionEndHash :
    (KEC (String.toByteArray "auctionEnd()")).extract 0 4 = bytes 0x2a24f46c := by
  apply SteleBridge.Selector.check <;> decide +kernel

private theorem beneficiaryHash :
    (KEC (String.toByteArray "beneficiary()")).extract 0 4 = bytes 0x38af3eed := by
  apply SteleBridge.Selector.check <;> decide +kernel

private theorem auctionEndTimeHash :
    (KEC (String.toByteArray "auctionEndTime()")).extract 0 4 = bytes 0x4b449cba := by
  apply SteleBridge.Selector.check <;> decide +kernel

private theorem highestBidderHash :
    (KEC (String.toByteArray "highestBidder()")).extract 0 4 = bytes 0x91f90157 := by
  apply SteleBridge.Selector.check <;> decide +kernel

private theorem highestBidHash :
    (KEC (String.toByteArray "highestBid()")).extract 0 4 = bytes 0xd57bde79 := by
  apply SteleBridge.Selector.check <;> decide +kernel

private theorem auctionAgrees : auctionLayout.Agrees simpleAuctionConfig simpleAuctionContract := by
  refine ⟨?_,rfl,⟨rfl,by intro m h; cases h⟩,auctionCovers,fun h => (h rfl).elim,by intro d h; cases h⟩
  change [(KEC (String.toByteArray "bid()")).extract 0 4,
    (KEC (String.toByteArray "withdraw()")).extract 0 4,
    (KEC (String.toByteArray "auctionEnd()")).extract 0 4,
    (KEC (String.toByteArray "beneficiary()")).extract 0 4,
    (KEC (String.toByteArray "auctionEndTime()")).extract 0 4,
    (KEC (String.toByteArray "highestBidder()")).extract 0 4,
    (KEC (String.toByteArray "highestBid()")).extract 0 4] = _
  rw [bidHash,withdrawHash,auctionEndHash,beneficiaryHash,auctionEndTimeHash,highestBidderHash,highestBidHash]
  rfl

private def checked (input : Layout) (c : ContractDecl) (size : Nat)
    (ok : (Template.Summary.check ⟨size,[]⟩ (compile input c)).isSome) : Template.Ready :=
  ⟨⟨size,[]⟩,compile input c,ok⟩

private theorem certificate {cfg : Config} {c : ContractDecl} {actual input : Layout}
    (agree : actual.Agrees cfg c)
    (dep : cfg.selfDeployment = genSolidityConstructorDeployment c.ctor.params)
    (ing : Ingest.extended actual c = Ingest.extended input c)
    (size : Nat) (ok : (Template.Summary.check ⟨size,[]⟩ (compile input c)).isSome)
    (linked : (Creation.buildWith input c (checked input c size ok)).toOption.isSome) :
    Stele.contractRefinement cfg
      ((Creation.buildWith input c (checked input c size ok)).toOption.get linked).initcode c :=
  let r := checked input c size ok
  compileContract_refines agree dep (built ing (Creation.buildWith_eq r r.compiled) linked)

private theorem callerIngest :
    Ingest.extended callerLayout Caller.callerContract = Ingest.extended callerInput Caller.callerContract := rfl

private theorem callerCompiled :
    (Template.Summary.check ⟨327,[]⟩ (compile callerInput Caller.callerContract)).isSome := by decide +kernel

private theorem callerReady :
    (Creation.buildWith callerInput Caller.callerContract
      (checked callerInput Caller.callerContract 327 callerCompiled)).toOption.isSome := by decide +kernel

def callerImage : Creation.Output :=
  (Creation.buildWith callerInput Caller.callerContract
    (checked callerInput Caller.callerContract 327 callerCompiled)).toOption.get callerReady

theorem caller : Stele.contractRefinement callerConfig callerImage.initcode Caller.callerContract :=
  certificate callerAgrees rfl callerIngest 327 callerCompiled callerReady

private theorem auctionIngest :
    Ingest.extended auctionLayout simpleAuctionContract = Ingest.extended auctionInput simpleAuctionContract := rfl

private theorem auctionCompiled :
    (Template.Summary.check ⟨1597,[]⟩ (compile auctionInput simpleAuctionContract)).isSome := by decide +kernel

private theorem auctionReady :
    (Creation.buildWith auctionInput simpleAuctionContract
      (checked auctionInput simpleAuctionContract 1597 auctionCompiled)).toOption.isSome := by decide +kernel

def auctionImage : Creation.Output :=
  (Creation.buildWith auctionInput simpleAuctionContract
    (checked auctionInput simpleAuctionContract 1597 auctionCompiled)).toOption.get auctionReady

theorem simpleAuction : Stele.contractRefinement simpleAuctionConfig auctionImage.initcode simpleAuctionContract :=
  certificate auctionAgrees rfl auctionIngest 1597 auctionCompiled auctionReady

end SteleBridge.Auto
