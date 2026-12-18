import SteleBridge.Runtime
import SteleBridge.ReuseGas
import SonatinaExamples.Stele.Execution

/-! # Reuse: the arithmetic and storage entries share one dynamic-return body

The owner must be present. The initial value at slot zero is arbitrary;
the runtime overwrites it without reading it. No permission assumption is
needed. At a forbidden write the two semantics both report a static halt. -/

set_option autoImplicit false
namespace SteleBridge.Reuse
open Sonatina Stele EvmBridge Ethereum
open SonatinaExamples.Stele.Reuse (artifact runABI allowed answer fId gId)
open _root_.Reuse (cContract fTransition gTransition)

abbrev ownerPresent := SteleBridge.ownerPresent

private abbrev seed := World.entry (fun _ => wordMod)

private theorem onlyZero (cd : CallData) : ∀ a, allowed cd a → a = .sstore 0 := by
  intro a h
  cases a with
  | sstore k => exact congrArg Access.sstore h.2
  | sload | log | tload | tstore | selfbalance | query | external => cases h

private theorem small : (encode artifact.val.code).length < wordMod := by decide +kernel

private theorem encodeEmpty : ABI.encodeReturnValues? [] [] = some ⟨#[]⟩ := by
  rw [ABI.encodeReturnValues?, ABI.encodeABIValues?, ABI.abiTupleHeadSize?]
  dsimp only [bind, Option.bind]
  rw [ABI.encodeABIValuesFrom?.eq_def]
  rfl

/-- The decoded call reaches the write in `g` with an in-range result. -/
private def Writes (x : Tx) : Prop :=
  selectorDispatchMsg cContract x.I.calldata = some gTransition ∧
  ABI.decodeCalldata ["v"] [_root_.Pow.uint256] x.I.calldata =
    some (Bodies.args "v" ((frameData x.I).word 4)) ∧
  x.I.weiValue.toNat = 0 ∧ 2 * (frameData x.I).word 4 + 1 < wordMod

private theorem commit (x : Tx) (code : x.I.code = EvmBridge.codeBytes artifact.val.code)
    (owner : ownerPresent x.σ x.I) {g : Nat} (cost : g ≤ 22378)
    (writes : Writes x)
    (path : Machine.EndsIn (frameData x.I) artifact.val.code (allowed (frameData x.I))
      ⟨0,[],seed⟩ g (.returned [] (Machine.store seed.storage 0 (2 * (frameData x.I).word 4 + 1)) seed.logs)) :
    x.Bounded cConfig cContract 22378 := by
  obtain ⟨hit,args,free,fits⟩ := writes
  let n := (frameData x.I).word 4
  obtain ⟨acc, present⟩ := owner
  have value : Machine.store seed.storage 0 (2*n+1) 0 = 2*n+1 :=
    (Machine.store_same seed.storage 0 _).trans (wrap256_of_lt fits)
  have changed : Machine.store seed.storage 0 (2*n+1) 0 ≠ seed.storage 0 :=
    fun e => Nat.ne_of_lt fits (value.symm.trans e)
  rcases endsIn_to_Ξ_writeOnly x ⟨small, code, frameData_rel x.I⟩
      rfl present (onlyZero _) path changed (cost.trans_lt (by decide)) with ⟨low,err⟩ | ok
  · exact .inl ⟨low.trans_le cost,err⟩
  right
  unfold WriteOnlyMatches at ok
  rw [value] at ok
  by_cases perm : x.I.perm = true
  · rw [if_pos perm] at ok
    obtain ⟨gas,A,done,_⟩ := ok
    obtain ⟨f,run⟩ := Bodies.g x.state n free fits perm
    refine ⟨_,_,.intro hit rfl args rfl run,.success done rfl ?_ (.abi (.fallthrough rfl rfl encodeEmpty))⟩
    have lookup : x.state.lookupAccount x.state.executionEnv.codeOwner = some acc := present
    rw [Stele.EVM.storageStore, lookup]
    rfl
  · rw [if_neg perm] at ok
    exact ⟨_,_,.intro hit rfl args rfl (Bodies.gStatic x.state n free fits (Bool.eq_false_iff.mpr perm)),
      .staticHalt ok rfl⟩

private theorem checked (x : Tx) (code : x.I.code = EvmBridge.codeBytes artifact.val.code)
    (len : x.I.calldata.size < UInt256.size) (owner : ownerPresent x.σ x.I) :
    x.Bounded cConfig cContract 22378 := by
  obtain ⟨g,path⟩ := runABI _ seed (x.size len)
  obtain ⟨cost,cheap⟩ := reuseGas path
  have revertPath (eq : answer (frameData x.I) seed = .reverted [])
      (ok : ∀ gas, x.result = .ok (.revert gas ⟨#[]⟩) → x.Matched cConfig cContract) :
      x.Bounded cConfig cContract 22378 := by
    have pure := noStores (onlyZero _) path (cheap eq)
    rw [eq] at pure
    exact Tx.passive small code pure cost (by rintro ⟨gas,done,_⟩; exact ok gas done)
  have dispatch := dispatchReuse x.I
  let cd := frameData x.I
  let n := cd.word 4
  have decoded := decodeWord x.I "v"
  have badSize (h : ¬ (36 ≤ cd.size ∧ cd.size < 2^255 + 4)) :
      answer cd seed = .reverted [] := if_neg (fun e => h e.1)
  have paid (h : x.I.weiValue.toNat ≠ 0) : answer cd seed = .reverted [] :=
    if_neg (fun e => h (x.value.symm.trans e.2.1))
  have overflow (h : ¬ 2*n+1 < wordMod) : answer cd seed = .reverted [] :=
    if_neg (fun e => h e.2.2)
  by_cases pick : 4 ≤ cd.size ∧ readBE 4 cd.bytes = fId
  · rw [if_pos pick] at dispatch
    have hit := Tx.selected (x := x) rfl rfl dispatch
    by_cases dec : 36 ≤ cd.size ∧ cd.size < 2^255+4
    · rw [if_pos dec] at decoded
      by_cases free : x.I.weiValue.toNat = 0
      · by_cases fits : 2*n+1 < wordMod
        · have pure := path.mono (larger := fun _ => False) (by
            intro a h
            have z := onlyZero _ a h
            rw [z] at h
            exact (by decide : fId ≠ gId) (pick.2.symm.trans h.1))
          have returns : answer cd seed = .returned (beBytes 32 (2*n+1)) seed.storage seed.logs := by
            unfold answer
            dsimp only
            rw [if_pos ⟨dec,x.value.trans free,fits⟩, if_pos pick.2]
            rfl
          rw [returns] at pure
          refine Tx.passive small code pure cost ?_
          rintro ⟨gas,A,done,_⟩
          obtain ⟨f,run⟩ := Bodies.f x.state n free fits
          exact ⟨_,_,.intro hit rfl decoded rfl run,
            .success done rfl rfl (.abi (.returned rfl (encodeWord _ fits)))⟩
        · exact revertPath (overflow fits) fun _ done =>
            ⟨_,_,.intro hit rfl decoded rfl (Bodies.fOverflow x.state n free (Nat.le_of_not_lt fits)),
              .revert done rfl⟩
      · exact revertPath (paid free) fun _ done =>
          ⟨_,_,.intro hit rfl decoded rfl (Bodies.fPaid x.state n free),.revert done rfl⟩
    · rw [if_neg dec] at decoded
      exact revertPath (badSize dec) fun _ done =>
        ⟨_,_,.decodingFailed hit decoded,.decodingFailed done rfl⟩
  rw [if_neg pick] at dispatch
  by_cases forward : 4 ≤ cd.size ∧ readBE 4 cd.bytes = gId
  · rw [if_pos forward] at dispatch
    have hit := Tx.selected (x := x) rfl rfl dispatch
    by_cases dec : 36 ≤ cd.size ∧ cd.size < 2^255+4
    · rw [if_pos dec] at decoded
      by_cases free : x.I.weiValue.toNat = 0
      · by_cases fits : 2*n+1 < wordMod
        · have writes : answer cd seed =
              .returned [] (Machine.store seed.storage 0 (2*n+1)) seed.logs := by
            unfold answer
            dsimp only
            rw [if_pos ⟨dec,x.value.trans free,fits⟩,if_neg (fun h => pick ⟨forward.1,h⟩),
              if_pos forward.2, if_pos (show seed.present cd = true from rfl)]
            rfl
          rw [writes] at path
          exact commit x code owner cost ⟨hit,decoded,free,fits⟩ path
        · exact revertPath (overflow fits) fun _ done =>
            ⟨_,_,.intro hit rfl decoded rfl (Bodies.gOverflow x.state n free (Nat.le_of_not_lt fits)),
              .revert done rfl⟩
      · exact revertPath (paid free) fun _ done =>
          ⟨_,_,.intro hit rfl decoded rfl (Bodies.gPaid x.state n free),.revert done rfl⟩
    · rw [if_neg dec] at decoded
      exact revertPath (badSize dec) fun _ done =>
        ⟨_,_,.decodingFailed hit decoded,.decodingFailed done rfl⟩
  rw [if_neg forward] at dispatch
  refine revertPath ?_ fun _ done => ⟨_,_,.noMatch dispatch,.noMatch done rfl⟩
  unfold answer
  dsimp only
  split
  · next h =>
      have long : 4 ≤ cd.size := Nat.le_trans (by decide) h.1.1
      rw [if_neg (fun e => pick ⟨long,e⟩),if_neg (fun e => forward ⟨long,e⟩)]
  · rfl

theorem refines : runtimeRefinementWithWF ownerPresent noGasBound cConfig
    (EvmBridge.codeBytes artifact.val.code) cContract :=
  .intro fun σ σ₀ g A I code size wf _ => (checked ⟨σ,σ₀,g,A,I⟩ code size wf).refinement

theorem sufficientGas (σ σ₀ : AccountMap) (g : UInt256) (A : Substate) (I : ExecutionEnv)
    (code : I.code = EvmBridge.codeBytes artifact.val.code) (size : I.calldata.size < UInt256.size)
    (owner : ownerPresent σ I) (gas : 22378 ≤ g.toNat) :
    Tx.Matched ⟨σ,σ₀,g,A,I⟩ cConfig cContract ∧
      Ethereum.EVM.Ξ σ σ₀ g A I ≠ .error .OutOfGass :=
  (checked ⟨σ,σ₀,g,A,I⟩ code size owner).enough gas

end SteleBridge.Reuse
