import SteleBridge.Scope
import Ethereum.Theory.ReturnDataBound

/-! # Reconstructing the account view at each external call -/
set_option autoImplicit false
namespace SteleBridge.Elab

open Sonatina Frontend.Stele EvmBridge

/-- Only the argument bytes are encoded for a typed call. The raw call
form supplies an empty buffer without the four-byte selector. -/
structure Request where
  kind : CallKind
  target : Ethereum.AccountAddress
  amount : Nat
  data : ByteArray
  payable : kind = .call ∨ amount = 0
  bounded : data.size < wordMod

def Request.Via (r : Request) (e : EVM.State) (ok : Bool) (dst : EVM.State)
    (data : ByteArray) : Prop :=
  match r.kind with
  | .call => Stele.callViaEVM e r.target r.amount r.data (ok,dst,data) true
  | .staticcall => Stele.callViaEVM e r.target r.amount r.data (ok,dst,data) false
  | .delegatecall => Stele.delegateCallViaEVM e r.target r.data (ok,dst,data)

private theorem wordOfNat (a : Nat) : EVM.wordOfInt a = Ethereum.UInt256.ofNat a := by
  rw [EVM.wordOfInt,if_neg (by omega)]
  rfl

noncomputable def Request.send (r : Request) (t : Script) (e : EVM.State) (i gas : Nat) :=
  t.send e.σ₀ e.executionEnv i (hostKind r.kind)
    ⟨gas,r.target.val,r.amount,r.data.data.toList⟩ e.accountMap

private theorem Request.sound (r : Request) (t : Script) (e : EVM.State) (i gas : Nat) :
    ∃ ok dst data, r.Via e ok dst data ∧ data.size < wordMod ∧
      r.send t e i gas = reply e.executionEnv.codeOwner dst.accountMap ok data ∧
      dst.executionEnv = e.executionEnv ∧ dst.σ₀ = e.σ₀ := by
  unfold send Script.send
  have toAddr := Ethereum.AccountAddress.ofUInt256_ofNat r.target
  simp only [toAddr]
  split
  · rename_i made
    generalize step : Ethereum.EVM.Θ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = result
    obtain ⟨σ,g,sub,ok,data⟩ := result
    refine ⟨ok,{e with accountMap := σ, substate := sub},data,?_,?_,rfl,rfl,rfl⟩
    · rcases r with ⟨kind,target,amt,bs,pay,_⟩
      cases kind
      · exact Stele.callViaEVM.callMade (wordOfNat amt).symm ⟨_,_,step.symm⟩ rfl made.1 made.2
      · exact Stele.callViaEVM.callMade (wordOfNat amt).symm ⟨_,_,step.symm⟩ rfl made.1 made.2
      · have zero := pay.resolve_left (by decide)
        subst amt
        exact Stele.delegateCallViaEVM.callMade ⟨_,_,step.symm⟩ rfl made.2
    · exact Ethereum.EVM.theta_output_size_lt_uint256 step r.bounded
  · rename_i skipped
    refine ⟨false,e.addAccessedAccount r.target,ByteArray.empty,?_,by decide,rfl,rfl,rfl⟩
    rcases r with ⟨kind,target,amt,bs,pay,_⟩
    cases kind
    · exact Stele.callViaEVM.callNotMade rfl rfl (by rw [wordOfNat]; exact skipped)
    · exact Stele.callViaEVM.callNotMade rfl rfl (by rw [wordOfNat]; exact skipped)
    · have zero := pay.resolve_left (by decide)
      subst amt
      exact Stele.delegateCallViaEVM.callNotMade rfl rfl
        (not_ne_iff.mp fun ne => skipped ⟨Nat.zero_le _,ne⟩)

variable {u : Site} {l : Data} {e : EVM.State} {t : State}

theorem Aligned.resume (h : Aligned u l e t) {dst : EVM.State} {ok : Bool} {bs : ByteArray}
    (env : dst.executionEnv = e.executionEnv) (orig : dst.σ₀ = e.σ₀) :
    Aligned u l dst (t.next (response (reply e.executionEnv.codeOwner dst.accountMap ok bs))) := by
  rw [h.env]
  refine ⟨h.clean,env.trans h.env,h.fields,h.hash,?_,h.immutable,h.readImm,
    ⟨orig.trans h.input.1,h.input.2.1,?_⟩,h.procedures⟩
  · unfold Site.memory
    simp only [State.next,response,reply,decode_encodeToken]
    exact ExactAccount.entry _ _
  · funext f
    simp only [State.next,response,reply,decode_encodeToken,h.input.2.2]
    cases f <;> try rfl
    cases a : dst.accountMap.get? u.x.I.codeOwner <;>
      simp only [SonatinaExamples.Stele.envData,TxData,a,Option.elim]
    · rfl
    · rename_i acc
      exact wrap256_of_lt acc.balance.val.isLt

def resultWords (ok : Bool) (bs : ByteArray) : Nat × Nat × Nat :=
  (if ok then 1 else 0, bs.size, if bs.size < 32 then 0 else readBE 32 bs.data.toList)

open Sonatina.Sequent

variable {n : Nat} {info : CallInfo n} {x : Val V (.tensor Pair (Args n))}

noncomputable def makeRequest (info : CallInfo n) (x : Val V (.tensor Pair (Args n)))
    (pay : info.kind = .call ∨ (show Nat from x.1.2) = 0)
    (bounded : (payload info.selector (Args.words n x.2)).length < wordMod) : Request where
  kind := info.kind
  target := .ofNat x.1.1
  amount := x.1.2
  data := ⟨(payload info.selector (Args.words n x.2)).toArray⟩
  payable := pay
  bounded := by simpa only [ByteArray.size,List.size_toArray] using bounded

theorem Aligned.interact (h : Aligned u l e t)
    (pay : info.kind = .call ∨ (show Nat from x.1.2) = 0)
    (bounded : (payload info.selector (Args.words n x.2)).length < wordMod) :
    ∃ ok dst data, (makeRequest info x pay bounded).Via e ok dst data ∧ data.size < wordMod ∧
      Aligned u l dst (t.message info x).2 ∧ (t.message info x).1 = resultWords ok data := by
  let r := makeRequest info x pay bounded
  let gas := wrap256 (t.aux.host.gas t.aux.index t.account)
  have sent : t.message info x =
      let ans := response (r.send (script u.x) e (t.aux.index+1) gas)
      ((if ans.success then 1 else 0, wrap256 ans.size, if wrap256 ans.size < 32 then 0 else wrap256 ans.word),
        t.next ans) := by
    have eq : AccountViewMap u.x.I.codeOwner (hostView t.account) = e.accountMap := recoverMap h.store
    have amount : (if info.kind == .call then (show Nat from x.1.2) else 0) = x.1.2 := by
      rcases pay with a|b
      · rw [a]; rfl
      · split; · rfl
        · exact b.symm
    simp only [State.message,h.input.2.1,sourceHost,session,Script.host,eq,hostRequest,
      amount,Request.send,makeRequest,r,h.env,h.input.1,gas]
    rfl
  obtain ⟨ok,dst,data,via,small,fired,env,orig⟩ :=
    r.sound (script u.x) e (t.aux.index+1) gas
  refine ⟨ok,dst,data,via,small,?_⟩
  rw [sent,fired]
  refine ⟨h.resume env orig,?_⟩
  simp only [response,reply,resultWords,Array.length_toList,
    ByteArray.size,wrap256_of_lt (show data.data.size < wordMod from small),wrap256_of_lt (readBE_lt 32 data.data.toList)]
  rfl

end SteleBridge.Elab
