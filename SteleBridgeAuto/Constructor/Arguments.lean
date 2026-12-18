import SteleBridge.Ingested
import SteleBridge.Elab

/-! # Exact word windows in Solidity constructor deployment

These are consequences of successful encoding. Constructor inputs never
need a hypothesis that the client supplied canonical words.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Creation
open Ethereum Stele ABI

abbrev u256 : ABIType := .elem (.int (.uint ⟨256, by decide⟩))
abbrev Fits (i : Int) : Prop := 0 ≤ i ∧ i < Int.ofNat (EVM.twoPow 256)

variable {n : Nat} {head bs : List UInt8} {args : List Value} {tys : List ABIType}

theorem uint_head (h : encodeABIValuesFrom? (u256 :: tys) args n head [] = some bs) :
    ∃ i xs, args = .int i :: xs ∧ Fits i ∧
      encodeABIValuesFrom? tys xs n (head ++ (EVM.word i.toNat).toBytesBE) [] = some bs := by
  rw [encodeABIValuesFrom?.eq_def] at h
  rcases args with _|⟨a,xs⟩
  · contradiction
  change (do
    let val ← encodeABIValue? u256 a
    encodeABIValuesFrom? tys xs n (head ++ val) []) = some bs at h
  cases a <;> simp [u256,encodeABIValue?.eq_def,encodeABIWord?.eq_def] at h
  split at h
  · rename_i i ok
    exact ⟨i,xs,rfl,ok,by simpa using h⟩
  · simp at h

theorem addr_head (h : encodeABIValuesFrom? (.elem .address :: tys) args n head [] = some bs) :
    ∃ a : AccountAddress, ∃ xs, args = .address a :: xs ∧
      encodeABIValuesFrom? tys xs n (head ++ (EVM.word a).toBytesBE) [] = some bs := by
  rw [encodeABIValuesFrom?.eq_def] at h
  rcases args with _|⟨a,xs⟩
  · contradiction
  change (do
    let val ← encodeABIValue? (.elem .address) a
    encodeABIValuesFrom? tys xs n (head ++ val) []) = some bs at h
  cases a <;> simp [encodeABIValue?.eq_def,encodeABIWord?.eq_def] at h
  exact ⟨_,xs,rfl,h⟩

theorem bool_head (h : encodeABIValuesFrom? (.elem .bool :: tys) args n head [] = some bs) :
    ∃ b : Bool, ∃ xs, args = .bool b :: xs ∧
      encodeABIValuesFrom? tys xs n (head ++ EVM.Word.toBytesBE b.toUInt256) [] = some bs := by
  rw [encodeABIValuesFrom?.eq_def] at h
  rcases args with _|⟨a,xs⟩
  · contradiction
  change (do
    let val ← encodeABIValue? (.elem .bool) a
    encodeABIValuesFrom? tys xs n (head ++ val) []) = some bs at h
  cases a <;> simp [encodeABIValue?.eq_def,encodeABIWord?.eq_def] at h
  exact ⟨_,xs,rfl,h⟩

open private bytesBE from SteleBridge.ABI
open private params_ok from SteleBridge.Ingested

abbrev Parameter := Frontend.Stele.Param
abbrev readParam (p : Stele.Param) : Except String Parameter := do
  return ⟨p.name, ← Ingest.abi p.ty⟩

inductive Values (bytes : List UInt8) : Nat → List Parameter → List Stele.Value → Prop
  | nil {off} : Values bytes off [] []
  | cons {p : Parameter} {x ps xs off} :
      Elab.Represents p.ty (Sonatina.readBE 32 (bytes.drop off)) x →
      Values bytes (off+32) ps xs → Values bytes off (p::ps) (x::xs)

private theorem scalar_head {p : Parameter}
    (h : encodeABIValuesFrom? (Decode.scalar p.ty :: tys) args n head [] = some bs) :
    ∃ y xs k, args = y :: xs ∧ Elab.Represents p.ty k y ∧
      encodeABIValuesFrom? tys xs n (head ++ Sonatina.beBytes 32 k) [] = some bs := by
  cases e : p.ty <;> rw [e] at h
  · obtain ⟨i,xs,rfl,hi,ok⟩ := uint_head h
    have val : (i.toNat : Int) = i := Int.toNat_of_nonneg hi.1
    have small : i.toNat < Sonatina.wordMod := (Int.toNat_lt_toNat (show (0 : Int) < Int.ofNat (EVM.twoPow 256) by decide)).mpr hi.2
    rw [bytesBE _ small] at ok
    exact ⟨_,_,_,rfl,⟨small,by rw [Decode.unpack,val]⟩,ok⟩
  · obtain ⟨b,xs,rfl,ok⟩ := bool_head h
    cases b
    · exact ⟨_,_,0,rfl,⟨by decide,rfl⟩,by rw [← bytesBE 0 (by decide)]; exact ok⟩
    · exact ⟨_,_,1,rfl,⟨by decide,rfl⟩,by rw [← bytesBE 1 (by decide)]; exact ok⟩
  · obtain ⟨a,xs,rfl,ok⟩ := addr_head h
    have valid : a.val < 2^160 := a.isLt
    have small : a.val < Sonatina.wordMod := valid.trans (by decide)
    rw [bytesBE _ small] at ok
    refine ⟨_,_,_,rfl,⟨small,?_⟩,ok⟩
    rw [Decode.unpack,if_pos valid]
    exact congrArg (fun v => some (Stele.Value.address v)) (Fin.ext (Nat.mod_eq_of_lt valid))

private theorem values_ok (ps : List Parameter)
    (h : encodeABIValuesFrom? (ps.map (Decode.scalar ∘ Frontend.Stele.Param.ty)) args n head [] = some bs) :
    Values bs head.length ps args ∧ bs.length = head.length + 32 * ps.length ∧
      args.length = ps.length ∧ ∃ t, bs = head ++ t := by
  induction ps generalizing args head with
  | nil =>
    rw [encodeABIValuesFrom?.eq_def] at h
    cases args
    · change some (head ++ []) = some bs at h
      simp at h
      subst bs
      exact ⟨.nil,by simp,rfl,[],by simp⟩
    · contradiction
  | cons p ps ih =>
    obtain ⟨y,xs,k,rfl,rep,ok⟩ := scalar_head (p := p) h
    obtain ⟨rest,len,ar,t,eq⟩ := ih ok
    rw [List.length_append,Sonatina.length_beBytes] at len rest
    refine ⟨.cons ?_ rest,by rw [List.length_cons]; omega,congrArg Nat.succ ar,_,eq.trans (List.append_assoc ..)⟩
    rw [eq,List.append_assoc,List.drop_left,Sonatina.readBE_beBytes_append,Nat.mod_eq_of_lt (show k < 256^32 from rep.1)]
    exact rep

theorem args_ok {ps : List Stele.Param} {params : List Parameter} {init deployed : ByteArray}
    (parsed : ps.mapM readParam = .ok params)
    (enc : genSolidityConstructorDeployment ps init args = some deployed) :
    ∃ b : ByteArray, deployed = init ++ b ∧ b.size = 32 * params.length ∧
      ps.map Stele.Param.name = params.map Frontend.Stele.Param.name ∧
      args.length = ps.length ∧ Values b.data.toList 0 params args := by
  obtain ⟨names,types⟩ := params_ok parsed
  simp [genSolidityConstructorDeployment,encodeABIValues?,Option.bind_eq_some_iff,
    types] at enc
  obtain ⟨bs,⟨_,_,h⟩,rfl⟩ := enc
  obtain ⟨vs,size,ar,_⟩ := values_ok params h
  have ln := congrArg List.length names
  simp only [List.length_map] at ln
  exact ⟨bs.toByteArray,rfl,by simpa using size,names,ar.trans ln.symm,by simpa using vs⟩

end SteleBridge.Creation
