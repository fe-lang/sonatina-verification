import Backend.Reg.Lower

/-! # Shared register-machine subroutines

The callee receives its argument in register zero and returns through
label zero. Linking discharges a lookup equation for each callee index.
The machine saves the caller's registers across the call, so no proof
depends on the caller's register count. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg
open Prelude Sequent
universe s p e v r err i q p'

variable {L : Sig.{s,p,e}} {V : L.Base → Type v}
  {R : Type r} {E : Type err} {Id : Type i}
  {ops : PureOp L V} {rt : Backend.Runtime regMachine L V R E}
  {sig : Id → Ty L.Base × Ty L.Base} {lib : Library}

structure Entry (enc : Encoding V) (rt : Backend.Runtime regMachine L V R E)
    (T : CallTable.{s,p,e,v,r,err,i,_,_,q} (L := L) sig (@ops) rt.spec)
    (f : Id) (lib : Library) where
  compiled : Cmd.{s,p,e,v,r,err,q} enc rt ops lib 1 (indices [(sig f).1]) (T.body f)

def callEntry (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib)
    (T : CallTable (L := L) sig (@ops) rt.spec) (f : Id) (maxRegs : Option Nat := none) :
    Checked (Entry enc rt T f lib) := do
  let x ← lower enc pureC effectC (T.body f) maxRegs
  return ⟨x⟩

variable {enc : Encoding V} {T : CallTable (L := L) sig (@ops) rt.spec} {f : Id}

def Entry.block (entry : Entry enc rt T f lib) := entry.compiled.block

def Entry.emitWith (entry : Entry enc rt T f lib) (P : Ty L.Base → Ty L.Base → Type p')
    (slot : Nat) (linked : lib slot = some entry.block) :
    EffectCode (L := ⟨L.Base,P,CallOp sig⟩) enc (rt.ofCallsWith P T) lib (.call f) where
  instr := .call slot
  sound := by
    intro cd x sent y t w _ eq ref
    have path := T.path (L := L) (P := P) rt.ev f x sent
    change T.machine (L := L) (P := P) rt.ev (⟨.call f,x⟩,sent) = .inr (y,t) at eq
    rw [eq] at path
    obtain ⟨g,dst,ch,run⟩ := entry.compiled.sound (loadLive (Γ := [(sig f).1]) (enc := enc) (x,⟨⟩)) (T.verify f x sent)
      (data := 0) path ref True.intro
    exact ⟨_,dst,ch.1,ch.2,.call linked run⟩
  abort := by
    intro cd x sent e data w _ eq ok ref
    have path := T.path (L := L) (P := P) rt.ev f x sent
    change T.machine (L := L) (P := P) rt.ev (⟨.call f,x⟩,sent) = .inl e at eq
    rw [eq] at path
    obtain ⟨g,_,_,run⟩ := entry.compiled.sound (loadLive (Γ := [(sig f).1]) (enc := enc) (x,⟨⟩)) (T.verify f x sent)
      (data := data) path ref ok
    exact ⟨_,.call linked run⟩

def Entry.emit (entry : Entry enc rt T f lib) (slot : Nat)
    (linked : lib slot = some entry.block) :
    EffectCode (L := CallOp.sig sig) enc (rt.ofCalls T) lib (.call f) :=
  entry.emitWith (CallOp.sig sig).Pure slot linked

def compileCalls (P : Ty L.Base → Ty L.Base → Type p')
    (entries : (f : Id) → Entry enc rt T f lib) (index : Id → Nat)
    (linked : ∀ f, lib (index f) = some (entries f).block) :
    EffectCompiler (L := ⟨L.Base,P,CallOp sig⟩) enc (rt.ofCallsWith P T) lib
  | _,_,.call f => some ((entries f).emitWith P _ (linked f))

end Sonatina.Reg
