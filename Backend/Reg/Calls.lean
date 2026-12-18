import Backend.Reg.Lower

/-! # Shared register-machine subroutines

The callee receives its argument in register zero and returns through
label zero. Linking discharges a lookup equation for each callee index.
The machine saves the caller's registers across the call, so no proof
depends on the caller's register count. -/

set_option autoImplicit false
namespace Sonatina.Reg
open Prelude Sequent
universe s p e v r err i q p'

variable {L : Sig.{s,p,e}} {V : L.Base → Type v}
  {R : Type r} {E : Type err} {Id : Type i}
  {ops : PureOp L V} {rt : Backend.Runtime regMachine L V R E}
  {sig : Id → Ty L.Base × Ty L.Base} {lib : Library}

structure Entry (enc : Encoding V) (rt : Backend.Runtime regMachine L V R E)
    (T : CallTable.{s,p,e,v,r,err,i,_,_,q,_} (L := L) sig (@ops) rt.spec)
    (f : Id) (lib : Library) where
  compiled : TakeIn.{s,p,e,v,r,err,q} enc rt ops lib (Γ := []) 0 ⟨⟩ (T.body f).thinΔ
    (CallTable.bindArg (T.body f).thinΓ (T.body f).term)

def callEntry (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib)
    (T : CallTable (L := L) sig (@ops) rt.spec) (f : Id) (maxRegs : Option Nat := none) :
    Checked (Entry enc rt T f lib) := do
  checkRegs maxRegs 1 []
  let x ← consumer pureC effectC maxRegs [] 0 (Γ := []) (T.body f).thinΔ ⟨⟩
    (CallTable.bindArg (T.body f).thinΓ (T.body f).term)
  return ⟨x⟩

variable {enc : Encoding V} {T : CallTable (L := L) sig (@ops) rt.spec} {f : Id}

def Entry.block (entry : Entry enc rt T f lib) := entry.compiled.block

def Entry.emitWith (run : T.Provider rt.machine) (entry : Entry enc rt T f lib) (P : Ty L.Base → Ty L.Base → Type p')
    (slot : Nat) (linked : lib slot = some entry.block) :
    EffectCode (L := ⟨L.Base,P,CallOp sig⟩) enc (rt.ofCallsWith P T run) lib (.call f) where
  instr := .call slot
  sound := by
    intro cd x sent y t w pre eq ref
    have path := CallTable.enterPath (L := L) (m := rt.machine) (ops := @ops) (x := x) (T.body f).thinΓ (run.path f x sent)
    change run.machine (⟨.call f,x⟩,sent) = .inr (y,t) at eq
    rw [eq] at path
    obtain ⟨g,dst,ch,run⟩ := entry.compiled.sound
      (regs := setReg (fun _ => .unit) 0 (enc.val _ x)) True.intro setHere
      (CallTable.enter (L := L) (ops := @ops) (r := rt.spec) (x := x) (T.body f).thinΓ (T.verify f x sent pre))
      (data := 0) path ref True.intro
    exact ⟨_,dst,ch.1,ch.2,.call linked run⟩
  abort := by
    intro cd x sent e data w pre eq ok ref
    have path := CallTable.enterPath (L := L) (m := rt.machine) (ops := @ops) (x := x) (T.body f).thinΓ (run.path f x sent)
    change run.machine (⟨.call f,x⟩,sent) = .inl e at eq
    rw [eq] at path
    obtain ⟨g,_,_,run⟩ := entry.compiled.sound
      (regs := setReg (fun _ => .unit) 0 (enc.val _ x)) True.intro setHere
      (CallTable.enter (L := L) (ops := @ops) (r := rt.spec) (x := x) (T.body f).thinΓ (T.verify f x sent pre))
      (data := data) path ref ok
    exact ⟨_,.call linked run⟩

def Entry.emit (run : T.Provider rt.machine) (entry : Entry enc rt T f lib) (slot : Nat)
    (linked : lib slot = some entry.block) :
    EffectCode (L := CallOp.sig sig) enc (rt.ofCalls T run) lib (.call f) :=
  entry.emitWith run (CallOp.sig sig).Pure slot linked

def compileCalls (run : T.Provider rt.machine) (P : Ty L.Base → Ty L.Base → Type p')
    (entries : (f : Id) → Entry enc rt T f lib) (index : Id → Nat)
    (linked : ∀ f, lib (index f) = some (entries f).block) :
    EffectCompiler (L := ⟨L.Base,P,CallOp sig⟩) enc (rt.ofCallsWith P T run) lib
  | _,_,.call f => some ((entries f).emitWith run P _ (linked f))

end Sonatina.Reg
