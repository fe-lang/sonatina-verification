import Backend.Reg.Simulation
import Sonatina.Backend.Compiler

/-! # Syntax-directed register allocation and lowering

Register n is the next free location. A consumer receives its operand
there. Only a binder extends the live register environment. Branches share
the same scratch register, and joins and loops retain their captures. -/

set_option autoImplicit false
namespace Sonatina.Reg
open Prelude Sequent Binding
universe s p e v r err q

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {A B : Ty L.Base}
  {Δ Γ Γ₁ Θ X Y Z : Ctx L.Base} {ι : Thin X Δ} {R : Type r} {E : Type err}
  {enc : Encoding V} {ops : PureOp L V} {rt : Backend.Runtime regMachine L V R E}
  {lib : Library} {n : Nat}

def checkRegs (budget : Option Nat) (required : Nat) (path : List Driver.Locus) :
    Checked Unit :=
  match budget with
  | none => .ok ()
  | some slots => if required ≤ slots then .ok () else .error ⟨path.reverse,.regLimit⟩

def Block.regs : Block → Nat
  | .assign n _ k | .request _ _ n k | .loop n k => Nat.max (n+1) k.regs
  | .branch n l r | .join l n r => Nat.max (n+1) (Nat.max l.regs r.regs)
  | .unpack n k => Nat.max (n+2) k.regs
  | .exit _ n => n+1
  | .trap => 0

/-- A register budget applies per activation. A call checks the linked
entry in its own fresh file, independent of the caller's live registers.
Nested call sites are checked when lowering their enclosing entries. -/
private def checkInstruction (lib : Library) (budget : Option Nat) (path : List Driver.Locus) :
    Instr → Checked Unit
  | .call f =>
    match lib f with
    | none => .error ⟨path.reverse,.danglingLabel⟩
    | some b => checkRegs budget b.regs path
  | .load | .store | .abort _ => .ok ()

private def branch {l : Consumer L A Γ Y} {k : Consumer L B Γ₁ Z} (u : Cover Y Z X) {c : Cover Γ Γ₁ Θ}
    {ns : Names Θ}
    (x : TakeIn.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).1 (u.thinLeft.comp ι) l)
    (y : TakeIn.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).2 (u.thinRight.comp ι) k) :
    TakeIn.{s,p,e,v,r,err,q} enc rt ops lib n ns ι (.caseSum l c u k) :=
  ⟨.branch n x.block y.block, by
    intro regs ρ a sent Q tot valid here ver cd out w data path ref ok
    have split := valid.divide c
    cases ver with
    | inl h =>
      obtain ⟨g,dst,ch,run⟩ := x.sound (split.1.write _) setHere h path ref ok
      exact ⟨_,dst,ch,.left here run⟩
    | inr h =>
      obtain ⟨g,dst,ch,run⟩ := y.sound (split.2.write _) setHere h path ref ok
      exact ⟨_,dst,ch,.right here run⟩⟩

set_option backward.match.sparseCases false in
mutual
  def consumer (pureC : PureCompiler (L := L) enc ops) (effectC : EffectCompiler enc rt lib)
      (budget : Option Nat) (path : List Driver.Locus) (n : Nat) :
      {A : Ty L.Base} → {X Γ Δ : Ctx L.Base} → (ι : Thin X Δ) → (ns : Names Γ) → (k : Consumer L A Γ X) →
      Checked (TakeIn.{s,p,e,v,r,err,q} enc rt ops lib n ns ι k)
    | _,_,_,_,_,_,.absurd => .ok ⟨.trap, fun {_ _ x _ _ _} _ _ _ => PEmpty.elim x⟩
    | _,_,_,_,ι,_,.covar => .ok (jump ι)
    | A,_,Γ,_,ι,ns,.muTilde d => do
      let x ← command pureC effectC budget (.muTilde :: path) (n+1) (Γ := A :: Γ) ι (n,ns) d
      return ⟨x.block,by
        intro regs ρ a sent Q tot valid eq ver
        cases ver with
        | muTilde h => exact x.sound ⟨Nat.lt_succ_self _,eq,valid.inc⟩ h⟩
    | _,_,_,_,ι,ns,.drop d => do
      let x ← command pureC effectC budget (.drop :: path) n ι ns d
      return ⟨x.block,by
        intro regs ρ a sent Q tot valid _ ver
        cases ver with
        | drop h => exact x.sound valid h⟩
    | _,_,_,_,ι,ns,.caseSum l c u k => do
      let x ← consumer pureC effectC budget (.caseLeft :: path) n (u.thinLeft.comp ι) (c.split ns).1 l
      let y ← consumer pureC effectC budget (.caseRight :: path) n (u.thinRight.comp ι) (c.split ns).2 k
      return branch (c := c) (ns := ns) u x y
    | _,_,_,_,ι,ns,.loop k => do
      let y ← consumer pureC effectC budget (.loop :: path) n (.keep ι) ns k
      return iterate y
    | .tensor A B,_,Γ,_,ι,ns,.splitBoth d => do
      checkRegs budget (n+2) path
      let x ← command pureC effectC budget (.split :: path) (n+2) (Γ := A :: B :: Γ) ι (n,n+1,ns) d
      return ⟨.unpack n x.block,by
        intro regs ρ a sent Q tot valid eq ver cd out w data run ref ok
        cases ver with
        | splitBoth h =>
          obtain ⟨g,dst,ch,done⟩ := x.sound (valid.unpack (.keep (.keep .nil)) a.1 a.2) h run ref ok
          exact ⟨_,dst,ch,.unpack eq done⟩⟩
    | .tensor A B,_,Γ,_,ι,ns,.splitFst d => do
      checkRegs budget (n+2) path
      let x ← command pureC effectC budget (.split :: path) (n+2) (Γ := A :: Γ) ι (n,ns) d
      return ⟨.unpack n x.block,by
        intro regs ρ a sent Q tot valid eq ver cd out w data run ref ok
        cases ver with
        | splitFst h =>
          obtain ⟨g,dst,ch,done⟩ := x.sound (valid.unpack (.keep (.skip .nil)) a.1 a.2) h run ref ok
          exact ⟨_,dst,ch,.unpack eq done⟩⟩
    | .tensor A B,_,Γ,_,ι,ns,.splitSnd d => do
      checkRegs budget (n+2) path
      let x ← command pureC effectC budget (.split :: path) (n+2) (Γ := B :: Γ) ι (n+1,ns) d
      return ⟨.unpack n x.block,by
        intro regs ρ a sent Q tot valid eq ver cd out w data run ref ok
        cases ver with
        | splitSnd h =>
          obtain ⟨g,dst,ch,done⟩ := x.sound (valid.unpack (.skip (.keep .nil)) a.1 a.2) h run ref ok
          exact ⟨_,dst,ch,.unpack eq done⟩⟩

  def command (pureC : PureCompiler (L := L) enc ops) (effectC : EffectCompiler enc rt lib)
      (budget : Option Nat) (path : List Driver.Locus) (n : Nat) :
      {X Γ Δ : Ctx L.Base} → (ι : Thin X Δ) → (ns : Names Γ) → (d : Command L Γ X) →
      Checked (CmdIn.{s,p,e,v,r,err,q} enc rt ops lib n ns ι d)
    | _,_,_,ι,ns,.cut p c k => do
      checkRegs budget (n+1) path
      let a ← producer pureC path (c.split ns).1 p
      let b ← consumer pureC effectC budget (.cut :: path) n ι (c.split ns).2 k
      return assign (c := c) (ns := ns) a b
    | _,_,_,ι,ns,.perform op p c k => do
      checkRegs budget (n+1) path
      let some i := effectC op | .error ⟨path.reverse,.unsupportedEffectOp⟩
      checkInstruction lib budget path i.instr
      let a ← producer pureC path (c.split ns).1 p
      let b ← consumer pureC effectC budget (.perform :: path) n ι (c.split ns).2 k
      return request (c := c) (ns := ns) i a b
    | _,_,_,ι,ns,.join d c u k => do
      let a ← command pureC effectC budget (.joinLeft :: path) n (.keep (u.thinLeft.comp ι)) (c.split ns).1 d
      checkRegs budget (n+1) path
      let b ← consumer pureC effectC budget (.joinRight :: path) n (u.thinRight.comp ι) (c.split ns).2 k
      return bind (c := c) (ns := ns) u a b
end

def finishIn (input : Input enc Γ) {ι : Thin X [A]} {d : Command L Γ X}
    (x : CmdIn.{s,p,e,v,r,err,q} enc rt ops lib Γ.length (indices Γ) ι d) :
    Backend.ProgramIn.{s,p,e,v,r,err,q} regMachine rt ops input.read (enc.val A) ι d where
  code := ⟨fun cd => loadRegs enc (input.read cd),x.block,lib⟩
  bound := none
  sound := by
    intro cd sent z sent' w Q tot ver path ref
    obtain ⟨g,dst,ch,run⟩ := x.sound (loadLive _) ver (data := 0) path ref True.intro
    refine ⟨g,dst,True.intro,?_,ch⟩
    cases z with
    | inl => exact run
    | inr z => exact PEmpty.elim z
  abort := by
    intro cd sent e data w Q tot ver path ok ref
    obtain ⟨g,_,_,run⟩ := x.sound (loadLive _) ver (data := data) path ref ok
    exact ⟨g,True.intro,run⟩

def lowerIn (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib) (ι : Thin X [A]) (d : Command L Γ X) (maxRegs : Option Nat) :
    Checked (CmdIn.{s,p,e,v,r,err,q} enc rt ops lib Γ.length (indices Γ) ι d) := do
  checkRegs maxRegs Γ.length []
  command pureC effectC maxRegs [] Γ.length ι (indices Γ) d

def compileIn (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib) (input : Input enc Γ) (ι : Thin X [A]) (d : Command L Γ X)
    (maxRegs : Option Nat := none) :
    Checked (Backend.ProgramIn.{s,p,e,v,r,err,q} regMachine rt ops input.read (enc.val A) ι d) := do
  let x ← lowerIn enc pureC effectC ι d maxRegs
  return finishIn input x

def finish (input : Input enc Γ) {d : Command L Γ [A]}
    (x : Cmd.{s,p,e,v,r,err,q} enc rt ops lib Γ.length (indices Γ) d) :
    Backend.Program.{s,p,e,v,r,err,q} regMachine rt ops input.read (enc.val A) d :=
  finishIn input x

def lower (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib) (d : Command L Γ [A]) (maxRegs : Option Nat) :
    Checked (Cmd.{s,p,e,v,r,err,q} enc rt ops lib Γ.length (indices Γ) d) :=
  lowerIn enc pureC effectC (.id _) d maxRegs

def compile (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib) (input : Input enc Γ) (d : Command L Γ [A])
    (maxRegs : Option Nat := none) :
    Checked (Backend.Program.{s,p,e,v,r,err,q} regMachine rt ops input.read (enc.val A) d) :=
  compileIn enc pureC effectC input (.id _) d maxRegs

def compiler (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib) (input : Input enc Γ) (maxRegs : Option Nat := none) :
    Backend.Compiler.{s,p,e,v,r,err,q,0,_,0} regMachine rt ops input.read (enc.val A) Metrics where
  target := {
    Err := Driver.Reject RegReject
    Lowered := fun d => Cmd.{s,p,e,v,r,err,q} enc rt ops lib Γ.length (indices Γ) d
    lower := fun d => lower enc pureC effectC d maxRegs
    finish := fun p => .ok (finish input p).code
    measure := fun _ code => ⟨code.main.size,Nat.max Γ.length code.main.regs⟩ }
  bound := fun _ => none
  certify := by
    intro a
    obtain ⟨p,_,eq,_⟩ := a.valid
    exact ⟨⟨finish input p,Except.ok.inj eq,rfl⟩⟩

end Sonatina.Reg
