import Backend.Reg.Simulation
import Sonatina.Backend.Compiler

/-! # Syntax-directed register allocation and lowering

Register n is the next free location. A consumer receives its operand
there. Only a binder extends the live register environment. Branches share
the same scratch register, and joins and loops retain their captures. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg
open Prelude Sequent Binding
universe s p e v r err q

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {A B : Ty L.Base}
  {D Γ Δ Θ : Ctx L.Base} {R : Type r} {E : Type err}
  {enc : Encoding V} {ops : PureOp L V} {rt : Backend.Runtime regMachine L V R E}
  {lib : Library} {n : Nat}

private def enough (budget : Option Nat) (required : Nat) (path : List Driver.Locus) :
    Checked Unit :=
  match budget with
  | none => .ok ()
  | some slots => if required ≤ slots then .ok () else .error ⟨path.reverse,.regLimit⟩

def Block.regs : Block → Nat
  | .assign n _ k | .request _ _ n k | .loop n k => Nat.max (n+1) k.regs
  | .branch n l r | .join l n r => Nat.max (n+1) (Nat.max l.regs r.regs)
  | .unpack n k => Nat.max (n+2) k.regs
  | .exit _ n => n+1
  | .skip b => b.regs
  | .trap => 0

/-- A register budget applies per activation. A call checks the linked
entry in its own fresh file, independent of the caller's live registers.
Nested call sites are checked when lowering their enclosing entries. -/
private def checkInstruction (lib : Library) (budget : Option Nat) (path : List Driver.Locus) :
    Instr → Checked Unit
  | .call f =>
    match lib f with
    | none => .error ⟨path.reverse,.danglingLabel⟩
    | some b => enough budget b.regs path
  | .load | .store | .abort _ => .ok ()

private def branch {l : Consumer L A D Γ} {k : Consumer L B D Δ} {c : Cover Γ Δ Θ}
    {ns : Names Θ}
    (x : Take.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).1 l)
    (y : Take.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).2 k) :
    Take.{s,p,e,v,r,err,q} enc rt ops lib n ns (.caseSum l c k) :=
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
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (ns : Names Γ) → (k : Consumer L A D Γ) →
      Checked (Take.{s,p,e,v,r,err,q} enc rt ops lib n ns k)
    | _,_,_,_,.absurd => .ok ⟨.trap, fun {_ _ x _ _ _} _ _ _ => PEmpty.elim x⟩
    | _,_,_,_,.covar i => .ok (jump i)
    | A,_,Γ,ns,.muTilde d => do
      let x ← command pureC effectC budget (.muTilde :: path) (n+1) (Γ := A :: Γ) (n,ns) d
      return ⟨x.block,by
        intro regs ρ a sent Q tot valid eq ver
        cases ver with
        | muTilde h => exact x.sound ⟨Nat.lt_succ_self _,eq,valid.inc⟩ h⟩
    | _,_,_,ns,.drop d => do
      let x ← command pureC effectC budget (.drop :: path) n ns d
      return ⟨x.block,by
        intro regs ρ a sent Q tot valid _ ver
        cases ver with
        | drop h => exact x.sound valid h⟩
    | _,_,_,ns,.caseSum l c k => do
      let x ← consumer pureC effectC budget (.caseLeft :: path) n (c.split ns).1 l
      let y ← consumer pureC effectC budget (.caseRight :: path) n (c.split ns).2 k
      return branch (c := c) (ns := ns) x y
    | _,_,_,ns,.split mask d => do
      enough budget (n+2) path
      let x ← command pureC effectC budget (.split :: path) (n+2)
        (All.append (mask.select (n,n+1,⟨⟩)) ns) d
      return ⟨.unpack n x.block,by
        intro regs ρ a sent Q tot valid eq ver cd out w data run ref ok
        cases ver with
        | split h =>
          obtain ⟨g,dst,ch,done⟩ := x.sound (valid.unpack mask a.1 a.2) h run ref ok
          exact ⟨_,dst,ch,.unpack eq done⟩⟩

  def command (pureC : PureCompiler (L := L) enc ops) (effectC : EffectCompiler enc rt lib)
      (budget : Option Nat) (path : List Driver.Locus) (n : Nat) :
      {D Γ : Ctx L.Base} → (ns : Names Γ) → (d : Command L D Γ) →
      Checked (Cmd.{s,p,e,v,r,err,q} enc rt ops lib n ns d)
    | _,_,ns,.cut p c k => do
      enough budget (n+1) path
      let a ← producer pureC path (c.split ns).1 p
      let b ← consumer pureC effectC budget (.cut :: path) n (c.split ns).2 k
      return assign (c := c) (ns := ns) a b
    | _,_,ns,.loop p c k => do
      enough budget (n+1) path
      let a ← producer pureC path (c.split ns).1 p
      let b ← consumer pureC effectC budget (.loop :: path) n (c.split ns).2 k
      return iterate (c := c) (ns := ns) a b
    | _,_,ns,.perform op p c k => do
      enough budget (n+1) path
      let some i := effectC op | .error ⟨path.reverse,.unsupportedEffectOp⟩
      checkInstruction lib budget path i.instr
      let a ← producer pureC path (c.split ns).1 p
      let b ← consumer pureC effectC budget (.perform :: path) n (c.split ns).2 k
      return request (c := c) (ns := ns) i a b
    | _,_,ns,.join d c k => do
      let a ← command pureC effectC budget (.joinLeft :: path) n (c.split ns).1 d
      match noHead rt.machine ops d with
      | some dead => return skip (c := c) (ns := ns) (k := k) a dead.down
      | none =>
        enough budget (n+1) path
        let b ← consumer pureC effectC budget (.joinRight :: path) n (c.split ns).2 k
        return bind (c := c) (ns := ns) a b
end

def finish (input : Input enc Γ) {d : Command L [A] Γ}
    (x : Cmd.{s,p,e,v,r,err,q} enc rt ops lib Γ.length (indices Γ) d) :
    Backend.Program.{s,p,e,v,r,err,q} regMachine rt ops input.read (enc.val A) d where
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

def lower (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib) (d : Command L [A] Γ) (maxRegs : Option Nat) :
    Checked (Cmd.{s,p,e,v,r,err,q} enc rt ops lib Γ.length (indices Γ) d) := do
  enough maxRegs Γ.length []
  command pureC effectC maxRegs [] Γ.length (indices Γ) d

def compile (enc : Encoding V) (pureC : PureCompiler (L := L) enc ops)
    (effectC : EffectCompiler enc rt lib) (input : Input enc Γ) (d : Command L [A] Γ)
    (maxRegs : Option Nat := none) :
    Checked (Backend.Program.{s,p,e,v,r,err,q} regMachine rt ops input.read (enc.val A) d) := do
  let x ← lower enc pureC effectC d maxRegs
  return finish input x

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
