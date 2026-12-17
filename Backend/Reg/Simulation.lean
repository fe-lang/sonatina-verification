import Backend.Reg.Layout
import Sonatina.Sequent.Unused

/-! # Finite execution of open register blocks

The output carries the target continuation depth. The head result either
feeds a join or becomes the next iteration with the same captured registers.
A clean abort needs no post-state. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg
open Prelude Sequent Binding
universe s p e v r err q

section
variable {S : Type s} {V : S → Type v} {A : Ty S}

def index : {D : Ctx S} → Elem A D → Nat
  | _, .here => 0
  | _, .there i => index i + 1

def encodeExit (enc : Encoding V) : (D : Ctx S) → ExitVal V D → Nat × RegVal
  | [], x => PEmpty.elim x
  | A :: _, .inl x => (0,enc.val A x)
  | _ :: D, .inr x => let t := encodeExit enc D x; (t.1+1,t.2)

theorem encodeInject (enc : Encoding V) {D : Ctx S} (i : Elem A D) (x : Val V A) :
    encodeExit enc D (ExitVal.inject i x) = (index i,enc.val A x) := by
  induction i with
  | here => rfl
  | there i ih =>
    change (let t := encodeExit enc _ (ExitVal.inject i x); (t.1+1,t.2)) = _
    rw [ih]
    rfl

end

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {A B : Ty L.Base}
  {D Γ Δ Θ : Ctx L.Base} {R : Type r} {E : Type err}
  {enc : Encoding V} {ops : PureOp L V} {rt : Backend.Runtime regMachine L V R E}
  {lib : Library} {n : Nat}

def Clean (rt : Backend.Runtime regMachine L V R E) (data : Nat)
    {X : Type v} : Relational.Out R E X → Prop
  | .inl e => rt.Reverts e data
  | .inr _ => True

def Changes (rt : Backend.Runtime regMachine L V R E) (cd : Regs) (s : R) (w w' : World)
    {X : Type v} : Relational.Out R E X → Prop
  | .inl _ => True
  | .inr (_, t) => rt.Refines t cd w' ∧ rt.Change s t w w'

private theorem chain {X : Type v} {cd : Regs} {s t : R} {w m u : World}
    {z : Relational.Out R E X} (h : rt.Change s t w m) (r : Changes rt cd t m u z) :
    Changes rt cd s w u z := by
  cases z with
  | inl => trivial
  | inr => exact ⟨r.1,rt.trans h r.2⟩

def result (enc : Encoding V) (D : Ctx L.Base) (data : Nat) (w : World) :
    Relational.Out R E (ExitVal V D) → Result
  | .inl _ => .abort data
  | .inr (z,_) => .ret (encodeExit enc D z).1 (encodeExit enc D z).2 w

def Sim (enc : Encoding V) (rt : Backend.Runtime regMachine L V R E) (lib : Library)
    (body : Block) (regs : Regs) (sent : R) (f : Relational.Comp R E (ExitVal V D)) : Prop :=
  ∀ {cd out w data}, f sent out → rt.Refines sent cd w → Clean rt data out →
    ∃ g dst, Changes rt cd sent w dst out ∧
      Run lib (rt.Allowed sent) body regs w g (result (L := L) enc D data dst out)

structure Cmd (enc : Encoding V) (rt : Backend.Runtime regMachine L V R E) (ops : PureOp L V)
    (lib : Library) (n : Nat) (ns : Names Γ) (d : Command L D Γ) where
  block : Block
  sound : ∀ {regs ρ sent Q tot}, Live enc n regs ns ρ →
    Command.Verify (L := L) ops rt.spec tot (Q : _ → Type q) d ρ sent →
    Sim enc rt lib block regs sent (d.eval (ElgotModel.rel rt.machine ops) ρ)

structure Take (enc : Encoding V) (rt : Backend.Runtime regMachine L V R E) (ops : PureOp L V)
    (lib : Library) (n : Nat) (ns : Names Γ) (k : Consumer L A D Γ) where
  block : Block
  sound : ∀ {regs ρ x sent Q tot}, Live enc n regs ns ρ → regs n = enc.val A x →
    Consumer.Verify (L := L) ops rt.spec tot (Q : _ → Type q) k ρ x sent →
    Sim enc rt lib block regs sent (k.eval (ElgotModel.rel rt.machine ops) ρ x)

variable {ns : Names Θ} {p₀ : Producer L A Γ} {c : Cover Γ Δ Θ}

def jump (i : Elem A D) : Take.{s,p,e,v,r,err,q} enc rt ops lib (Γ := []) n ⟨⟩ (.covar i) :=
  ⟨.exit (index i) n,by
    intro regs ρ x sent Q tot _ eq _ cd out w data path _ _
    cases path.down.down
    refine ⟨1,w,⟨by assumption,rt.refl⟩,?_⟩
    dsimp only [result]
    rw [encodeInject, ← eq]
    exact .exit⟩

def assign {k : Consumer L A D Δ}
    (x : Operand enc ops (c.split ns).1 p₀)
    (y : Take.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).2 k) :
    Cmd.{s,p,e,v,r,err,q} enc rt ops lib n ns (.cut p₀ c k) :=
  ⟨.assign n x.expr y.block,by
    intro regs ρ sent Q tot valid ver cd out w data path ref ok
    cases ver with
    | cut h =>
      have split := valid.divide c
      obtain ⟨g,dst,ch,run⟩ := y.sound (split.2.write _) setHere h path ref ok
      refine ⟨1+g,dst,ch,.assign ?_⟩
      rw [x.sound split.1]
      exact run⟩

def request {op : L.Eff A B} {k : Consumer L B D Δ}
    (i : EffectCode enc rt lib op) (x : Operand enc ops (c.split ns).1 p₀)
    (y : Take.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).2 k) :
    Cmd.{s,p,e,v,r,err,q} enc rt ops lib n ns (.perform op p₀ c k) :=
  ⟨.request i.instr x.expr n y.block,by
    intro regs ρ sent Q tot valid ver cd out w data path ref ok
    cases ver with
    | perform pre _ next =>
      have split := valid.divide c
      let a := p₀.evalVal V ops (c.split ρ).1
      change Relational.resume (k.eval (ElgotModel.rel rt.machine ops) (c.split ρ).2)
        (rt.machine (⟨op,a⟩,sent)) out at path
      have post := rt.ev (⟨op,a⟩,sent) pre
      cases eq : rt.machine (⟨op,a⟩,sent) with
      | inl e =>
        rw [eq] at path
        cases path.down.down
        obtain ⟨g,run⟩ := i.abort cd a pre eq ok ref
        refine ⟨g,w,trivial,.stop ?_⟩
        rw [x.sound split.1]
        exact run
      | inr v =>
        obtain ⟨b,t⟩ := v
        rw [eq] at path post
        obtain ⟨j,mid,h,step,first⟩ := i.sound cd a pre eq ref
        obtain ⟨g,dst,ch,run⟩ := y.sound (split.2.write _) setHere (next b t post) path h ok
        refine ⟨j+g,dst,chain step ch,.request ?_ (runMono (rt.allowedMono step) run)⟩
        rw [x.sound split.1]
        exact first⟩

def bind {d : Command L (A :: D) Γ} {k : Consumer L A D Δ}
    (x : Cmd.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).1 d)
    (y : Take.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).2 k) :
    Cmd.{s,p,e,v,r,err,q} enc rt ops lib n ns (.join d c k) :=
  ⟨.join x.block n y.block,by
    intro regs ρ sent Q tot valid ver cd out w data
    rintro ⟨mid,path,rest⟩ ref ok
    cases ver with
    | join Mid start next =>
      have split := valid.divide c
      cases mid with
      | inl e =>
        cases rest.down.down
        obtain ⟨g,dst,ch,run⟩ := x.sound split.1 start (data := data) path ref ok
        exact ⟨1+g,dst,ch,.bypass run .stop⟩
      | inr v =>
        obtain ⟨a,s⟩ := v
        obtain ⟨g,t,h,first⟩ := x.sound split.1 start (data := data) path ref True.intro
        cases a with
        | inr z =>
          cases rest.down.down
          exact ⟨1+g,t,h,.bypass first .outer⟩
        | inl a =>
          obtain ⟨j,dst,ch,run⟩ :=
            y.sound (split.2.write _) setHere (next a s (start.run rt.ev path)) rest h.1 ok
          exact ⟨1+g+j,dst,chain h.2 ch,.join first (runMono (rt.allowedMono h.2) run)⟩⟩

def skip {d : Command L (A :: D) Γ} {k : Consumer L A D Δ}
    (x : Cmd.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).1 d)
    (dead : ∀ {ρ s t a}, d.eval (ElgotModel.rel rt.machine ops) ρ s (.inr (.inl a,t)) → False) :
    Cmd.{s,p,e,v,r,err,q} enc rt ops lib n ns (.join d c k) :=
  ⟨.skip x.block,by
    intro regs ρ sent Q tot valid ver cd out w data
    rintro ⟨mid,path,rest⟩ ref ok
    cases ver with
    | join _ start _ =>
      have split := valid.divide c
      cases mid with
      | inl e =>
        cases rest.down.down
        obtain ⟨g,dst,ch,run⟩ := x.sound split.1 start (data := data) path ref ok
        exact ⟨g,dst,ch,.skip run .stop⟩
      | inr v =>
        obtain ⟨a,s⟩ := v
        cases a with
        | inr z =>
          cases rest.down.down
          obtain ⟨g,t,h,run⟩ := x.sound split.1 start (data := data) path ref ok
          exact ⟨g,t,h,.skip run .outer⟩
        | inl _ => exact (dead path).elim⟩


private theorem feedback {k : Consumer L A (A :: D) Δ} {ks : Names Δ}
    (y : Take.{s,p,e,v,r,err,q} enc rt ops lib n ks k)
    {ρ : Env V Δ} {val : Val V A} {s : R}
    {Inv : Val V A → R → Type q}
    (step : ∀ a s, Inv a s → ∀ regs, Live enc n regs ks ρ → regs n = enc.val A a →
      Sim enc rt lib y.block regs s (k.eval (ElgotModel.rel rt.machine ops) ρ a))
    (advance : ∀ a s, Inv a s → ∀ b t, k.eval (ElgotModel.rel rt.machine ops) ρ a s
      (.inr (.inl b,t)) → Inv b t)
    (entry : Inv val s) {regs : Regs} (live : Live enc n regs ks ρ) (here : regs n = enc.val A val) :
    Sim enc rt lib (.loop n y.block) regs s
      (Relational.iter (k.eval (ElgotModel.rel rt.machine ops) ρ) val) := by
  intro cd out w data run ref clean
  let inv := fun (a : Val V A × R) (z : Relational.Out R E (ExitVal V D)) =>
    PLift (Inv a.1 a.2 → ∀ st rs, rt.Refines a.2 cd st → Live enc n rs ks ρ →
      rs n = enc.val A a.1 → Clean rt data z →
      ∃ g dst, Changes rt cd a.2 st dst z ∧ Run lib (rt.Allowed a.2) (.loop n y.block)
        rs st g (result (L := L) enc D data dst z))
  refine (Loop.elim (R := inv) ?_ ?_ run).down entry w regs ref live here clean
  · rintro ⟨a,s⟩ z path
    refine ⟨?_⟩
    intro own st rs valid caps top ok
    have good : Clean rt data (Relational.pack (A := Val V A) (.inl z)) := by
      cases z <;> exact ok
    obtain ⟨g,dst,ch,done⟩ := step a s own rs caps top path valid good
    cases z with
    | inl => exact ⟨_,dst,ch,.done done .stop⟩
    | inr => exact ⟨_,dst,ch,.done done .outer⟩
  · rintro ⟨a,s⟩ ⟨b,t⟩ z path ih
    refine ⟨?_⟩
    intro own st rs valid caps top ok
    obtain ⟨g,mid,first,body⟩ := step a s own rs caps top (data := data) path valid True.intro
    obtain ⟨j,dst,last,done⟩ :=
      ih.down (advance a s own b t path) mid _ first.1 (caps.write _) setHere ok
    exact ⟨_,dst,chain first.2 last,.again body (runMono (rt.allowedMono first.2) done)⟩

def iterate {k : Consumer L A (A :: D) Δ}
    (x : Operand enc ops (c.split ns).1 p₀)
    (y : Take.{s,p,e,v,r,err,q} enc rt ops lib n (c.split ns).2 k) :
    Cmd.{s,p,e,v,r,err,q} enc rt ops lib n ns (.loop p₀ c k) :=
  ⟨.assign n x.expr (.loop n y.block),by
    intro regs ρ sent Q tot valid ver
    have split := valid.divide c
    suffices sim : Sim enc rt lib (.loop n y.block) (setReg regs n (x.expr.eval regs)) sent
        (Relational.iter (k.eval (ElgotModel.rel rt.machine ops) (c.split ρ).2)
          (p₀.evalVal V ops (c.split ρ).1)) by
      intro cd out w data path ref ok
      obtain ⟨g,dst,h,done⟩ := sim path ref ok
      exact ⟨_,dst,h,.assign done⟩
    rw [x.sound split.1]
    cases ver with
    | loop Inv entry step =>
      exact feedback (Inv := Inv) y
        (fun v s own _ live top => y.sound live top (step v s own))
        (fun v s own _ _ path => (step v s own).run rt.ev path)
        entry (split.2.write _) setHere
    | loopCount Inv i entry step =>
      refine feedback (Inv := fun a t => (j : Nat) × Inv j a t) y ?_ ?_
        ⟨i,entry⟩ (split.2.write _) setHere
      · rintro v s ⟨j,own⟩ _ live top
        exact y.sound live top (step j v s own)
      · rintro v s ⟨j,own⟩ a t path
        have next : Prev Inv j a t := (step j v s own).run rt.ev path
        exact ⟨next.1,next.2.2⟩⟩

end Sonatina.Reg
