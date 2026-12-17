import Backend.Evm.Lower.Requests
import Backend.Evm.Lower.Program

set_option autoImplicit false
set_option genInjectivity false

universe u p e r err b q

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}
  {R : Type r} {E : Type err} {rt : Runtime L R E} {ops : PureOp L V}
  {code : List Opcode} {cd : CallData} {pc stop n m g h : Nat} {b : Option Nat}
  {allowed : Access → Prop} {st midSt dst : World} {s t F : List Nat}

private def resume {α β : Type} (k : β → Search α) : Option β → Search α
  | none => .done none
  | some x => .more fun _ => k x

private def request {α : Type} {op : L.Eff A B}
    {p : Producer L A Γ} {w : Cover Γ Δ Θ} {k : Consumer L B D Δ} {ex : Exits h D}
    (arg : Feed ops p w h) (u : EffectCode rt op (height h Δ))
    (next : (Taken.{u,p,e,r,err,q} rt ops ex k → Search α) → Search α)
    (done : Lowered.{u,p,e,r,err,q} rt ops ex (.perform op p w k) → Search α) : Search α :=
  match u.reply with
  | .returning code gas sound never =>
    .more fun _ => next fun c => .more fun _ => done (returning arg code gas sound never c)
  | .abort body gas sound =>
    .more fun _ => done (aborting arg body gas sound)

/-! Every descent and resumption returns control to the trampoline. The
exit stack is extended only when entering a join or a loop body. -/
mutual
  def consumer {α : Type} (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h D) →
      (k : Consumer L A D Γ) → Bool →
      (Taken.{u,p,e,r,err,q} rt ops ex k → Search α) → Search α
    | _, _, _, _, ex, .covar i, adj, done =>
      resume (fun x => done ⟨x.block,by
        intro F hf ρ a sent Q tot v
        exact Implements.pure (fun cd t st allowed => x.sound F hf a cd t st allowed)⟩)
        (transfer w ex i adj)
    | _, _, _, _, _, .absurd, _, done =>
      .more fun _ => done ⟨⟨[],none,revertCode,some 4⟩,by
        intro F hf ρ a; exact PEmpty.elim a⟩
    | _, _, _, _, ex, .split mask d, adj, done => .more fun _ =>
      command compiler effects w ex d adj fun x => resume done (unpack mask x)
    | _, _, _, _, ex, .muTilde d, adj, done => .more fun _ =>
      command compiler effects w ex d adj fun x => .more fun _ => done (receive x)
    | _, _, _, _, ex, .drop d, adj, done => .more fun _ =>
      command compiler effects w ex d adj fun x => resume done (discard x)
    | _, _, _, _, ex, .caseSum l c r, adj, done => .more fun _ =>
      consumer compiler effects w ex l false fun x => .more fun _ =>
        consumer compiler effects w ex r adj fun y => resume done (choice w x c y)

  def command {α : Type} (compiler : PureCompiler (L := L) ops)
      (effects : EffectCompiler rt) (w : Fin 32) :
      {D Γ : Ctx L.Base} → {h : Nat} → (ex : Exits h D) → (d : Command L D Γ) →
      Bool → (Lowered.{u,p,e,r,err,q} rt ops ex d → Search α) → Search α
    | _, _, h, ex, .cut p c k, adj, done => .more fun _ =>
      consumer compiler effects w ex k adj fun target => .more fun _ =>
        producer compiler p c h fun x => .more fun _ => done (cut x target)
    | _, _, _, ex, .join (Δ := Δ) d c k, adj, done => .more fun _ =>
      command compiler effects w (.push Δ ex) d true fun x => .more fun _ =>
        consumer compiler effects w ex k adj fun y => resume done (joinCut c x y)
    | _, _, h, ex, .loop (Δ := Δ) p c k, _, done => .more fun _ =>
      consumer compiler effects w (.push Δ ex) k false fun x => .more fun _ =>
        producer compiler p c h fun arg => resume done (iterate arg x)
    | _, _, h, ex, .perform (Δ := Δ) op p c k, adj, done =>
      match effects op (height h Δ) with
      | none => .done none
      | some u => .more fun _ => producer compiler p c h fun arg =>
        request arg u (consumer compiler effects w ex k adj) done
end

def compileTo (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L [A] Γ) (rc : ReturnCode A) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d rc.encode) := do
  let x ← (command compiler effects w (.last rc) d false (fun x => .done (some x))).run
  close rt ops input d rc x

def compileRel (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L [.base a] Γ) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  compileTo compiler effects w input d .word

def compileUnit (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (w : Fin 32) (input : Input Γ) (d : Command L [.one] Γ) :
    Option (StateProgram.{u,p,e,r,err,q} rt ops input d) :=
  compileTo compiler effects w input d .unit

end Sonatina.Typed.Lower
