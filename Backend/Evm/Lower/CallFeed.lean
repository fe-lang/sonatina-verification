import Backend.Evm.Lower.Read

/-! # Compact operands for a shared entry

The return offset occupies one physical word above the input stack.
Gather the producer's inputs over that word and evaluate with the offset
and the continuation's inputs in the protected suffix. -/

set_option autoImplicit false
universe u p e
namespace Sonatina.Typed.Lower
open Prelude Binding Sequent

variable {L : Sig.{u,p,e}} {ops : PureOp L V} {A : Ty L.Base}
  {Γ Γ₁ Θ : Ctx L.Base} {h : Nat}

structure CallFeed (ops : PureOp L V) (p : Producer L A Γ) (c : Cover Γ Γ₁ Θ) (h : Nat) where
  code : Closed (height h Θ + 1) (height h Γ₁ + 1 + width A)
  gas : Nat
  sound : ∀ cd {F : List Nat}, F.length = h → ∀ (ρ : Env V Θ) (ret : Nat),
    Runs code cd (ret :: (stack ρ ++ F))
      (enc A (p.evalVal V ops (c.split ρ).1) ++ (ret :: (stack (c.split ρ).2 ++ F))) gas

private def CallFeed.make {p : Producer L A Γ} {c : Cover Γ Γ₁ Θ}
    (g : Gather c h 1) (x : Feed ops p (Cover.allRight Γ).flip (height h Γ₁ + 1)) :
    CallFeed ops p c h := by
  have e : ctxWidth Γ + 1 + height h Γ₁ = height (height h Γ₁ + 1) Γ := by
    rw [heightWidth _ Γ, Nat.add_right_comm (ctxWidth Γ), Nat.add_comm (ctxWidth Γ),
      Nat.add_right_comm (height h Γ₁)]
  refine ⟨(cast (congr (congrArg Closed rfl) e) g.code).before x.code, g.gas + x.gas, ?_⟩
  intro cd F hf ρ ret _ _ _ world placed
  have len := congrArg Nat.succ (heightLen hf (c.split ρ).2)
  have eval : Runs _ _ _ _ _ := x.sound cd (F := ret :: (stack (c.split ρ).2 ++ F)) len
    (c.split ρ).1
  rw [Sep.splitFlip, Cover.splitAllRight] at eval
  exact Runs.then (Runs.reindex (g.sound cd (p := [ret]) hf rfl ρ) rfl e) eval world placed

def callFeed {α : Type} (path : Trail) (compiler : PureCompiler (L := L) ops)
    (p : Producer L A Γ) (c : Cover Γ Γ₁ Θ) (h : Nat)
    (done : CallFeed ops p c h → Search α) : Search α :=
  resume path .stackReach (fun g =>
    producer path compiler p (.compact (Cover.allRight Γ).flip (height h Γ₁ + 1)) fun x =>
      .more fun _ => done (CallFeed.make g x)) (gather c h 1)

end Sonatina.Typed.Lower
