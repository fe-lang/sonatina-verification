import Sonatina.Dialects

/-! # Closed scalar procedures

An acyclic callee over arithmetic and abort has a total certificate for
every input. Its state is unit, so a returning call preserves the complete
caller world, including any live static permission. -/

set_option autoImplicit false
namespace Frontend.Stele
open Sonatina Sonatina.Sequent Sonatina.Binding Prelude

abbrev W : Sequent.Ty Unit := .base ()
abbrev V (_ : Unit) := Nat
abbrev types (n : Nat) (_ : Fin n) := (W,W)
abbrev Leaf : Sig := ⟨Unit, WordArith (), Abort⟩

structure Procedure where
  body : BiThinned (Command Leaf) [W] [W]
  finite : body.term.isAcyclic

namespace Procedure

def ops : PureOp Leaf V := WordArith.nat (V := V) (w := ()) rfl

abbrev spec := Container.DepPoly.trivial.{_,_,0,0} ((Eff Leaf.Base Leaf.Eff V).runtime Unit Unit)
def machine : Container.Machine (Eff Leaf.Base Leaf.Eff V) Unit Unit := fun _ => .inl ()
def evidence : Container.Evidence spec machine := fun _ _ => ⟨⟩

def result (p : Procedure) (x : Nat) : Relational.Out Unit Unit Nat :=
  CallTable.reply (machine.run (@Command.evalFreeIn Leaf _ _ V (@ops) _ p.body.thinΔ p.body.term p.finite
    (p.body.thinΓ.select (x,⟨⟩))) ())

def path (p : Procedure) (x : Nat) :
    p.body.term.evalIn (ElgotModel.rel machine ops) p.body.thinΔ
      (p.body.thinΓ.select (x,⟨⟩)) () (CallTable.exit (p.result x)) := by
  let out : Relational.Out Unit Unit (Nat ⊕ PEmpty) :=
    machine.run (@Command.evalFreeIn Leaf _ _ V (@ops) _ p.body.thinΔ p.body.term p.finite
      (p.body.thinΓ.select (x,⟨⟩))) ()
  change p.body.term.evalIn (ElgotModel.rel machine ops) p.body.thinΔ (p.body.thinΓ.select (x,⟨⟩)) () (CallTable.exit (CallTable.reply out))
  erw [CallTable.exit_reply out]
  exact @Command.freePathIn Leaf V Unit Unit _ _ machine (@ops) _ p.body.thinΔ p.body.term p.finite _ _

def respond {E R : Type} (p : Procedure) (x : Nat) (stop : E) (s : R) :
    Relational.Out R E Nat :=
  match p.result x with
  | .inl _ => .inl stop
  | .inr (y,_) => .inr (y,s)

end Procedure
end Frontend.Stele
