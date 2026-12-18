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
abbrev types (_ : Unit) := (W,W)
abbrev Leaf : Sig := ⟨Unit, WordArith (), Abort⟩

structure Procedure where
  body : BiThinned (Command Leaf) [W] [W]
  finite : body.term.isAcyclic

namespace Procedure

def ops : PureOp Leaf V := WordArith.nat (V := V) (w := ()) rfl

abbrev spec := Container.DepPoly.trivial.{_,_,0,0} ((Eff Leaf.Base Leaf.Eff V).runtime Unit Unit)
def machine : Container.Machine (Eff Leaf.Base Leaf.Eff V) Unit Unit := fun _ => .inl ()
def evidence : Container.Evidence spec machine := fun _ _ => ⟨⟩

def table (p : Procedure) : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := Leaf) types ops spec where
  body _ := p.body
  pre _ _ _ := PUnit
  post _ _ _ _ _ := PUnit
  verify _ x s _ := Command.VerifyIn.ofFreeDep (L := Leaf) ops p.body.thinΔ p.body.term p.finite
    (p.body.thinΓ.select (x,⟨⟩)) s
    ((Command.VerifyIn.trivial (L := Leaf) ops p.body.thinΔ p.body.term
      (p.body.thinΓ.select (x,⟨⟩)) s).toFreeDep p.finite)

def provider (p : Procedure) := p.table.acyclic machine (fun _ => p.finite)

def result (p : Procedure) (x : Nat) : Relational.Out Unit Unit Nat :=
  p.provider.machine (⟨.call (),x⟩,())

def path (p : Procedure) (x : Nat) :
    p.body.term.evalIn (ElgotModel.rel machine ops) p.body.thinΔ
      (p.body.thinΓ.select (x,⟨⟩)) () (CallTable.exit (p.result x)) :=
  p.provider.path () x ()

def respond {E R : Type} (p : Procedure) (x : Nat) (stop : E) (s : R) :
    Relational.Out R E Nat :=
  match p.result x with
  | .inl _ => .inl stop
  | .inr (y,_) => .inr (y,s)

end Procedure
end Frontend.Stele
