import Frontend.Stele.Syntax

/-! # Indexed scalar procedure tables

The declaration order fixes the call indices. A procedure is verified
on its single formal argument independently of the other table entries. -/

set_option autoImplicit false
namespace Frontend.Stele.Table
open Sonatina Sonatina.Sequent Prelude

def calls (fs : List Entry) :
    CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := Leaf) (types fs.length) Procedure.ops Procedure.spec where
  body i := (fs.get i).code.body
  pre _ _ _ := PUnit
  post _ _ _ _ _ := PUnit
  verify i x s _ :=
    let p := (fs.get i).code
    Command.VerifyIn.ofFreeDep (L := Leaf) Procedure.ops p.body.thinΔ p.body.term p.finite
      (p.body.thinΓ.select (x,⟨⟩)) s
      ((Command.VerifyIn.trivial (L := Leaf) Procedure.ops p.body.thinΔ p.body.term
        (p.body.thinΓ.select (x,⟨⟩)) s).toFreeDep p.finite)

def provider (fs : List Entry) :=
  (calls fs).acyclic Procedure.machine (fun i => (fs.get i).code.finite)

theorem result (fs : List Entry) (i : Fin fs.length) (x : Nat) :
    (provider fs).machine (⟨.call i,x⟩,()) = (fs.get i).code.result x := rfl

def respond {n : Nat} {E R : Type} (fs : List Entry) (i : Fin n) (x : Nat) (stop : E) (s : R) :
    Relational.Out R E Nat :=
  if h : i.val < fs.length then (fs.get ⟨i.val,h⟩).code.respond x stop s else .inl stop

end Frontend.Stele.Table
