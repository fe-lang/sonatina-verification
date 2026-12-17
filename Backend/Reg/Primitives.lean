import Sonatina.Dialects

/-! # Source operations for the tagged register machine

The arithmetic here is unbounded. A Boolean is a base value. Only `test`
turns it into a structural sum suitable for a branch. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg
open Sequent

inductive Kind where
  | nat | bool

abbrev Value : Kind → Type
  | .nat => Nat
  | .bool => Bool

abbrev N : Ty Kind := .base .nat
abbrev B : Ty Kind := .base .bool

inductive Scalar : Ty Kind → Ty Kind → Type where
  | constant (x : Nat) : Scalar .one N
  | succ : Scalar N N
  | pred : Scalar N N
  | iszero : Scalar N (.sum .one .one)
  | test : Scalar B (.sum .one .one)

def Scalar.bit (b : Bool) : Val Value (.sum .one .one) :=
  if b then .inr () else .inl ()

def Scalar.ops : {A C : Ty Kind} → Scalar A C → Val Value A → Val Value C
  | _, _, .constant n, _ => n
  | _, _, .succ, x => Nat.succ x
  | _, _, .pred, x => Nat.pred x
  | _, _, .iszero, x => bit (Nat.beq x 0)
  | _, _, .test, b => bit b

namespace Cells
open Prelude Container

abbrev Mem := Heap Nat Nat
abbrev Stop := Unit ⊕ Unit

def Bad : Stop → Type
  | .inl _ => Unit
  | .inr _ => Empty

/-- Owned natural-number cells and a distinct clean stop. -/
abbrev Lang := Sig.sum Scalar (KVStorage .nat .nat) (fun _ _ => Empty) Abort

def ops : PureOp Lang Value :=
  PureOp.sum Scalar.ops (fun op => Empty.elim op)

def machine : Machine (Eff Lang Value) Mem Stop :=
  Sig.sumMachine ((KVStorage.machine id id).mapStop Sum.inl) (Abort.machine (.inr ()))

def spec : DepPoly.{_,_,0,0} ((Eff Lang Value).runtime Mem Stop) :=
  Sig.sumSpec ((KVStorage.spec id id).mapStop Sum.inl) (Abort.spec (.inr ()))

def evidence : Evidence spec machine :=
  Sig.sumEvidence
    ((KVStorage.evidence (P := Scalar) (V := Value) (k := .nat) (v := .nat) id id).mapStop Sum.inl)
    (Abort.evidence (V := Value) (R := Mem) (.inr () : Stop))

def localMachine : machine.Local Bad :=
  Sig.sumLocal
    (Machine.Local.mapStop (Bad' := Bad) Sum.inl (fun _ _ => ())
      (KVStorage.localMachine (P := Scalar) (V := Value) (k := .nat) (v := .nat) id id))
    (Abort.localMachine (V := Value) (R := Mem) (.inr () : Stop) Bad)

end Cells
end Sonatina.Reg
