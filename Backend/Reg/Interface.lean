import Backend.Reg.Machine
import Sonatina.Driver

/-! # Representation of sequent values and contracts for target instructions -/

set_option autoImplicit false
set_option genInjectivity false
universe s p e v r err

namespace Sonatina.Reg
open Prelude Sequent

inductive RegReject where
  | regLimit
  | unsupportedPureOp
  | unsupportedEffectOp
  | danglingLabel
  deriving DecidableEq

abbrev Checked := Except (Driver.Reject RegReject)

abbrev Encoding {S : Type s} (V : S → Type v) := (a : S) → V a → RegVal

def Encoding.val {S : Type s} {V : S → Type v} (enc : Encoding V) :
    (A : Ty S) → Val V A → RegVal
  | .one, _ => .unit
  | .zero, x => PEmpty.elim x
  | .base a, x => enc a x
  | .tensor A B, (x,y) => .pair (val enc A x) (val enc B y)
  | .sum A _, .inl x => .inl (val enc A x)
  | .sum _ B, .inr y => .inr (val enc B y)

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {A B : Ty L.Base}
  {R : Type r} {E : Type err}

structure PureCode (enc : Encoding V) (ops : PureOp L V) (op : L.Pure A B) where
  run : RegVal → RegVal
  sound : ∀ x, run (enc.val A x) = enc.val B (ops op x)

abbrev PureCompiler (enc : Encoding V) (ops : PureOp L V) :=
  {A B : Ty L.Base} → (op : L.Pure A B) → Option (PureCode (L := L) enc ops op)

structure EffectCode (enc : Encoding V) (rt : Backend.Runtime regMachine L V R E)
    (lib : Library) (op : L.Eff A B) where
  instr : Instr
  sound : ∀ cd x {sent y sent' w},
    rt.spec.Pre (⟨op,x⟩,sent) → rt.machine (⟨op,x⟩,sent) = .inr (y,sent') →
    rt.Refines sent cd w →
    ∃ g w', rt.Refines sent' cd w' ∧ rt.Change sent sent' w w' ∧
      Invoke lib (rt.Allowed sent) instr (enc.val A x) w g (.ret 0 (enc.val B y) w')
  abort : ∀ cd x {sent e data w},
    rt.spec.Pre (⟨op,x⟩,sent) → rt.machine (⟨op,x⟩,sent) = .inl e →
    rt.Reverts e data → rt.Refines sent cd w →
    ∃ g, Invoke lib (rt.Allowed sent) instr (enc.val A x) w g (.abort data)

abbrev EffectCompiler (enc : Encoding V) (rt : Backend.Runtime regMachine L V R E)
    (lib : Library) :=
  {A B : Ty L.Base} → (op : L.Eff A B) → Option (EffectCode enc rt lib op)

def empty : Library := fun _ => none

structure Metrics where
  size : Nat
  regs : Nat

end Sonatina.Reg
