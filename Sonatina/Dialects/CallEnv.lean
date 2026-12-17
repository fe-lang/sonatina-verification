import Sonatina.Sequent

/-! # Read-only queries to the current call

Only the word sort appears in requests and replies. The provider determines
the meaning of an offset and the contents of the call. -/

set_option autoImplicit false
set_option genInjectivity false

universe u v r e b

namespace Sonatina.Sequent
open Prelude

variable {Base : Type u}

inductive CallEnv (w : Base) : Ty Base → Ty Base → Type where
  | caller : CallEnv w .one (.base w)
  | callvalue : CallEnv w .one (.base w)
  | calldatasize : CallEnv w .one (.base w)
  | calldataload : CallEnv w (.base w) (.base w)

namespace CallEnv

abbrev sig (w : Base) : Sig := ⟨Base, fun _ _ => Empty, CallEnv w⟩

structure Fields (W : Type v) where
  caller : W
  callvalue : W
  calldatasize : W
  calldataload : W → W

variable {w : Base} {V : Base → Type v} {R : Type r} {E : Type e}

def read (f : Fields (V w)) {A B : Ty Base} : CallEnv w A B → Val V A → Val V B
  | .caller, _ => f.caller
  | .callvalue, _ => f.callvalue
  | .calldatasize, _ => f.calldatasize
  | .calldataload, x => f.calldataload x

/-- The machine's graph specification records the read and unchanged state. -/
def machine (fields : R → Fields (V w)) : Container.Machine (Eff (sig w) V) R E :=
  fun q => .inr (read (fields q.2) q.1.op q.1.arg, q.2)

/-- Pointwise stability suffices, including for function-valued calldata. -/
def machineLocal [PRSA R] {fields : R → Fields (V w)} (Bad : E → Type b)
    (stable : ∀ {s f t : R}, PRSA.Sep s f t → ∀ {A B} (op : CallEnv w A B) x,
      read (fields t) op x = read (fields s) op x) :
    (machine (V := V) (w := w) fields).Local Bad :=
  fun {_ _ t} sep q =>
    ⟨t, sep, congrArg (fun y => Sum.inr (y,t)) (stable sep q.op q.arg)⟩

end CallEnv

end Sonatina.Sequent
