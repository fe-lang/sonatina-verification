import Sonatina.Dialects
import Sonatina.Dialects.Scalar
import Frontend.Stele.Syntax

/-! Scalar contracts use one normalized register per ABI scalar. Boolean tests
produce a structural sum. The ABI carries an explicit byte count when a
dispatcher has both word and void returns. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Frontend.Stele
open Sonatina Sonatina.Sequent Prelude

abbrev W : Sequent.Ty Unit := .base ()
abbrev Bit : Sequent.Ty Unit := WordArith.Bit
abbrev Pair := Sequent.Ty.tensor W W

inductive Feature : Sequent.Ty Unit → Sequent.Ty Unit → Type where
  | env (f : Field) : Feature .one W
  | bitNot : Feature W W
  | binary (op : Arithmetic) : Feature Pair W
  | immutable (name : String) : Feature .one W
  | tload : Feature W W
  | tstore : Feature Pair .one

def Arithmetic.apply : Arithmetic → Scalar.W → Scalar.W → Scalar.W
  | .bitAnd => Scalar.land
  | .bitOr => Scalar.lor
  | .bitXor => Scalar.xor
  | .shl => Scalar.shl
  | .shr => Scalar.shr
  | .sar => Scalar.sar
  | .sdiv => Scalar.sdiv
  | .srem => Scalar.smod
  | .exp => Scalar.exp

/-- The mapping hash observes two words in Solidity key/base order. The
event operation observes permission, since the runtime observation erases logs. -/
inductive Intrinsic : Sequent.Ty Unit → Sequent.Ty Unit → Type where
  | revert : Intrinsic .one .zero
  | hash : Intrinsic Pair W
  | log : Intrinsic .one .one
  | extra {A B} (op : Feature A B) : Intrinsic A B

abbrev L : Sig := ⟨Unit, WordArith (), fun A B =>
  Sum (CallEnv () A B) (Sum (KVStorage () () A B) (Intrinsic A B))⟩
abbrev types (_ : Unit) := (W,W)
abbrev Lc : Sig := ⟨Unit, L.Pure, fun A B => Sum (L.Eff A B) (CallOp types A B)⟩

abbrev V (_ : Unit) := Nat
def ops : PureOp L V := WordArith.nat (V := V) (w := ()) rfl

structure Aux where
  enabled : Bool := false
  read : Field → Nat := fun _ => 0
  transient : Nat → Nat := fun _ => 0
  imm : String → Nat := fun _ => 0
  present : Bool := true

/-- The caller grants read and write permissions separately. The scalar
provider retains the raw values of all slots except the addressed cell. -/
structure State where
  fields : CallEnv.Fields Nat
  store : Nat → Nat
  reads : Nat → Bool := fun _ => false
  writes : Nat → Bool := fun _ => false
  hash : Nat → Nat → Nat := fun _ _ => 0
  logs : Bool := false
  aux : Aux := {}

def State.basic (fields : CallEnv.Fields Nat) (store : Nat → Nat)
    (reads writes : Nat → Bool) (hash : Nat → Nat → Nat) (logs : Bool) : State :=
  ⟨fields,store,reads,writes,hash,logs,{}⟩

def State.putTransient (s : State) (k x : Nat) : State :=
  { s with aux.transient := if s.aux.present then
    fun j => if j = wrap256 k then wrap256 x else s.aux.transient j else s.aux.transient }

def State.put (s : State) (k x : Nat) : State :=
  { s with store := if s.aux.present then
    fun j => if j = wrap256 k then wrap256 x else s.store j else s.store }

def step {A B : Sequent.Ty Unit} (s : State) : L.Eff A B → Val V A → Relational.Out State Unit (Val V B)
  | .inl op, x => .inr (CallEnv.read (V := V) s.fields op x, s)
  | .inr (.inl .load), x => .inr (wrap256 (s.store (wrap256 x)),s)
  | .inr (.inl .store), x => .inr (⟨⟩,s.put x.1 x.2)
  | .inr (.inr .revert), _ => .inl ()
  | .inr (.inr .hash), x => .inr (s.hash x.1 x.2,s)
  | .inr (.inr .log), _ => .inr (⟨⟩,s)
  | .inr (.inr (.extra (.env f))), _ => .inr (wrap256 (s.aux.read f),s)
  | .inr (.inr (.extra .bitNot)), x => .inr ((Scalar.lnot (Scalar.ofNat x)).val,s)
  | .inr (.inr (.extra (.binary op))), x =>
      .inr ((op.apply (Scalar.ofNat x.1) (Scalar.ofNat x.2)).val,s)
  | .inr (.inr (.extra (.immutable name))), _ => .inr (wrap256 (s.aux.imm name),s)
  | .inr (.inr (.extra .tload)), k => .inr (wrap256 (s.aux.transient (wrap256 k)),s)
  | .inr (.inr (.extra .tstore)), x => .inr (⟨⟩,s.putTransient x.1 x.2)

def grant {A B : Sequent.Ty Unit} (s : State) : L.Eff A B → Val V A → Type
  | .inl _, _ => PUnit
  | .inr (.inl .load), x => PLift (s.reads (wrap256 x) = true)
  | .inr (.inl .store), x => PLift (s.writes (wrap256 x.1) = true)
  | .inr (.inr .revert), _ => PUnit
  | .inr (.inr .hash), _ => PUnit
  | .inr (.inr .log), _ => PLift (s.logs = true)
  | .inr (.inr (.extra _)), _ => PLift (s.aux.enabled = true)

def machine : Container.Machine (Eff L V) State Unit :=
  fun q => step q.2 q.1.op q.1.arg

def spec : Container.DepPoly ((Eff L V).runtime State Unit) where
  Pre q := grant q.2 q.1.op q.1.arg
  Post q _ out := PLift (machine q = out)

def evidence : Container.Evidence spec machine := fun _ _ => ⟨rfl⟩

/-- Read-only scalar result. A stop carries no return data. -/
def Result (s : State) (e : Option Nat) : Relational.Out State Unit (ExitVal V [W]) → Type
  | .inl _ => PLift (e = none)
  | .inr (z,t) => PLift (e = some (ExitVal.get z) ∧ s = t)

end Frontend.Stele
