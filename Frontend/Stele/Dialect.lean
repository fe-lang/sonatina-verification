import Sonatina.Dialects

/-! Scalar contracts use one normalized register per ABI scalar. Boolean tests
produce a structural sum. The ABI carries an explicit byte count when a
dispatcher has both word and void returns. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Frontend.Stele
open Sonatina Sonatina.Sequent Prelude

abbrev W : Ty Unit := .base ()
abbrev Bit : Ty Unit := WordArith.Bit
abbrev Pair := Ty.tensor W W

/-- The mapping hash observes two words in Solidity key/base order. The
event operation observes permission, since the runtime observation erases logs. -/
inductive Intrinsic : Ty Unit → Ty Unit → Type where
  | revert : Intrinsic .one .zero
  | hash : Intrinsic Pair W
  | log : Intrinsic .one .one

abbrev L : Sig := ⟨Unit, WordArith (), fun A B =>
  Sum (CallEnv () A B) (Sum (KVStorage () () A B) (Intrinsic A B))⟩
abbrev types (_ : Unit) := (W,W)
abbrev Lc : Sig := ⟨Unit, L.Pure, fun A B => Sum (L.Eff A B) (CallOp types A B)⟩

abbrev V (_ : Unit) := Nat
def ops : PureOp L V := WordArith.nat (V := V) (w := ()) rfl

/-- The caller grants read and write permissions separately. The scalar
provider retains the raw values of all slots except the addressed cell. -/
structure State where
  fields : CallEnv.Fields Nat
  store : Nat → Nat
  reads : Nat → Bool := fun _ => false
  writes : Nat → Bool := fun _ => false
  hash : Nat → Nat → Nat := fun _ _ => 0
  logs : Bool := false

def State.put (s : State) (k x : Nat) : State :=
  { s with store := fun j => if j = wrap256 k then wrap256 x else s.store j }

def step {A B : Ty Unit} (s : State) : L.Eff A B → Val V A → Relational.Out State Unit (Val V B)
  | .inl op, x => .inr (CallEnv.read (V := V) s.fields op x, s)
  | .inr (.inl .load), x => .inr (wrap256 (s.store (wrap256 x)),s)
  | .inr (.inl .store), x => .inr (⟨⟩,s.put x.1 x.2)
  | .inr (.inr .revert), _ => .inl ()
  | .inr (.inr .hash), x => .inr (s.hash x.1 x.2,s)
  | .inr (.inr .log), _ => .inr (⟨⟩,s)

def grant {A B : Ty Unit} (s : State) : L.Eff A B → Val V A → Type
  | .inl _, _ => PUnit
  | .inr (.inl .load), x => PLift (s.reads (wrap256 x) = true)
  | .inr (.inl .store), x => PLift (s.writes (wrap256 x.1) = true)
  | .inr (.inr .revert), _ => PUnit
  | .inr (.inr .hash), _ => PUnit
  | .inr (.inr .log), _ => PLift (s.logs = true)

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
