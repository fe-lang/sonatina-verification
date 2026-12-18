import Frontend.Stele.Dialect

/-! The permission monitor traps exactly at a forbidden state change. -/
set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge.Static
open Prelude Sonatina Sonatina.Sequent Frontend.Stele

/-- False denotes a clean revert. True is a forbidden static write. -/
def step {A B : Sequent.Ty Unit} (s : State) :
    L.Eff A B → Val V A → Relational.Out State Bool (Val V B)
  | .inl op, x => .inr (CallEnv.read (V := V) s.fields op x,s)
  | .inr (.inl .load), k => .inr (wrap256 (s.store (wrap256 k)),s)
  | .inr (.inl .store), _ => .inl true
  | .inr (.inr .revert), _ => .inl false
  | .inr (.inr .hash), x => .inr (s.hash x.1 x.2,s)
  | .inr (.inr .log), _ => .inl true
  | .inr (.inr (.extra (.env f))), _ => .inr (wrap256 (s.aux.read f),s)
  | .inr (.inr (.extra .bitNot)), x => .inr ((Scalar.lnot (Scalar.ofNat x)).val,s)
  | .inr (.inr (.extra (.binary op))), x =>
      .inr ((op.apply (Scalar.ofNat x.1) (Scalar.ofNat x.2)).val,s)
  | .inr (.inr (.extra (.immutable name))), _ => .inr (wrap256 (s.aux.imm name),s)
  | .inr (.inr (.extra .tload)), k => .inr (wrap256 (s.aux.transient (wrap256 k)),s)
  | .inr (.inr (.extra .tstore)), _ => .inl true

def machine : Container.Machine (Eff L V) State Bool :=
  fun q => step q.2 q.1.op q.1.arg

end SteleBridge.Static
