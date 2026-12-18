import Sonatina.Dialects
import Sonatina.Dialects.Scalar
import Frontend.Stele.Table

/-! Scalar contracts use one normalized register per ABI scalar. Boolean tests
produce a structural sum. Void and word returns select distinct ABI exits at
elaboration time, even in a mixed dispatcher. -/

set_option autoImplicit false
namespace Frontend.Stele
open Sonatina Sonatina.Sequent Prelude

abbrev Bit : Sequent.Ty Unit := WordArith.Bit
abbrev Pair := Sequent.Ty.tensor W W
abbrev ABIExits : Sequent.Ctx Unit := [.one, W]

def Args : Nat → Sequent.Ty Unit
  | 0 => .one
  | n+1 => .tensor W (Args n)

inductive Feature : Sequent.Ty Unit → Sequent.Ty Unit → Type where
  | env (f : Field) : Feature .one W
  | bitNot : Feature W W
  | binary (op : Arithmetic) : Feature Pair W
  | immutable (name : String) : Feature .one W
  | gas : Feature .one W
  | query (q : Query) : Feature W W
  | message {n : Nat} (c : CallInfo n) : Feature (.tensor Pair (Args n)) (.tensor W Pair)
  | tload : Feature W W
  | tstore : Feature Pair .one
  | call {n : Nat} (op : CallOp (types n) W W) : Feature W W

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

def ops : PureOp L V := WordArith.nat (V := V) (w := ()) rfl

def Args.words : (n : Nat) → Val V (Args n) → List Nat
  | 0, _ => []
  | n+1, v => v.1 :: words n v.2

structure Account where
  store : Nat → Nat := fun _ => 0
  transient : Nat → Nat := fun _ => 0
  present : Bool := false
  balance : Nat := 0
  token : Nat → Nat := fun _ => 0

structure Response extends Account where
  success : Bool := false
  size : Nat := 0
  word : Nat := 0

/-- At a call boundary the host receives an ABI selector (if present) and
the ordered argument words. Queries are stable until the next call. -/
structure Host where
  query : Nat → Query → Nat → Account → Nat := fun _ _ _ _ => 0
  gas : Nat → Account → Nat := fun _ _ => 0
  send : Nat → CallKind → Nat → Nat → Option Nat → List Nat → Account → Response :=
    fun _ _ _ _ _ _ _ => {}

structure Aux where
  procedures : List Entry := []
  enabled : Bool := false
  read : Field → Nat := fun _ => 0
  transient : Nat → Nat := fun _ => 0
  imm : String → Nat := fun _ => 0
  present : Bool := true
  host : Host := {}
  index : Nat := 0
  token : Nat → Nat := fun _ => 0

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

def State.account (s : State) : Account :=
  ⟨s.store,s.aux.transient,s.aux.present,s.aux.read .selfbalance,s.aux.token⟩

def State.gas (s : State) : Nat × State :=
  (wrap256 (s.aux.host.gas s.aux.index s.account),{s with aux.index := s.aux.index + 1})

def State.query (s : State) (q : Query) (a : Nat) :=
  wrap256 (s.aux.host.query s.aux.index q a s.account)

def State.next (s : State) (r : Response) : State :=
  {s with store := r.store
          aux := {s.aux with
            index := s.aux.index + 2
            transient := r.transient
            token := r.token
            present := r.present
            read := fun f =>
              match f with
              | .selfbalance => wrap256 r.balance
              | .this | .origin | .gasprice | .coinbase | .timestamp | .number
              | .prevrandao | .gaslimit | .chainid | .basefee => s.aux.read f }}

def State.message {n : Nat} (s : State) (c : CallInfo n)
    (x : Val V (.tensor Pair (Args n))) : (Nat × Nat × Nat) × State :=
  let r := s.aux.host.send s.aux.index c.kind x.1.1 x.1.2 c.selector (Args.words n x.2) s.account
  ((if r.success then 1 else 0,wrap256 r.size,if wrap256 r.size < 32 then 0 else wrap256 r.word),s.next r)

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
  | .inr (.inr (.extra (.call (.call i)))), x => Table.respond s.aux.procedures i x () s
  | .inr (.inr (.extra .gas)), _ => .inr s.gas
  | .inr (.inr (.extra (.query q))), a => .inr (s.query q a,s)
  | .inr (.inr (.extra (.message c))), x => .inr (s.message c x)
  | .inr (.inr (.extra .tload)), k => .inr (wrap256 (s.aux.transient (wrap256 k)),s)
  | .inr (.inr (.extra .tstore)), x => .inr (⟨⟩,s.putTransient x.1 x.2)

set_option backward.match.sparseCases false in
def grant {A B : Sequent.Ty Unit} (s : State) : L.Eff A B → Val V A → Type
  | .inl _, _ => PUnit
  | .inr (.inl .load), x => PLift (s.reads (wrap256 x) = true)
  | .inr (.inl .store), x => PLift (s.writes (wrap256 x.1) = true)
  | .inr (.inr .revert), _ => PUnit
  | .inr (.inr .hash), _ => PUnit
  | .inr (.inr .log), _ => PLift (s.logs = true)
  | .inr (.inr (.extra (.call _))), _ => PUnit
  | .inr (.inr (.extra _)), _ => PLift (s.aux.enabled = true)

def machine : Container.Machine (Eff L.Base L.Eff V) State Unit :=
  fun q => step q.2 q.1.op q.1.arg

def spec : Container.DepPoly ((Eff L.Base L.Eff V).runtime State Unit) where
  Pre q := grant q.2 q.1.op q.1.arg
  Post q _ out := PLift (machine q = out)

def evidence : Container.Evidence spec machine := fun _ _ => ⟨rfl⟩

/-- Read-only scalar result. A stop carries no return data. -/
def Result (s : State) (e : Option Nat) : Relational.Out State Unit (ExitVal V [W]) → Type
  | .inl _ => PLift (e = none)
  | .inr (z,t) => PLift (e = some (ExitVal.get z) ∧ s = t)

end Frontend.Stele
