module

public import Std.Data.DHashMap
meta import Std.Data.DHashMap

public section

namespace Examples.DependentArchitecture

/-! ## 1. Parse, Don't Validate: Zero-Overhead Refined Types with Opaque Constructors -/

/-- A non-zero TCP/UDP port. Erases to a bare `UInt16` at runtime because `nonzero : Prop`. -/
structure Port where
  private mk ::
  val : UInt16
  nonzero : val ≠ 0
deriving DecidableEq, Repr

namespace Port

def parse? (n : Nat) : Option Port :=
  if h1 : 0 < n then
    if h2 : n < UInt16.size then
      some ⟨UInt16.ofNatLT n h2, by
        intro h
        have hval : (UInt16.ofNatLT n h2).toNat = 0 := congrArg UInt16.toNat h
        rw [UInt16.toNat_ofNatLT] at hval
        omega⟩
    else none
  else none

def toNat (p : Port) : Nat := p.val.toNat

end Port

#guard (Port.parse? 0).isNone
#guard (Port.parse? 8080).map Port.toNat == some 8080
#guard (Port.parse? 70000).isNone

/-- A non-empty trimmed string. Single non-proof field unwraps to `String` at runtime. -/
structure NonEmptyString where
  private mk ::
  val : String
  nonEmpty : val ≠ ""
deriving DecidableEq, Repr

def NonEmptyString.parse? (s : String) : Option NonEmptyString :=
  let trimmed := s.trimAscii.copy
  if h : trimmed = "" then none else some ⟨trimmed, h⟩

#guard (NonEmptyString.parse? "   ").isNone
#guard (NonEmptyString.parse? "  lean4  ").map (·.val) == some "lean4"

/-! ## 2. Tarski Universe + `Std.DHashMap` for O(1) Statically Typed Dynamic Records -/

/-- Closed universe of configuration value types (codes). -/
inductive FieldTy where
  | nat
  | str
  | bool
deriving DecidableEq, Hashable, Repr

/-- Interpret a type code into a Lean `Type`. `abbrev` keeps typeclass synthesis transparent. -/
abbrev FieldTy.asType : FieldTy → Type
  | .nat  => Nat
  | .str  => String
  | .bool => Bool

/-- Typeclass synthesis cannot case-split on `t`; define by pattern match, then expose instance. -/
def FieldTy.beq : (t : FieldTy) → t.asType → t.asType → Bool
  | .nat,  a, b => a == b
  | .str,  a, b => a == b
  | .bool, a, b => a == b

instance {t : FieldTy} : BEq t.asType where
  beq := FieldTy.beq t

/-- A typed key pairing a string name with its expected value type code. -/
structure FieldKey where
  name : String
  ty   : FieldTy
deriving DecidableEq, Hashable, Repr

/--
A dependently typed configuration store backed by `Std.DHashMap`.
Unlike tuple-encoded `Row` types, lookups are O(1) and schema changes require zero re-indexing.
-/
abbrev ConfigStore := Std.DHashMap FieldKey (fun k => k.ty.asType)

-- Keys used in dependent types MUST be `abbrev` (`@[reducible]` + `@[expose]`) so both
-- typeclass synthesis (`OfNat`, `BEq`) and downstream modules see `kWorkers.ty.asType ≡ Nat`.
abbrev kHost : FieldKey := ⟨"host", .str⟩
abbrev kWorkers : FieldKey := ⟨"workers", .nat⟩
abbrev kTls : FieldKey := ⟨"tls", .bool⟩

def sampleConfig : ConfigStore :=
  (∅ : ConfigStore)
    |>.insert kHost "127.0.0.1"
    |>.insert kWorkers 8
    |>.insert kTls true

/-- Lookup returns the exact statically typed `Option k.ty.asType` with no casts. -/
def readHost (cfg : ConfigStore) : Option String := cfg.get? kHost
def readWorkers (cfg : ConfigStore) : Option Nat := cfg.get? kWorkers

#guard readHost sampleConfig == some "127.0.0.1"
#guard readWorkers sampleConfig == some 8

/-! ## 3. Indexed Typestate Protocol (GADT) -/

/-- Connection lifecycle states. -/
inductive ConnState where
  | closed
  | connected
  | authed
deriving DecidableEq, Repr

/-- Atomic operations indexed by pre-state and post-state. -/
inductive ConnOp : ConnState → ConnState → Type where
  | connect (host : String) (port : Port) : ConnOp .closed .connected
  | auth (token : NonEmptyString)         : ConnOp .connected .authed
  | query (sql : String)                  : ConnOp .authed .authed
  | close {s : ConnState}                 : ConnOp s .closed

/-- Well-typed protocol trace: impossible to query before auth or operate after close. -/
inductive Session : ConnState → ConnState → Type where
  | done {s : ConnState} : Session s s
  | seq  {s₁ s₂ s₃ : ConnState} : ConnOp s₁ s₂ → Session s₂ s₃ → Session s₁ s₃

def exampleSession (port : Port) (tok : NonEmptyString) : Session .closed .closed :=
  .seq (.connect "db.internal" port) <|
  .seq (.auth tok) <|
  .seq (.query "SELECT 1") <|
  .seq .close .done

/-! ## 4. `Vector α n` (Array-backed) vs. `Array α` + Invariant -/

/-- Fixed-size vector dot product: `Vector` is an `Array` + erased size proof, NOT a cons-list. -/
def dotProduct {n : Nat} (xs ys : Vector Int n) : Int :=
  (xs.zipWith (· * ·) ys).foldl (· + ·) 0

#guard dotProduct #v[1, 2, 3] #v[4, 5, 6] == 32

/-- Dynamic bounded buffer using `Array` + erased invariants (preferred over indexed lists). -/
structure BoundedBuffer (α : Type) (cap : Nat) where
  private mk ::
  data : Array α
  le_cap : data.size ≤ cap

namespace BoundedBuffer

def empty {α : Type} (cap : Nat) : BoundedBuffer α cap :=
  ⟨Array.emptyWithCapacity cap, by simp⟩

def push? {α : Type} {cap : Nat} (buf : BoundedBuffer α cap) (x : α) : Option (BoundedBuffer α cap) :=
  if h : buf.data.size < cap then
    some ⟨buf.data.push x, by simp; omega⟩
  else
    none

def toArray {α : Type} {cap : Nat} (buf : BoundedBuffer α cap) : Array α :=
  buf.data

end BoundedBuffer

#guard
  let res := do
    let b1 ← (BoundedBuffer.empty (α := Nat) 2).push? 10
    let b2 ← b1.push? 20
    pure (b2.toArray == #[10, 20] && (b2.push? 30).isNone)
  res == some true

end Examples.DependentArchitecture
