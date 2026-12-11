module

public import Std.Data.Iterators
public import Std.Sync.Channel
public import Std.Sync.Mutex
public import Std.Async.Basic
meta import Std.Data.Iterators

public section

namespace Examples.EffectsConcurrency

/-! ## 1. Typed Domain Errors with `EIO` + Clean `MonadLift` Boundary -/

inductive AppError where
  | invalidConfig (msg : String)
  | missingKey (key : String)
deriving DecidableEq, Repr

instance : ToString AppError where
  toString
    | .invalidConfig msg => s!"invalid configuration: {msg}"
    | .missingKey key    => s!"missing required key: {key}"

/-- Keep `EIO AppError → IO` lifts `scoped` so core code doesn't silently erase structured errors. -/
scoped instance : MonadLift (EIO AppError) IO where
  monadLift act := EIO.toIO (IO.Error.userError ∘ toString) act

def requirePositive (name : String) (n : Nat) : EIO AppError Nat :=
  if n > 0 then pure n else throw (.invalidConfig s!"{name} must be > 0")

/-! ## 2. Monad Transformer Ordering: Rollback vs. Persistence -/

/-- `StateT σ (ExceptT ε Id)`: exceptions roll back state changes. -/
abbrev RollbackM := StateT (Array String) (ExceptT String Id)

/-- `ExceptT ε (StateT σ Id)`: state changes persist across exceptions. -/
abbrev PersistM := ExceptT String (StateT (Array String) Id)

def recordThenFail {m : Type → Type} [Monad m]
    [MonadStateOf (Array String) m] [MonadExceptOf String m] : m Unit := do
  modify (·.push "step-1")
  try
    modify (·.push "inside-try")
    throw "boom"
  catch _ =>
    modify (·.push "recovered")

#guard
  match ((recordThenFail : RollbackM Unit).run #[] : Except String (Unit × Array String)) with
  | .ok ((), log) => log == #["step-1", "recovered"]
  | .error _      => false

#guard
  match ((recordThenFail : PersistM Unit).run.run #[] : Except String Unit × Array String) with
  | (.ok (), log) => log == #["step-1", "inside-try", "recovered"]
  | (.error _, _) => false

/-! ## 3. Applicative Error Accumulation (`Validate` — Intentionally NOT a `Monad`) -/

inductive Validate (ε α : Type) where
  | ok (val : α)
  | errors (errs : Array ε)
deriving DecidableEq, Repr

instance {ε : Type} : Functor (Validate ε) where
  map f
    | .ok a      => .ok (f a)
    | .errors es => .errors es

instance {ε : Type} : Applicative (Validate ε) where
  pure := .ok
  seq f x :=
    match f, x () with
    | .ok g,      .ok a      => .ok (g a)
    | .ok _,      .errors es => .errors es
    | .errors es, .ok _      => .errors es
    | .errors e1, .errors e2 => .errors (e1 ++ e2)

/-- Use `andThen` as an ordinary helper for dependent checks; do NOT register a `Monad` instance. -/
def Validate.andThen {ε α β : Type} : Validate ε α → (α → Validate ε β) → Validate ε β
  | .ok a, f => f a
  | .errors es, _ => .errors es

structure ServiceCfg where
  host : String
  port : Nat
  maxConns : Nat
deriving DecidableEq, Repr

def checkNonEmpty (field s : String) : Validate String String :=
  if s.trimAscii.isEmpty then .errors #[s!"{field} is empty"] else .ok s.trimAscii.copy

def checkRange (field : String) (lo hi n : Nat) : Validate String Nat :=
  if lo ≤ n ∧ n ≤ hi then .ok n else .errors #[s!"{field}={n} out of [{lo}, {hi}]"]

def validateConfig (host : String) (port maxConns : Nat) : Validate String ServiceCfg :=
  ServiceCfg.mk
    <$> checkNonEmpty "host" host
    <*> checkRange "port" 1 65535 port
    <*> checkRange "maxConns" 1 10000 maxConns

#guard
  validateConfig "  " 0 99999 ==
    .errors #["host is empty", "port=0 out of [1, 65535]", "maxConns=99999 out of [1, 10000]"]

/-! ## 4. Zero-Allocation Pipelines with `Std.Iter` -/

def sumEvenSquares (xs : Array Nat) : Nat :=
  xs.iter
    |>.filter (· % 2 == 0)
    |>.map (fun x => x * x)
    |>.fold (init := 0) (· + ·)

#guard sumEvenSquares #[1, 2, 3, 4, 5, 6] == 56

/-! ## 5. Concurrency with `Std.Sync` (`Mutex`, `Channel`) & `Std.Async` -/

open Std.Async in
/-- Concurrent fan-out/fan-in using `Std.Async.concurrently` and `Std.Sync.Mutex`. -/
def parallelSumAndLog (xs ys : Array Nat) : IO (Nat × Array String) := do
  let log ← Std.Mutex.new (#[] : Array String)
  let work (label : String) (arr : Array Nat) : Async Nat := do
    let total := arr.foldl (· + ·) 0
    log.atomically (modify (·.push s!"{label}:{total}"))
    return total
  let (s1, s2) ← (Async.concurrently (work "left" xs) (work "right" ys)).block
  let entries ← log.atomically get
  return (s1 + s2, entries)

/-- Bounded producer/consumer pipeline using `Std.CloseableChannel`. -/
def channelRoundTrip (items : Array Nat) : IO (Array Nat) := do
  let ch ← Std.CloseableChannel.Sync.new (capacity := some 4)
  let producer ← IO.asTask do
    for x in items do
      ch.send x
    ch.close
  let mut out : Array Nat := #[]
  while true do
    match ← ch.recv with
    | some v => out := out.push v
    | none   => break
  IO.ofExcept producer.get
  return out

end Examples.EffectsConcurrency
