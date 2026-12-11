# 3. Effects, Monad Stacks, Iterators & Concurrency

*Companion verified examples: [Examples/EffectsConcurrency.lean](../examples/Examples/EffectsConcurrency.lean)*

Use this guide when structuring application state, error handling, CLI entrypoints, `do` blocks, streaming pipelines, `IO`, and concurrent/async services in Lean 4.

---

## 1. The `IO` & `ST` Hierarchy: Choosing the Right Effect Type

Lean's `IO` is built cleanly on top of `ST` / `EST` threading an erased `Void IO.RealWorld` token:

| Monad | Definition | Can Throw? | Use For |
| :--- | :--- | :--- | :--- |
| `Id` (`Id.run do`) | Identity | No | Pure local imperative loops (`let mut`, `for`, `while`, early `return`) |
| `ST σ` (`runST`) | `Void σ → ST.Out σ α` | No | Pure algorithms needing local mutable `ST.Ref` cells (graphs, union-find, caches) |
| `EST ε σ` (`runEST`) | `Void σ → EST.Out ε σ α` | Typed `ε` | Pure local mutation + typed recoverable errors |
| `BaseIO` | `ST IO.RealWorld` | **Never** | Infallible runtime primitives (`Std.Mutex.new`, `Channel.new`, `IO.asTask`, `isTty`) |
| `EIO ε` | `EST ε IO.RealWorld` | Typed `ε` | Domain subsystems with structured errors (`AppError`, `CloseableChannel.Error`) |
| `IO` | `EIO IO.Error` | `IO.Error` | Application boundary (`main`, OS/filesystem/network calls) |

### Idiomatic Domain Error & CLI Architecture
- Define a closed `inductive AppError` per subsystem (`deriving DecidableEq, Repr`) plus `ToString AppError`, and write domain logic in `EIO AppError α` (or `ReaderT Env (EIO AppError) α`).
- **Boundary error lifting (prefer explicit `EIO.toIO` or `scoped` lift)**:
  Avoid defining an unconditional *global* `public instance : MonadLift (EIO AppError) IO` in core libraries — a global lift lets inner code accidentally erase structured `AppError` variants into opaque `IO.Error.userError` strings instead of matching/adapting them! Prefer explicit `EIO.toIO (IO.Error.userError ∘ toString)` / `EIO.adapt` between subsystems, or mark the lift `scoped` / local to your outer `Main` shell.
- **CLI entrypoints**: Use `def main (args : List String) : IO UInt32` (or `public def main` under `module`) so exit codes are explicit; keep `Main.lean` razor-thin (parse args, run `IO` shell, map errors to `IO.eprintln` + non-zero exit code).
- **`panic!` / `a[i]!` / `Option.get!` trap**: Unlike Rust or Haskell exceptions, `panic!` in Lean **does NOT throw an exception or abort by default** — it prints a message to stderr and silently returns `default`, completely bypassing `try`/`catch`! Never rely on `panic!` for control flow, and run CI/production with **`LEAN_ABORT_ON_PANIC=1`** for fail-fast crashes (other useful runtime env vars: `LEAN_BACKTRACE`, `LEAN_NUM_THREADS`, `LEAN_STACK_SIZE_KB`).
- **ST metavariable gotcha**: Inside `runST fun σ => do`, `ST.mkRef` is polymorphic over `[MonadLiftT (ST ?ω) m]`, which can get stuck if `σ` is left as `_`. Bind `fun σ =>` and pass `(σ := σ)` (`let r ← ST.mkRef (σ := σ) init`) or call `ST.Prim.mkRef`.

---

## 2. `do`-Notation Mechanics & Block-Boundary Pitfalls

Lean's `do` elaborator rewrites structured imperative syntax into pure monadic terms (`EarlyReturnT`, `BreakT`, `ContinueT`, local `StateT` for `let mut`):

1. **Nested actions `(← e)` lift left-to-right to the nearest `do`**:
   Never place `(← e)` inside a pure expression-level `if` branch (`let x := if c then 0 else (← read)` is rejected because lifting would unconditionally execute `read`). Use statement-level `if c then ... else ...` inside `do`.
2. **Early `return` exits ONLY its enclosing `do`-block**, not the surrounding function (`"hi " ++ Id.run do return "world"` evaluates to `"hi world"`).
3. **`let mut` block-boundary rules**:
   - **Allowed (same block)**: `if`/`match` branches, `for`/`while`/`unless` bodies, `let x ← do ...`.
   - **Forbidden (different block)**: `let rec` helpers, `let action := do ...` (a pure binding to a monadic value), and `do`-blocks passed as function arguments (`runSomething do x := 5`). Pass state explicitly or use `ST.Ref` / `StateRefT` when helpers must mutate state.
4. **Modern ranges (`≥4.28`) & proof-carrying `for` loops**:
   - Polymorphic ranges (`Std.Rco`, `Rcc`, `Roc`, `Roo`, `Rci`, `Roi`, `Ric`, `Rio`, `Rii`): `0...n` (`[0, n)`), `0...=n` (`[0, n]`), `a<...b` (`(a, b)`), `a...*` (`Std.Rci`), `a<...*` (`Std.Roi`), `*...n`. Always ascending (empty if `lo > hi`); works on `Nat`, `Int`, `UInt*`, `Fin`, `Char`, etc. *(On `≤4.27`, use `[0:n]`.)*
   - **`for h : i in 0...xs.size do`**: binds `h : i ∈ 0...xs.size`, discharging `xs[i]` bounds automatically! (If mutating `xs`, convert via `let n := xs.size; let mut out : Vector _ n := xs.toVector` — [02-runtime-performance-fbip.md](./02-runtime-performance-fbip.md).)
5. **`ForM` vs. `ForIn`**:
   - `ForM` supports simple traversal without early exit; `ForIn` powers `for ... in ...` (with `break`, `continue`, early `return`, parallel iteration `for x in xs, y in ys`).
   - Any monad-polymorphic `ForM` gets `ForIn` for free via `ForM.forIn` (which wraps `m` in `StateT`/`ExceptT`), whereas a monad-specific `ForM IO` must implement `ForIn` directly.
6. **`while` / `repeat` are non-contagiously `partial`**:
   They desugar through `ForIn m Lean.Loop Unit` (backed by `repeatM`, whose core is `partial`), so the enclosing function does **not** need to be marked `partial` — though proofs generally work much better with `for` or explicit `termination_by` recursion.
7. **Resource cleanup (`MonadFinally`)**:
   Always use `try ... finally ...` for handles, temp files, or scoped state restoration (`IO`, `EIO`, `ST`, `ReaderT`, `StateRefT` all implement `MonadFinally`).

---

## 3. Monad Transformer Stacks: Ordering, `StateRefT` & Traps

### Stack Order Is Semantic (`StateT` vs. `ExceptT` Do NOT Commute)
- **`StateT σ (ExceptT ε m)`** unfolds to `σ → m (Except ε (α × σ))`: **exceptions roll back state** to before `try` (transactional semantics).
- **`ExceptT ε (StateT σ m)`** unfolds to `σ → m (Except ε α × σ)`: **state persists across exceptions** (imperative/logging semantics).
- **Anti-pattern**: Over-generalizing a function signature to `[MonadStateOf σ m] [MonadExceptOf ε m]` when correctness depends on whether state rolls back or persists! Pin the concrete app monad (or document/test the stack order explicitly).

### Prefer `StateRefT` Over `StateT` in Single-Threaded `IO`/`ST` Applications
`StateRefT σ m` is `ReaderT (ST.Ref ω σ) m` (where `ω` is inferred automatically from `m`):
- **Advantages over `StateT`**: Zero per-step `(α × σ)` tuple allocation; implements `MonadControl m` and `MonadFinally m` (so `try ... finally ...` and single-threaded callbacks work cleanly); state persists across exceptions (matching `IO`).
- **Concurrency warning**: **Do NOT share a `StateRefT` across concurrent `Task` / `Async` branches!** Although individual `ST.Ref.modify` ops lock internally, compound multi-step updates (`get` → `IO` → `set`) suffer lost updates and holding `Ref.take` across blocking ops stalls other threads. For state shared across concurrent tasks, always use **`Std.Mutex`** (or **`Std.Channel`**).
- **RC rule**: Update `StateRefT` via **`modify` / `modifyGet`** for pure transitions (never `let s ← get; set (f s)` — [02-runtime-performance-fbip.md](./02-runtime-performance-fbip.md)).
- Define app stacks with **`abbrev`** (`abbrev AppM := ReaderT Config (StateRefT AppState (EIO AppError))`), not `def`, so `Monad`, `MonadLift`, `MonadReaderOf`, `MonadStateOf`, `MonadExceptOf` instances resolve automatically.
- For **multiple states** in one stack, rely on `MonadStateOf` (`semiOutParam`) with `getThe σ` and `modifyThe σ` ([04-typeclasses-api-modules.md](./04-typeclasses-api-modules.md)).

### Custom Transformer Pitfalls
- **Fake-structure `mk`/`run` idiom**: If defining `def MyT m α := ...` as a type alias (to avoid wrapper noise), define identity functions `MyT.mk` / `MyT.run` so `Monad` instances distinguish `pure` in `m` from `pure` in `MyT m`.
- **Universe unification trap**: Always bind error and value types in the same universe (`{ε α : Type u}`) in custom `ExceptT`-like constructors; separate implicit universes cause `stuck at solving universe constraint max ?u ?v =?= u`.

---

## 4. Applicative Validation (`Validate`) & Lazy Streams

### Why `Validate` Must NOT Have a `Monad` Instance
When validating configuration, HTTP requests, or CLI flags, short-circuiting `Except` reports only the first error. Use an **`Applicative`** `Validate ε α` that accumulates errors across `<*>` (combining with `Array.append` / `NonEmptyList`):
```lean
ServiceCfg.mk
  <$> checkNonEmpty "host" host
  <*> checkRange "port" 1 65535 port
  <*> checkRange "maxConns" 1 10000 maxConns
```
- **Never register `instance : Monad (Validate ε)`**: A `Monad` instance requires `seq` to agree with `bind`, which breaks the `Applicative`/`Monad` coherence contract or silently drops accumulated errors!
- Provide `Validate.andThen` as an ordinary helper for genuinely dependent checks (e.g. parse `String → Nat`, *then* check range).
- **Principle of least power**: Request the weakest class (`Functor` / `Applicative`) in library combinators; provide the strongest *lawful* instance on your datatypes (`LawfulMonad`, `LawfulApplicative`).
- **Strictness note**: `Seq.seq : f (α → β) → (Unit → f α) → f β` (and `<*`, `*>`, `OrElse`) wraps the second operand in a thunk `Unit →` so strict Lean can short-circuit.

### Zero-Allocation Pipelines: `Std.Iter` vs. `List`
- **Avoid `List` monad (`flatMap`) for search/pipelines**: In strict Lean, `List` materializes every intermediate list eagerly.
- **Use `Std.Data.Iterators` (`Std.Iter` / `Std.IterM`)** for Rust-style pull pipelines:
  ```lean
  xs.iter |>.filter (· % 2 == 0) |>.map (fun x => x * x) |>.fold (init := 0) (· + ·)
  ```
  Iterators fuse combinators (`map`, `filter`, `filterMap`, `take`, `drop`, `zip`, `takeWhile`, `dropWhile`, `flatMap`), work in `for x in xs.iter...`, and support termination proofs via `termination_by it.finitelyManySteps` (`Std.Iterators.Finite` / `Productive`).
- For lazy backtracking search, use a thunked stream (`inductive Many α | none | more (head : α) (tail : Unit → Many α)`).

---

## 5. Concurrency & Async in Lean 4 (`Task`, `Std.Sync`, `Std.Async`)

### Low-Level Primitives (`Init.System`)
- **Spawning OS-thread-pool work**:
  - `BaseIO.asTask : BaseIO α → BaseIO (Task α)`
  - `EIO.asTask : EIO ε α → BaseIO (Task (Except ε α))`
  - `IO.asTask : IO α → BaseIO (Task (Except IO.Error α))`
  - **Dropped-error trap**: Never ignore the `Task` returned by `IO.asTask` / `EIO.asTask` — always join with `IO.ofExcept task.get` (or `EIO.ofExcept`) so worker exceptions are not silently discarded!
  - **Cooperative cancellation**: `IO.cancel task` only sets an atomic flag; CPU-bound worker loops must explicitly poll `if ← IO.checkCanceled then return ...`.
- **`IO.Promise α`**: One-shot fulfillment cell producing a `Task`.
  - **Deadlock trap**: **Always prefer `promise.result? : Task (Option α)`** (resolves to `none` if dropped) or `promise.resultD dflt`. Calling `promise.result!` on a dropped promise panics or blocks forever!

### Synchronization (`Std.Sync`)
- **`Std.Mutex α`**: Protects shared state with `mutex.atomically do ...` and `mutex.atomicallyOnce condvar pred do ...` for condition-variable waiting.
  - **Two critical `atomically` rules**: `mutex.atomically` runs **`AtomicT α m` (`StateRefT' IO.RealWorld α m`)** — NOT `StateT α`! Therefore: (1) mutations made before throwing an exception inside `atomically` **persist** (no rollback!), and (2) use **`modify` / `modifyGet`** inside `atomically` so guarded `Array`/`HashMap` values stay `RC == 1` instead of cloning!
  - **Never re-enter a `Std.Mutex` on the same thread** (undefined behavior; use `Std.RecursiveMutex` if re-entrancy is unavoidable, or `Std.SharedMutex` for read-heavy workloads).
- **`Std.Channel α` & `Std.CloseableChannel α`**: Bounded (`capacity := some n`) or unbounded (`none`) MPMC FIFO channels with both async (`send`/`recv` returning `Task`, plus `recvSelector`) and blocking `.sync` (`Channel.Sync` / `CloseableChannel.Sync`) APIs. Use `Channel` when closing isn't needed; use `CloseableChannel` for graceful shutdown (`recv` returns `none` once drained and closed).
- **`Std.Broadcast`**, **`Std.Barrier`**, **`Std.Semaphore`** (`≥4.33`), **`Std.Notify`**: Standard fan-out and coordination primitives.
- **Structured cancellation**: `Std.CancellationToken` and tree-structured `Std.CancellationContext` (`root.fork` creates child contexts automatically cancelled when any ancestor cancels).

### Structured Async & Networking (`Std.Async`, `Std.Net`, `Std.Http` — `≥v4.31`)
*(On Lean `4.28–4.30`, async primitives live under `Std.Internal.Async` and `Std.Http` is absent.)*
- **Monads & their exact runners**:
  - `BaseAsync α` (infallible) → `.wait : BaseIO α` or `.toBaseIO : BaseIO (Task α)`
  - `EAsync ε α` (typed errors) → `.block : EIO ε α`, `.wait : EIO ε α`, or `.toEIO : EIO ε (ETask ε α)`
  - `Async α := EAsync IO.Error α` → `.block : IO α` or `.toIO : IO (AsyncTask α)`
- **Combinators**:
  - `Async.concurrently a b` / `Async.concurrentlyAll xs`
  - `Async.race a b` (requires `[Inhabited α]`) / `Async.raceAll xs` — **WARNING: `race` and `raceAll` do NOT cancel losing tasks!** The losing task keeps running in the background to completion; pair with `Std.CancellationContext` whenever losing work must stop!
  - `Std.Async.background action` (note: in `Std.Async`, not `Async.background`)
  - `Selectable.one` with `Selector` (`TCP.Socket.Server.acceptSelector`, `Channel.recvSelector`, `Timer` selectors) for fair multiplexing without dropping ready items.
- Built-in async I/O modules (`≥4.31`): `Std.Async.TCP`, `Std.Async.UDP`, `Std.Async.DNS`, `Std.Async.Timer`, `Std.Async.Process`, `Std.Async.Signal`, `Std.Async.ContextAsync`, plus `Std.Http.Server`.

---

## Quick Checklist
- [ ] Domain subsystems return typed `EIO AppError` (or `BaseIO`), lifting to `IO` explicitly at the outer shell (not erasing errors silently via a global core `MonadLift`).
- [ ] Zero `panic!`/`a[i]!`/`Option.get!` used for recoverable errors; CI runs with `LEAN_ABORT_ON_PANIC=1`.
- [ ] `StateT`/`ExceptT` stack order is pinned for intended rollback vs. persistence; single-threaded `IO` state uses `StateRefT` + `modify`/`modifyGet`; concurrent state uses `Std.Mutex` (using `modify`/`modifyGet` inside `atomically`) or `Std.Channel`.
- [ ] Multi-field input validation uses `Applicative` `Validate` (no `Monad` instance); pipelines use `Std.Iter`.
- [ ] `IO.asTask` results are joined via `IO.ofExcept task.get`; `IO.Promise` uses `result?`/`resultD`; `Async.race` pairs with `CancellationContext` when losers must be cancelled.
