# 4. Typeclasses, API Design, Module System & Lake

*Companion verified examples: [Examples/ApiModules.lean](../examples/Examples/ApiModules.lean)*

Use this guide when designing reusable library APIs, typeclasses, coercions, JSON serialization, Lean 4 module visibility boundaries, and Lake 5.0 package layouts.

---

## 1. Typeclass Engineering: `outParam`, `semiOutParam` & Lawful Instances

### Parameter Modes & Default Instances
- **Input parameters (default)**: Typeclass synthesis **stalls** (`typeclass instance problem is stuck`) if any input parameter contains a metavariable.
- **`outParam`**: Ignored when triggering search and synthesized *from* the inputs (e.g. `GetElem coll idx (item : outParam Type) (inBounds : outParam ...)`). Limitation: at most one instance can exist per input tuple.
- **`semiOutParam`**: Does **not** block search when unknown, *but* narrows candidate instances when known — this is how `MonadStateOf σ m`, `MonadReaderOf ρ m`, and `MonadExceptOf ε m` allow multiple `StateT` / `ReaderT` / `ExceptT` layers in a single monad stack!
  - **Idiom**: Implement the `*Of` class (`MonadStateOf`, `MonadReaderOf`, `MonadExceptOf`); stdlib derives the non-`Of` class automatically. Use `getThe σ` / `modifyThe σ` when disambiguating multi-state stacks (there is no `setThe` because `set`'s argument fixes `σ`).
- **`@[default_instance]`**: Fires when inputs remain metavariables (like numeric literals defaulting to `Nat`). **Use sparingly**: overusing default instances silently picks unintended types and creates distant, confusing errors.

### Standard Application Typeclasses & Serialization
- **`GetElem` (`a[i]`, `a[i]'h`, `a[i]?`, `a[i]!`)**:
  ```lean
  abbrev Grid.InBounds {α : Type} (g : Grid α) (idx : Nat × Nat) : Prop :=
    idx.1 < g.rows ∧ idx.2 < g.cols

  instance {α : Type} : GetElem (Grid α) (Nat × Nat) α Grid.InBounds where
    getElem g idx h := g.get idx h
  ```
  **Mandatory rule**: The `inBounds` predicate **must be an `abbrev`** (`@[reducible]`), never a plain `def`. Lean's `get_elem_tactic` (`omega`/`simp`/`decide`) will **not** unfold a `def` predicate! Also watch for the space trap: `arr [0]` parses as function application, not indexing.
- **`BEq` vs. `DecidableEq` + `Hashable` (`Std.HashMap` / `Std.DHashMap`)**:
  - `Std.HashMap` and `Std.DHashMap` require `BEq` + `Hashable`, and their specification lemmas assume `EquivBEq` / `LawfulBEq` and `LawfulHashable` (`a == b → hash a = hash b`).
  - **Best practice**: Derive `DecidableEq` on domain keys (which automatically gives a `LawfulBEq` instance!) and combine fields with `mixHash` in `Hashable` (or `deriving DecidableEq, Hashable`).
- **`Ord`**: Single-pass 3-way comparison (`Ordering.lt | eq | gt`) for `Std.TreeMap` / `Std.TreeSet`.
- **`ToString` vs. `Repr`**: `ToString` formats user-facing text (`s!"..."`, `IO.println`); `Repr` (`reprPrec`) formats developer/debug syntax.
- **JSON (`Lean.Data.Json`)**: Import lightweight **`Lean.Data.Json`** (it depends only on `Init` + `Std.Data.TreeMap.Raw.Basic`, NOT the Lean compiler!) to get `Json`, `Json.parse`, `Json.compress`/`pretty`, and built-in **`deriving ToJson, FromJson`**.
- **Built-in `deriving` handlers**: Supported for `DecidableEq`, `BEq`, `ReflBEq`, `LawfulBEq`, `Hashable`, `Ord`, `Repr`, `Inhabited`, `Nonempty`, `SizeOf`, `ToJson`, `FromJson` — **not** `ToString`.
- **`Inhabited` vs. `Nonempty`**: `panic!`, `a[i]!`, and `partial` functions require `Inhabited` / `Nonempty` to preserve logical soundness (so `False` can never be inhabited by a non-terminating/crashing function).
- **Structure inheritance (`extends`)**: Implemented by composition (`toParent` field), *not* OO subtyping — projecting `toParent` drops child fields. Multiple inheritance deduplicates diamond ancestors via the first path and synthesizes `@[reducible]` projections for the rest. Dot notation walks parent namespaces automatically; qualified `Parent.fn child` does not.

### Coercions (`Coe`, `CoeOut`, `CoeDep`, `CoeSort`, `CoeFun`) & Three Traps
- `Coe α β` (target-triggered: `β` is input, `α` is `semiOutParam`), `CoeOut α β` (source-triggered: `α` is input, `β` is `semiOutParam`, applied left-to-right — preferred when `α` uniquely determines `β` like `Subslice → Slice`), `CoeDep α x β` (value-dependent), `CoeSort α Sort` (`Bool → Prop`), and dependent `CoeFun α (fun x => ...)` (where the function type can inspect `x`).
- **Three coercion gotchas**:
  1. **Never triggers on a missing typeclass instance**: `def x : Option Nat := 42` fails looking for `OfNat (Option Nat) 42` instead of coercing `Nat → Option Nat`. Write `(42 : Nat)` or `some 42`.
  2. **Suppressed when expected type is a metavariable**: Annotate the target type if a polymorphic callee hasn't fixed it.
  3. **Never fires on dot notation**: `nonEmptyList.getLast?` will not coerce `NonEmptyList` to `List`.

---

## 2. Lean 4 `module` System (`≥v4.27`): Encapsulation & Phase Separation

Lean `≥4.27` provides a first-class **`module`** system. **Match the host repository's convention**:
- **New or already-migrated repos**: Start library modules with `module` to enforce public/private interfaces, prevent implementation leakage, and keep compile-time metaprograms out of runtime binaries.
- **Legacy non-`module` repos**: Do **not** add `module` to a single file — a `module` file cannot import non-`module` files, and `public import` is a compile error outside `module`.

```lean
module

public import Std.Data.HashMap        -- re-exported in public interface
import MyApp.Internal.Codec           -- private implementation-only import!
meta import Std.Data.HashMap          -- available at compile time (#guard / local macros)
public meta import Lean               -- exported compile-time macros/elaborators

public section
-- Declarations here are public (but non-@[expose] defs keep their BODIES private!)
```

### The Six Golden Rules of Lean 4 `module` Visibility
1. **Default `public def` hides its body (abstraction by default!)**:
   Inside `public section`, `def f` exposes its *type* and compiled symbol to importers, **not** its defining body for definitional unfolding! This lets you refactor internal implementations without breaking downstream proofs or bloating `.olean` interfaces.
2. **`@[expose]` vs. `private mk ::` (crucial interaction)**:
   - An **`@[expose]`** public `def` exports its body for definitional reduction — therefore **its body CANNOT reference `private` constructors (`private mk ::`) or `private` lemmas**.
   - **Pattern**: Keep smart constructors (`Grid.replicate`, `Grid.set`, `Grid.get`) as **non-`@[expose]`** public `def`s that call `private mk ::` and `private` invariant proofs, and publish the equational API via `@[simp, grind =]` theorems proved with tactics (`by simp [replicate]`, NOT bare `:= rfl`, because tactic-proved theorem proofs remain private while bare `:= rfl` checks in public scope!).
   - Likewise, keep `public instance : GetElem ...` delegating to a non-`@[expose]` `def Grid.get` so `private` bounds lemmas stay encapsulated.
3. **`abbrev` vs. `@[expose] def` for dependent types & typeclasses**:
   - `@[expose] def` is `@[semireducible]`: proofs and `simp` can unfold it, **but typeclass synthesis will NOT unfold it**.
   - Whenever a value appears inside a type and typeclass search must see through it (e.g. Tarski universe keys `kWorkers.ty.asType`, `CoeFun` records `natValidator.Output`, or `GetElem` `InBounds`), declare it **`abbrev`** (`@[reducible]` + `@[expose]`).
4. **Phase separation (`meta`)**:
   - Mark macros, custom elaborators, pretty-printer unexpanders, and compile-time validators **`meta def`**. A `meta def` never links into `lean_exe` binaries!
   - Non-`meta` runtime `def`s cannot call `meta def`s (and vice versa unless the module is `meta import`ed). A regular library module can be both `import`ed (runtime) and `meta import`ed (compile-time, e.g. for `#guard` or macros) in the same file.
   - Inside a `module`, `#guard` runs in the `meta` phase — add `meta import <Mod>` for external modules evaluated inside `#guard`, or place integration tests in a separate non-`module` test file.
5. **`import all Mod` (escape hatch)**:
   Allows a sibling test or white-box proof module to inspect `private` definitions of `Mod` (only permitted on private `import all`, never `public import all`).
6. **Executable entrypoints under `module` MUST be `public def main`**:
   Inside a `module` file, bare `def main` is mangled as private (`_private...main`) and is NOT exported as `_lean_main`, causing the linker to miss your entrypoint! Always write `public def main` in `module` executables (or omit `module` in thin `Main.lean` / `Tests.lean` entrypoints).

---

## 3. Lake 5.0 Application Architecture

### `lakefile.toml` vs. `lakefile.lean`
- **For new pure-Lean repos, default to `lakefile.toml`** — declarative, fast to parse, zero metaprogramming overhead:
  ```toml
  name = "my-app"
  version = "0.1.0"
  defaultTargets = ["myApp"]
  testDriver = "myAppTests"

  [leanOptions]
  autoImplicit = false
  relaxedAutoImplicit = false
  linter.unusedVariables = true

  [[lean_lib]]
  name = "MyApp"

  [[lean_exe]]
  name = "myApp"
  exeName = "my-app"
  root = "Main"

  [[lean_exe]]
  name = "myAppTests"
  root = "Tests"
  ```
  *(Note: `testDriver` and target `name` fields must be valid unhyphenated Lean identifiers like `myAppTests`; use `exeName = "my-app"` for hyphenated binary filenames.)*
- **Use `lakefile.lean`** when the repo already uses it, or when you need custom native build targets (`target` + `buildO` + `moreLinkObjs` / `moreLinkLibs` — note that legacy `extern_lib` is deprecated in Lake 5.0; see [06-systems-ffi-metaprogramming.md](./06-systems-ffi-metaprogramming.md)) or custom `lake` scripts.

### Recommended Application Repo Layout
```text
my-app/
├── lean-toolchain          # Pin exact toolchain (e.g. leanprover/lean4:v4.36.0)
├── lakefile.toml           # Or lakefile.lean for custom/FFI targets
├── Main.lean               # Thin CLI/server entrypoint (parses args, runs IO shell)
├── MyApp.lean              # Public facade module (`module` + `public import ...`)
├── MyApp/
│   ├── Core/               # Pure refined domain types, invariants, core logic
│   ├── Protocol/           # Wire codecs, JSON, parsers, BitVec / Parsec / Slice
│   ├── Runtime/            # EIO/Async/Sync services, IO adapters
│   └── Dsl/                # Optional `meta` macros & compile-time elaborators
└── Tests.lean              # Executable `lake test` driver (+ `#guard` unit modules)
```

### High-Impact Lake & Compiler Options
- **New repos**: Set `autoImplicit = false` and `relaxedAutoImplicit = false` globally in `[leanOptions]` (auto-implicits turn misspelled identifiers into fresh universe-polymorphic implicit variables!). **Legacy repos**: Use file-local `set_option autoImplicit false` in new/edited files instead of toggling the global flag mid-PR.
- **`precompileModules = true` vs. `precompileLibrary = true` (`≥v4.35`)** on `[[lean_lib]]`:
  - `precompileModules = true` compiles each module to a shared lib so `@[extern]` functions and heavy macros run inside the elaborator (even within sibling modules of the same library; remember to wire `moreLinkLibs` for native C objects — [06-systems-ffi-metaprogramming.md](./06-systems-ffi-metaprogramming.md)).
  - `precompileLibrary = true` (`≥v4.35` only!) builds a single library-level shared lib that loads when imported by **external** libraries (not sibling modules inside the same `lean_lib`).
- **`supportInterpreter = false` (default)** on `[[lean_exe]]`: Keep `false` unless your binary embeds the Lean elaborator (`Lean.Elab.runFrontend`); enabling it links `-rdynamic` / Lean shared libs and inflates binary size.
- **Keep `Main.lean` razor-thin**: Put all testable logic in `MyApp.*` (`[[lean_lib]]`) so both `Main.lean` and `Tests.lean` import it directly.

---

## Quick Checklist
- [ ] New repos disable `autoImplicit` / `relaxedAutoImplicit` globally; legacy repos use file-local `set_option autoImplicit false` and preserve existing `module`/`lakefile` conventions.
- [ ] Every `GetElem` bounds predicate and every dependent-type key/accessor needed by TC search is an `abbrev`.
- [ ] Domain keys for `Std.HashMap` / `Std.DHashMap` derive `DecidableEq` + lawful `Hashable` (`mixHash`); JSON types use `Lean.Data.Json` + `deriving ToJson, FromJson`.
- [ ] In `module` repos: invariant-bearing structs use `private mk ::`, smart constructors stay non-`@[expose]`, macros/elaborators are `meta`, and executable `main` is `public def main`.
- [ ] Multi-state stacks implement `*Of` classes (`semiOutParam`) and disambiguate with `getThe`/`modifyThe`.
