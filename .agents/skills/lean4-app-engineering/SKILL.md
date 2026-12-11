---
name: lean4-app-engineering
description: >-
  Software and systems engineering patterns for building real-world applications
  in Lean 4 (CLIs, servers, parsers, compilers, protocol engines, FFI wrappers,
  and libraries). Use when designing domain invariants, tuning Perceus/FBIP
  runtime performance and memory, writing IO/EIO/ST/async/concurrent code,
  structuring typeclasses/modules/Lake builds, adding lightweight verification
  or tests, or writing C FFI and DSLs. Do NOT use for pure mathematical theorem
  proving, Mathlib formalization, or standalone proof golfing.
---

# Lean 4 Application Engineering

Practical systems and software engineering patterns for building applications in
Lean 4 (verified against Lean `v4.36.0`, with compatibility guidance for older
toolchains).

## Step 0: Inspect the Host Repository First

Before writing or refactoring any Lean code, inspect the **host repository root**
(ignore files inside this skill's own `examples/` directory):

1. Read `lean-toolchain` to determine the exact Lean 4 version (see Version Gate
   below).
2. Check whether the repo uses `lakefile.toml` or `lakefile.lean`, and check for
   `testDriver` / `[[lean_exe]]` targets before running `lake test`.
3. Check `lake-manifest.json` for dependencies (e.g., `mathlib`, `batteries`).
4. Sample existing `.lean` files for a leading `module` header and `autoImplicit`
   settings:
   - **New or already-migrated repos**: Use `module` and set `autoImplicit = false`
     and `relaxedAutoImplicit = false` in `lakefile.toml` / `lakefile.lean`.
   - **Legacy / non-`module` repos**: Match the repo's existing convention — do
     **not** add `module` to a single file (a `module` file cannot import a
     non-`module` file) and use file-local `set_option autoImplicit false` rather
     than flipping global options mid-PR.

### Version Compatibility Gate

| Host `lean-toolchain` | Key Differences & Fallbacks |
| :--- | :--- |
| **`v4.35+` (target)** | Full support: `Std.WP` + `vcgen` (`experimental.vcgen`), `.markLinear` + `LEAN_ABORT_ON_NONLINEAR`, `precompileLibrary`, `Std.Async`/`Std.Http`, `Std.Sync.Semaphore`, `a...b` ranges, `module`, `String.Slice`/`ByteSlice`, erased-`world` C FFI ABI |
| **`v4.31–4.34`** | Use `Std.Do` + `mvcgen` (no `Std.WP`/`vcgen`), `dbgTraceIfShared` (no `.markLinear`), `precompileModules` (no `precompileLibrary`); `Std.Async` & `Std.Http` available |
| **`v4.28–4.30`** | Same as `4.31–4.34`, plus async lives under `Std.Internal.Async` (no `Std.Http`; `Std.Sync.Semaphore` absent in `≤4.29`) |
| **`v4.26–4.27`** | Use `[0:n]` slices/ranges instead of `a...b`; `module` stabilized in `4.27`; erased-`world` C FFI ABI applies (`≥4.26`) |
| **`≤v4.25`** | Classic imports (no `module`), `Substring` / `String.Iterator`, legacy C FFI ABI (trailing `lean_object *world` + 2-arg `initialize_<Mod>(1, lean_io_mk_world())`) |

---

## Core Engineering Principles

1. **Graduated precision**: Parse untrusted inputs once at boundaries into
   refined `private mk ::` structs with erased `Prop` fields. Reserve Tarski
   universes and indexed GADTs for closed schemas or typestate protocols where
   they eliminate bugs without `▸`/cast gymnastics.
2. **Proofs erase; uniqueness drives speed**: Types and `Prop`s erase completely,
   and single-computational-field structs (`Subtype`, `Fin`, `Vector`, newtypes)
   unwrap to zero overhead. Fast Lean preserves Perceus uniqueness (`RC == 1`)
   for in-place updates and constructor recycling (`reset`/`reuse`).
3. **Pay-as-you-go verification**: Automate high-ROI invariants (bounds,
   bit-packing, termination, stateful pure invariants, `@[csimp]` fast paths)
   and test high-churn IO/external behavior in compiled executables.
4. **Encapsulate interfaces & separate phases**: Hide internals behind `module`
   visibility (when adopted) and keep compiler/macro code in `meta` phases.

---

## Reference Routing (Read Relevant Guide(s) Before Coding)

Most non-trivial tasks span two pillars (e.g., in-place sized buffers span `01`
+ `02`; `StateRefT` / `Mutex` spans `02` + `03`). Read the matching reference
guide(s) first; open `examples/` only when you need a complete compilable Lean
`v4.36` reference pattern.

| Task / Symptom | Reference Guide | Verified 4.36 Example |
| :--- | :--- | :--- |
| Domain invariants, `private mk ::`, `Vector` vs `Array`, Tarski universes + `Std.DHashMap`, typestate GADTs, parameters vs indices, cast avoidance | [01-dependent-architecture.md](./references/01-dependent-architecture.md) | [DependentArchitecture.lean](./examples/Examples/DependentArchitecture.lean) |
| Perceus/FBIP uniqueness, `Array`/`ByteArray`/`String.Slice`/`ByteSlice`, `markLinear`, `ST.Ref`/`HashMap` in-place updates, TCO, `@[csimp]`, LCNF/IR traces | [02-runtime-performance-fbip.md](./references/02-runtime-performance-fbip.md) | [RuntimeFBIP.lean](./examples/Examples/RuntimeFBIP.lean) |
| `BaseIO`/`EIO`/`IO`/`ST`, CLI `main`, `do`-block rules, `StateT`/`ExceptT` order, `StateRefT`, `Validate`, `Std.Iter`, `Task`/`Promise`, `Std.Sync`, `Std.Async` | [03-effects-monads-concurrency.md](./references/03-effects-monads-concurrency.md) | [EffectsConcurrency.lean](./examples/Examples/EffectsConcurrency.lean) |
| `outParam`/`semiOutParam`, `GetElem`, `Coe*`, `LawfulBEq`/`Hashable`, `Lean.Data.Json`, `module` visibility (`@[expose]`/`abbrev`/`meta`), Lake 5.0 `lakefile.toml` & `.lean` | [04-typeclasses-api-modules.md](./references/04-typeclasses-api-modules.md) | [ApiModules.lean](./examples/Examples/ApiModules.lean) |
| What to prove vs test, `Fin`/`Decidable`, `termination_by`, `omega`/`grind`/`bv_decide`/`Std.WP`+`vcgen`, `#guard`, `#guard_msgs`, `lake test` | [05-lightweight-verification-testing.md](./references/05-lightweight-verification-testing.md) | [BoundaryVerification.lean](./examples/Examples/BoundaryVerification.lean) |
| C FFI (`@[extern]`, ≥4.26 ABI, `lean_external_class`, Lake `buildO`/`moreLinkLibs`), `Std.Internal.Parsec`, proof-carrying `String.Pos` scanners, `meta` DSLs/elaborators | [06-systems-ffi-metaprogramming.md](./references/06-systems-ffi-metaprogramming.md) | [SystemsDsl.lean](./examples/Examples/SystemsDsl.lean) |

---

## High-Impact Cross-Cutting Traps

- **`panic!` / `a[i]!` / `Option.get!` do NOT throw or abort by default**: They
  print to stderr and silently return `default`, bypassing `try`/`catch`! Use
  `Option`/`Except`/`EIO` for error handling and run CI/tests with
  `LEAN_ABORT_ON_PANIC=1`.
- **Silent RC=2 cloning in mutable refs & maps**: Calling `ref.get` then `ref.set`
  in `ST`/`StateRefT`/`Mutex.atomically`, OR `m[k]?` then `m.insert` on nested
  containers in `Std.HashMap`, bumps RC to 2 and causes $O(n^2)$ copying. Use
  `ref.modify`/`modifyGet` and `HashMap.modify`/`alter`.
- **Reading `xs.size` after `xs.toVector` clones `xs`**: Always bind
  `let n := xs.size` *before* `let mut out : Vector _ n := xs.toVector` so `xs`
  is dead before mutation begins.
- **Lean ≥4.26 C FFI ABI breaks old tutorials**: `@[extern]` `IO`/`EIO`/`BaseIO`
  functions take **NO trailing `world` parameter**, `BaseIO α` returns raw `α`
  (never `lean_io_result_mk_ok`), and `initialize_<Mod>(1)` takes 1 argument.
  Verify generated C signatures in `.lake/build/ir/*.c`.
- **`sorry` in erased proofs is memory corruption**: `sorry` in a value body
  panics via `sorryAx`, whereas `sorry` in a bounds proof (`arr[i]'sorry`)
  bypasses bounds checks and causes UB/segfaults.
- **Hidden $O(n)$ conversions**: `Array.toList`, `Array.mk`, `String.toList`,
  `String.ofList`, and `String.toByteArray` / `String.toUTF8` all copy in $O(n)$.
- **Never benchmark RC or run side-effectful IO in `#eval`**: The interpreter
  adds false RC sharing, has empty `stdin`, and re-runs unpredictably.

---

## Verification & Diagnostic Playbook

1. **Build & zero-`sorry` gate**:
   - Run `lake build` (or `lake --wfail build` in CI to fail on any warning,
     including `declaration uses 'sorry'` across all built modules).
   - Use `#print axioms MyTheorem` to audit individual critical theorems (note:
     `bv_decide` emits `._native.bv_decide.ax_*` axioms for its compiled LRAT
     checker; `#print axioms MyApp.main` alone will **not** catch `sorry` in
     standalone specs or `@[csimp]` lemmas).
2. **Runtime tests, profiling & fail-fast flags**:
   - Check `lake check-test` (or inspect `lakefile.*`) before running `lake test`;
     if no test driver is configured, run `lake exe <testTarget>`.
   - Run compiled test suites with `LEAN_ABORT_ON_PANIC=1` (and
     `LEAN_ABORT_ON_NONLINEAR=1` on `v4.35+` when testing `.markLinear` paths).
   - Profile native executables with `lake samply <exe>` (demangles Lean symbols).
3. **Inspect LCNF / IR locally** (always scope with `in` and remove before committing):
   ```lean
   set_option trace.Compiler.resetReuse true in      -- FBIP constructor reuse
   set_option trace.Compiler.explicitRc true in      -- Perceus inc/dec checks
   set_option trace.Compiler.explicitBoxing true in  -- unexpected scalar boxing
   set_option trace.Compiler.specialize true in      -- closure/class specialization
   set_option trace.compiler.ir.result true in       -- final C/LLVM IR
   def myHotFn ... := ...
   ```

---

## License & Attribution

Licensed under the BSD 3-Clause License (see [LICENSE](./LICENSE)). See
[NOTICE.md](./NOTICE.md) for upstream references and acknowledgments (including
*Functional Programming in Lean* and the Lean 4 standard library/compiler).
