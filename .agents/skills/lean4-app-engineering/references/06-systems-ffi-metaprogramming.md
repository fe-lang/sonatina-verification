# 6. Systems Programming, C FFI, Parsers & Application DSLs

*Companion verified examples: [Examples/SystemsDsl.lean](../examples/Examples/SystemsDsl.lean)*

Use this guide when interfacing with C/OS libraries (`@[extern]`, external objects, Lake native builds), writing zero-copy binary/text parsers, or building compile-time validated DSLs and macros that make dependently typed cores ergonomic for application developers.

---

## 1. Native C FFI (`@[extern]`, External Objects & Lake Native Builds)

Lean 4 compiles to C (and LLVM) with a direct C ABI defined in `<lean/lean.h>`. Follow the production pattern used in Lean's own standard library (`Std.Sync.Mutex`, `IO.Promise`) and native wrappers:

### Step 1: Opaque Resource Handle on the Lean Side
Hide raw native pointers behind a private `NonemptyType` so Lean code cannot forge or corrupt handles, and annotate read-only FFI arguments with **`@&`** (borrowed) to eliminate redundant RC traffic:

```lean
private opaque HandlePointed : NonemptyType
def Handle : Type := HandlePointed.type
instance : Nonempty Handle := HandlePointed.property

@[extern "mylib_handle_open"]
opaque Handle.open (path : @& String) : IO Handle

@[extern "mylib_handle_read"]
opaque Handle.read (h : @& Handle) (max : UInt32) : IO ByteArray

@[extern "mylib_handle_close"]
opaque Handle.close (h : @& Handle) : BaseIO Unit
```

### Step 2: Lean `≥v4.26` C ABI, External Classes & Ownership Discipline
In your C file (`#include <lean/lean.h>`):

1. **Critical Lean `≥v4.26` ABI rules (NO `world` argument; `BaseIO` ≠ `IO`!)**:
   Since Lean `v4.26.0`, `Void IO.RealWorld` is completely erased from C call signatures. **Always verify the exact emitted C prototype in `.lake/build/ir/<Mod>.c`!**
   - **NO trailing `lean_object *world` parameter** on `@[extern]` `IO`, `EIO`, or `BaseIO` C functions:
     - `Handle.open (path : @& String) : IO Handle` → `LEAN_EXPORT lean_obj_res mylib_handle_open(b_lean_obj_arg path)`
     - `Handle.read (h : @& Handle) (max : UInt32) : IO ByteArray` → `LEAN_EXPORT lean_obj_res mylib_handle_read(b_lean_obj_arg h, uint32_t max)`
     - `Handle.close (h : @& Handle) : BaseIO Unit` → `LEAN_EXPORT lean_obj_res mylib_handle_close(b_lean_obj_arg h)`
   - **`IO α` / `EIO ε α` return convention**: Return `lean_io_result_mk_ok(boxed_val)` or `lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)))`. Because `EST.Out` has a polymorphic payload slot, **scalars inside `IO` MUST be boxed** (`IO Bool` → `lean_io_result_mk_ok(lean_box(1))`; `IO UInt32` → `lean_io_result_mk_ok(lean_box_uint32(u))`; `IO Unit` → `lean_io_result_mk_ok(lean_box(0))`).
   - **`BaseIO α` return convention**: `ST.Out` unwraps directly to raw `α`! **NEVER wrap a `BaseIO` return value in `lean_io_result_mk_ok`** (doing so causes immediate memory corruption / segfault!).
     - `BaseIO UInt32` → returns raw `uint32_t`
     - `BaseIO Bool` → returns raw `uint8_t` (`0` or `1`)
     - `BaseIO String` / `BaseIO Handle` → returns `lean_obj_res` directly
     - `BaseIO Unit` → returns `lean_box(0)` directly
   - *(Legacy `≤v4.25` note: older toolchains passed a trailing `lean_obj_arg world` parameter and returned `lean_io_result_mk_ok` for `BaseIO` as well.)*

2. **Register a `lean_external_class` once, thread-safely** (Lean elaborates and runs `Task`s across multiple threads!):
   ```c
   static void mylib_finalize(void *ptr) {
       mylib_ctx *ctx = (mylib_ctx *)ptr;
       /* idempotently close FDs / release native memory */
       free(ctx);
   }
   static void mylib_foreach(void *ptr, b_lean_obj_arg f) {
       /* If `ctx` stores any `lean_object*` fields, call `lean_apply_1(f, obj)` on each! */
       (void)ptr; (void)f;
   }

   /* POSIX example (for Windows, use InitOnceExecuteOnce / C11 call_once,
      or register from a Lean `@[init]` C function which runs single-threaded at module init): */
   static lean_external_class *g_cls = NULL;
   static pthread_once_t g_cls_once = PTHREAD_ONCE_INIT;
   static void init_cls(void) {
       g_cls = lean_register_external_class(mylib_finalize, mylib_foreach);
   }
   static lean_external_class *get_cls(void) {
       pthread_once(&g_cls_once, init_cls);
       return g_cls;
   }
   ```
   When the last Lean reference to a `Handle` drops (`RC → 0`), Lean automatically invokes `mylib_finalize` — deterministic RAII cleanup even across exceptions. Still expose an explicit idempotent `close` (marking `fd = -1`) for eager deterministic release.

3. **Match RC ownership & scalar boxing strictly**:
   - **`@&` parameter → `b_lean_obj_arg` (borrowed)**: Do **NOT** call `lean_dec` on it; if you retain or return it, call `lean_inc` first!
   - **Non-`@&` parameter → `lean_obj_arg` (owned)**: Your C function takes ownership and **MUST** consume it (forward into a returned object or call `lean_dec`). Failing to `lean_dec` leaks; decrementing a borrowed arg causes use-after-free.
   - **Direct unboxed scalar ABI** (params, pure returns, `BaseIO` returns): `UInt8`→`uint8_t`, `UInt16`→`uint16_t`, `UInt32`→`uint32_t`, `UInt64`→`uint64_t`, `USize`/`ISize`→`size_t` (two's-complement unsigned in generated C), `Bool`→`uint8_t`, `Float`→`double`, `Float32`→`float`.
   - **Boxed polymorphic slots** (`IO α`, `Option α`, `Array α`, generic ctor fields): `Unit`/`false`/`none` → `lean_box(0)`, `true` → `lean_box(1)`, `UInt32` → `lean_box_uint32(u)`, `Option.some val` → `lean_object *s = lean_alloc_ctor(1, 1, 0); lean_ctor_set(s, 0, val);`.
   - **Essential `<lean/lean.h>` accessors & borrow trap**:
     - External objects: `lean_alloc_external(get_cls(), ptr)` / `lean_get_external_data(obj)`
     - `ByteArray`: `lean_object *arr = lean_alloc_sarray(1, size, size); memcpy(lean_sarray_cptr(arr), buf, size);` (read with `lean_sarray_cptr(b)` / `lean_sarray_size(b)`)
     - `String`: `lean_string_cstr(s)` (NUL-terminated UTF-8) / `lean_mk_string(cstr)` / `lean_mk_string_from_bytes(ptr, len)`
     - `Array`: `lean_array_size(a)` / **`lean_array_get_core(a, i)`** — **WARNING: returns `b_lean_obj_res` (BORROWED)!** You MUST call `lean_inc` before returning an element or storing it in a new constructor!

### Step 3: Wiring Native C Code in `lakefile.lean` (Avoid the `precompileModules` SIGSEGV Trap!)
Use `lakefile.lean` (`open Lake DSL System` — legacy `extern_lib` is deprecated in Lake 5.0).

**Critical Lake 5.0 trap**: `precompileModules := true` builds per-module `.dylib`/`.so` files via `Module.recBuildDynlib`, which **does NOT link `moreLinkObjs`**! Passing only `moreLinkObjs := #[mylib.o]` with `precompileModules := true` compiles cleanly and then **crashes `lean` with SIGSEGV (exit 139)** when `#eval` or a macro calls your `@[extern]` function!

To support both compiled binaries AND `#eval`/macros/elaborator execution (including within sibling modules of the same library), build both `.o` (static link for executables) and `.so`/`.dylib` (dynamic link for precompiled modules):
```lean
import Lake
open Lake DSL System

target mylib.o pkg : FilePath := do
  let srcJob ← inputTextFile (pkg.dir / "native" / "mylib.c")
  let oFile := pkg.buildDir / "native" / "mylib.o"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  buildO oFile srcJob weakArgs #["-fPIC"] "cc" getLeanTrace

target mylib.so pkg : Dynlib := do
  let oJob ← mylib.o.fetch
  let libFile := pkg.sharedLibDir / nameToSharedLib "mylib"
  buildLeanSharedLib "mylib" libFile #[oJob] #[]

lean_lib MyLib where
  precompileModules := true
  moreLinkObjs := #[mylib.o]
  moreLinkLibs := #[mylib.so]
```
- **Always pass `getLeanTrace`** to `buildO` so upgrading the Lean toolchain recompiles native objects against the new `lean.h`.
- *(Alternative on `v4.35+` for libraries only called by *external* downstream libraries: `precompileLibrary := true` + `moreLinkObjs := #[mylib.o]` links `mylib.o` into the library's shared lib, though sibling modules inside the same `lean_lib` won't load it.)*
- **Calling Lean from C (`@[export my_lean_fn]`)**: On Lean `≥v4.26`, `initialize_<RootMod>` takes **1 argument** (`uint8_t builtin`) and already calls `lean_initialize_runtime_module()` internally:
  ```c
  lean_object *res = initialize_MyLib(1 /* builtin */);
  if (lean_io_result_is_ok(res)) { lean_dec_ref(res); }
  else { lean_io_result_show_error(res); lean_dec_ref(res); return 1; }
  lean_io_mark_end_initialization();
  lean_init_task_manager();       /* required if Lean code uses Task / Std.Async */
  /* ... call @[export] functions (no trailing `world` arg on ≥4.26!) ... */
  lean_finalize_task_manager();
  ```
  *(On legacy `≤v4.25`, `initialize_<RootMod>` took 2 args: `(1, lean_io_mk_world())`.)*
- **Encapsulating `unsafe`**: Isolate `unsafe` APIs (`evalExpr`, raw pointers) in `private unsafe def fooUnsafe` behind a safe `@[implemented_by fooUnsafe]` boundary.

---

## 2. Text & Binary Parsing Patterns

Choose the right parsing tool for the job:

| Use Case | Recommended Tool | Why |
| :--- | :--- | :--- |
| Config files, query languages, small grammars | `Std.Internal.Parsec.String` / `Std.Internal.Parsec.ByteArray` | Clean monadic combinators (`pstring`, `pchar`, `satisfy`, `many1Chars`, `ws`, `attempt`) with byte-offset error reporting |
| High-throughput lexers, protocol headers, logs | Proof-carrying `String.Pos` scanner or `String.Slice` / `ByteSlice` (`≥4.27`) | Zero intermediate allocations, zero unchecked byte indexing, UTF-8 safe by construction |
| Incremental / chunked I/O streams (TCP, PTY, pipes) | Stateful chunk buffer (`incomplete : ByteArray` + `text : String`) | Handles multi-byte UTF-8 code points and `\r\n` split across arbitrary read boundaries |
| Fixed-width binary frames | `ByteSlice` + `BitVec` / `UInt*` + `bv_decide` | Zero-copy slicing + machine-checked round-trip proofs |

### Proof-Carrying UTF-8 Scanning (Lean `≥v4.27` Idiom)
Never iterate over a `String` by converting to `List Char` or incrementing raw byte indices manually. Use `s.startPos` / `s.endPos` with proof-carrying `pos.get h` and `pos.next h`:
```lean
let mut pos := s.startPos
while h : pos ≠ s.endPos do
  let c := pos.get h
  ...
  pos := pos.next h
```
In Lean `≥4.27`, **`String.drop` / `trimAscii` / `sliceTo` / `sliceFrom` return `String.Slice`** (not `String`!), and `String.Slice.split '/'` returns a zero-copy `Std.Iter` of `String.Slice` — call `.copy` only once when storing owned `String`s. *(Edge case: `"".split '/'` yields a single empty slice `#[(empty)]`, so check `raw == "/"` explicitly when splitting URL paths!)*

---

## 3. Application DSLs, Macros & Compile-Time Validators

Metaprogramming in Lean 4 is a **superpower for dependently typed application UX**:
- Wrap complex indexed cores (typestate `Session`, schema membership witnesses, typed queries) behind tiny macros so callers never write `by repeat constructor` or read raw unfolded type errors.
- Validate static literals (`route! "/users/:id"`, SQL fragments, regexes, config templates, format strings) **at compile time** so malformed patterns fail `lake build` with precise source-span errors (`throwErrorAt`) instead of crashing in production!

### Phase-Clean Compile-Time Elaborator Under `module`
```lean
module
public meta import Lean   -- compile-time only; never linked into runtime binaries!
public section

syntax:max "route! " str : term

@[term_elab «termRoute!_»]
meta def elabRouteLit : Lean.Elab.Term.TermElab := fun stx _ => do
  match stx with
  | `(route! $s:str) =>
    -- Parse & validate `s.getString` at compile time, calling `throwErrorAt s "..."` on error,
    -- then construct a checked `RoutePattern` term with `elabTerm`!
    ...
  | _ => Lean.Elab.throwUnsupportedSyntax
```

### Engineering Best Practices for Application Metaprograms
1. **Separate compiler phases with `meta` (without banning lightweight data modules)**:
   - Put `public meta import Lean` (exported macros/elaborators) or `meta import Lean` (file-local macros) in `module` files, and mark macro helpers/elaborators **`meta def`**.
   - **Never pull umbrella `import Lean`, `Lean.Elab`, or `Lean.Meta` into runtime code** — doing so bloats executables with the entire Lean compiler! *(Lightweight leaf data modules such as **`Lean.Data.Json`** are safe in runtime code — see [04-typeclasses-api-modules.md](./04-typeclasses-api-modules.md).)*
2. **Emit pinpoint diagnostics & LSP quick-fixes**:
   - Always pass the specific offending syntax node to **`throwErrorAt stx "..."`** (never bare `throwError`, which underlines the whole outer expression).
   - Use **`Lean.MessageData.hint`** or **`Lean.Meta.Tactic.TryThis.addSuggestion`** / **`addSuggestions`** for interactive quick-fixes in VS Code / LSP.
3. **Choose the lightest metaprogramming layer**:
   - **Layer 1 (`macro` / `macro_rules`)**: Pure syntax-to-syntax desugaring (e.g. `macro "step!" op:term ";;" rest:term : term => `(Session.seq $op $rest)` or auto-discharging evidence arguments with `by repeat constructor`) — simplest, cleanest, zero `Lean` imports needed!
   - **Layer 2 (`@[term_elab]` / `@[command_elab]`)**: Compile-time parsing/validation of literals (`route!`, embedded SQL/HTML), inspecting expected types, emitting custom `throwErrorAt` errors.
   - **Layer 3 (`SimpleScopedEnvExtension` + `registerBuiltinAttribute`)**: Declarative compile-time registries (HTTP route tables, JSON/codec registries, CLI command dispatchers). Note: if an attribute generates `meta` helpers in a `module`, mark generated decls `meta` (`markMeta`) when `(← getEnv).header.isModule`.
4. **Raw string literals (`r#"..."#`)**: Use raw strings for embedded SQL, regexes, HTML/JS templates, or JSON fixtures to avoid backslash-escaping noise.

---

## Quick Checklist
- [ ] C FFI handles use `private opaque ...Pointed : NonemptyType` + thread-safe `lean_register_external_class` + idempotent finalizer & explicit `close`.
- [ ] C FFI matches the Lean `≥4.26` ABI (verified in `.lake/build/ir/*.c`): NO trailing `world` arg, `BaseIO α` returns raw `α` (not `lean_io_result_mk_ok`), `IO α` boxes scalars inside `lean_io_result_mk_ok`, `@&` params are borrowed, owned params are consumed/`lean_dec`'d, `lean_array_get_core` elements are `lean_inc`'d before returning/storing, and C embedding calls 1-arg `initialize_<Mod>(1)` + `lean_io_mark_end_initialization()`.
- [ ] Native C builds in `lakefile.lean` open `System`, pass `getLeanTrace` to `buildO`, and wire `moreLinkLibs` (shared lib) alongside `moreLinkObjs` whenever `precompileModules := true`.
- [ ] Scanners use proof-carrying `String.Pos` (`pos.get h` / `pos.next h`), `String.Slice`, or `ByteSlice` instead of `List Char` or unchecked byte offsets.
- [ ] Application macros/elaborators are marked `meta` (with `meta import Lean` — never umbrella `import Lean` in runtime code) and emit `throwErrorAt` errors on invalid literals.
