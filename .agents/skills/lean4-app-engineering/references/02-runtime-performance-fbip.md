# 2. Runtime Performance, Perceus/FBIP & Memory Model

*Companion verified examples: [Examples/RuntimeFBIP.lean](../examples/Examples/RuntimeFBIP.lean)*

Use this guide whenever performance, memory allocation, in-place mutation, zero-copy parsing, or compiled code size matters. Lean 4 is a **strict, natively compiled (via C / LLVM), reference-counted** language powered by the **Perceus** memory model and **FBIP** (Functional But In-Place) reuse analysis. Writing fast Lean 4 does *not* require abandoning pure functional code — it requires preserving **uniqueness (`RC == 1`)** and understanding erasure and representation.

---

## 1. Proof Erasure & Runtime Memory Layout

The Lean 4 compiler completely erases all `Sort u` types and all `Prop` proofs (and proof-returning computations) before code generation:

- **Zero-cost wrappers**: Any `structure` (or single-constructor `inductive`) with **exactly one non-type, non-proof field** is completely unwrapped at runtime:
  - `{ x : α // P x }` (`Subtype`) → identical to `α`
  - `Fin n` → identical to `Nat`
  - `Vector α n` → identical to `Array α`
  - `structure Port where val : UInt16; nonzero : val ≠ 0` → identical to `UInt16` (`uint16_t`)
- **Unboxed scalars & immediates**:
  - Constructors with zero computational fields (`true`, `false`, `none`, enum tags) are **tagged immediate integers**, never heap allocated.
  - Small `Nat` / `Int` values fit in tagged machine words (falling back to GMP/bignum only on overflow — never unary!).
  - `UInt8`/`16`/`32`/`64`, `Int8`/`16`/`32`/`64`, `USize`, `ISize`, `Float`, `Float32`, `Bool`, `Char` are unboxed machine scalars and are packed inline in constructor scalar areas (via `lean_ctor_get_uint*`).
- **Special runtime types & hidden $O(n)$ conversion traps**:
  - **`Array α`**: Logically `structure Array α where toList : List α`, but at runtime a contiguous pointer array (`lean_array_object`). **Trap**: Calling `Array.mk` or `Array.toList` in runtime code performs an **$O(n)$ allocation/copy**! Keep `.toList` in proofs only; use `Array.emptyWithCapacity`, `push`, `set`, `swap`, `modify`, `foldl`, and `Std.Iter` at runtime.
  - **`ByteArray` / `FloatArray`**: Unboxed contiguous byte/double arrays (`lean_sarray_object`). Prefer `ByteArray` / `FloatArray` for dense or hot numeric/binary buffers (since `Array UInt8` / `Array Float` boxes each scalar in a pointer array; reserve `Array UInt8`/`Array Float` for cases requiring generic `Array α` polymorphism such as `Vector` or `ToJson`).
  - **`String`**: UTF-8 byte buffer + cached character count (`m_length` in `lean_string_object`). **Traps**: `String.ofList` (formerly `String.mk`), `String.toList`, **`String.toByteArray`**, and its alias **`String.toUTF8`** all allocate and copy in $O(n)$! On Lean `≥4.27`, chain zero-copy **`String.Slice`** operations (`trimAscii`, `drop`, `dropEnd`, `dropPrefix`, `dropSuffix`, `sliceTo`, `sliceFrom`, `find?`, `split`), **`sl.Subslice`** (on `sl : String.Slice`), and **`ByteSlice`** (`buf.toByteSlice start stop`), calling `.copy` **once** at the boundary when a standalone `String`/`ByteArray` is needed. (Note: `String.Slice` does not cache character length — use `.isEmpty` or `.utf8ByteSize`, not `.length`.)

---

## 2. Perceus Reference Counting & FBIP (In-Place Mutation & Reuse)

Lean has no tracing GC and no cyclic heap graphs in pure code. Every heap object carries a reference count:
- **In-place array & map updates**: `Array.set`, `Array.swap`, `Array.push`, `ByteArray.set`, `String.append`, `Std.HashMap.insert`, `Std.DHashMap.insert`, and `Vector.set` check `lean_is_exclusive(o)` (`RC == 1`) and **mutate in place** when uniquely owned, copying only if `RC > 1`.
- **Constructor recycling (`reset` / `reuse`)**: When a function destructures an inductive value (`List.cons`, `BinTree.node`, AST nodes) whose `RC == 1` and constructs a same-sized constructor in the same branch, the LCNF compiler emits `reset[k]` + `reuse` to overwrite the heap cell in place with zero allocation:
  ```lean
  -- Under `set_option trace.Compiler.resetReuse true in`:
  --   let _x.6 := reset[3] x.1;
  --   ...
  --   let _x.10 := reuse _x.6 in ctor_1[BinTree.node] _x.7 _x.8 _x.9;
  ```

### The Six Uniqueness Traps That Silently Trigger $O(n)$ Copies

1. **Holding a live alias across an update**:
   ```lean
   -- BAD: `arr` is still live for `arr.size` after `arr.push x` -> RC == 2 -> full copy!
   let arr2 := arr.push x
   IO.println arr.size

   -- GOOD: read scalar metadata BEFORE consuming `arr`, and shadow the binding
   let n := arr.size
   let arr := arr.push x
   ```
   **Subtle `toVector` instance of this trap**: Writing `let mut out := xs.toVector; for h : i in 0...xs.size do ...` reads `xs.size` *after* `xs.toVector`, keeping `xs` alive (`RC == 2`) and cloning the entire array! Always bind **`let n := xs.size` BEFORE `let mut out : Vector _ n := xs.toVector`** and iterate `for h : i in 0...n do`.
2. **`ST.Ref` / `StateRefT` / `Mutex.atomically` `get` followed by `set` (classic killer bug)**:
   `ref.get` increments the stored object's RC to 2 (the ref still holds a pointer!). Calling `let a ← ref.get; ref.set (a.push x)` copies the entire `Array`/`HashMap` on **every single push**, turning $O(n)$ into $O(n^2)$!
   - **Fix**: For pure state transitions, **use `modify` / `modifyGet`** (`ref.modify (·.push x)` or `modifyThe σ ...`). Internally `ST.Prim.Ref.modifyUnsafe` calls `Ref.take` (replacing the cell with a sentinel so RC stays 1), applies `f` in place, and calls `Ref.put`.
   - When an update genuinely requires `IO`/`EIO` between reading and writing (where pure `modify` does not apply), use `ref.swap empty` (moving ownership out while computing) or `Std.Mutex.atomically` with a `modify` step once the effect finishes.
3. **Nested-container RC=2 trap inside `Std.HashMap` / `Std.DHashMap`**:
   Updating a nested `Array` or inner map via `let arr := (m[k]?.getD #[]).push x; m.insert k arr` keeps `arr` referenced inside `m` (`RC == 2`), cloning `arr` in $O(n)$ on every insert!
   - **Fix**: Always use **`Std.HashMap.modify`** (for existing keys) or **`Std.HashMap.alter`** (for upsert/delete):
     ```lean
     m.alter k fun
       | some arr => some (arr.push x)
       | none     => some #[x]
     ```
     Internally, `modify`/`alter` temporarily swaps the bucket slot to `.nil` before calling `f`, keeping the nested `Array` at `RC == 1` for true in-place `.push`!
4. **Keeping an unconsumed container inside a `structure` field while updating it**:
   Destructure the struct (`let { buf, count } := st; let buf := buf.push x; { buf, count := count + 1 }`) — if `st` itself stays live elsewhere, `st.buf` has `RC ≥ 2`.
5. **Accidental borrowing vs. owned parameters (`@&`)**:
   Lean's `InferBorrow` pass infers borrowed parameters (`@&`) automatically to skip `inc`/`dec` pairs when an argument is only read. A borrowed parameter cannot be consumed uniquely for in-place updates; leave borrowing to the compiler in pure Lean code and use explicit `@&` primarily on `@[extern]` FFI signatures ([06-systems-ffi-metaprogramming.md](./06-systems-ffi-metaprogramming.md)).
6. **Using `let mut arr : Array α` directly in `for h : i in 0...arr.size`**:
   The loop binds `h` against the initial `arr✝.size`, losing size invariance across mutations. Bind `let n := xs.size`, convert via `let mut out : Vector _ n := xs.toVector` (zero cost!), mutate `out := out.set i ...`, and return `out.toArray`.

---

## 3. Verifying Uniqueness & Linearity in Lean 4

### First-Class Linearity Checking (`v4.35+`): `markLinear` + `LEAN_ABORT_ON_NONLINEAR`
Lean `v4.35+` provides `.markLinear` on `Array`, `Vector`, `ByteArray`, `FloatArray`, `String`, `Std.HashMap`, and `Std.DHashMap` (plus `.propagateMark` on `Array`, `Vector`, `ByteArray`, `FloatArray`, and `String`):
- **Logically a no-op**: `@[simp, grind =] theorem markLinear_eq : xs.markLinear = xs := rfl` — zero proof disruption!
- **At runtime**: First ensures `xs` is exclusive (copying once if already shared) and sets a permanent linearity bit (`LEAN_LINEAR_MARK_MASK`). When the environment variable **`LEAN_ABORT_ON_NONLINEAR`** is **set** (any value, even `0` — unset to disable!), any subsequent non-linear copy panics immediately (`lean_internal_panic`).
- **Critical placement rules (avoid the sticky-bit crash trap!)**:
  1. **Never put `.markLinear` inside a general-purpose public library function that returns the container**: (a) There is no `unmarkLinear`, so returning a marked container causes any caller that legitimately shares it (e.g. logging + comparing) to panic under `LEAN_ABORT_ON_NONLINEAR`; and (b) marking *inside* the callee silently copies already-shared caller input instead of catching caller-side sharing!
  2. **Put `.markLinear` in two places only**: (a) on **internal scratch buffers** that never escape the function, and (b) at **caller/test pipeline entrypoints** (`scaleInPlace arr.markLinear factor`) in CI tests to prove the entire owned lifecycle is linear.

### `dbgTraceIfShared` (All Lean 4 Versions, Fallback for `≤v4.34`)
`dbgTraceIfShared "label" val` prints `shared RC label` to `stderr` if `RC > 1`. Four rules for reliable testing:
1. **Never benchmark or test RC in `#eval`**: The interpreter holds extra references and reports false sharing everywhere. **Always compile a native executable with `lake build`.**
2. **Defeat constant folding**: Passing a literal `#[3, 1, 2]` lets the compiler fold the computation at compile time. Feed dynamic input from `stdin` / CLI args.
3. **Defeat dead-code elimination (DCE)**: An unused `let` alias gets eliminated by LCNF, hiding sharing. Observe *both* values when writing a negative sharing test.
4. **Expect copy-once**: A shared array logs `shared RC` only on the *first* mutating op — the newly copied array immediately has `RC == 1`.

---

## 4. Tail Recursion, Specialization & `@[csimp]`

### Tail-Call Optimization (TCO) Rules
- Lean **only** eliminates **direct self-tail-calls** (`f` calling `f` in tail position).
- **Mutual tail recursion (`f → g → f`) is NOT tail-call optimized** and will overflow the C stack on deep inputs (~100k–250k frames). Rewrite mutual loops as a single state-tagged self-tail loop, `for`/`while` in `Id.run`, or a `Std.Iter` pipeline.
- **Keep stack-safe accumulators + clean specs using `@[csimp]`**:
  Write a simple structural specification `specSum` and a tail-recursive `fastSum`, prove `@specSum = @fastSum` (zero parameters, `public` under `module`), and tag it `@[csimp]`:
  ```lean
  @[csimp]
  theorem specSum_eq_fastSum : @specSum = @fastSum := by ...
  ```
  Every subsequent compiled caller executes `fastSum`, while proofs keep reasoning against `specSum`! Prefer `@[csimp]` (kernel-verified) over `@[implemented_by]` (unchecked `unsafe` escape hatch).

### Compiler Attributes That Matter in Practice
- **`@[inline]` / `@[always_inline]`**: Essential on monad combinators, thin wrappers (`Vector`, `ByteSlice`), and higher-order loop helpers so closures and `Option`/`Prod` allocations vanish before RC insertion.
- **`@[specialize]`**: Specializes polymorphic/higher-order functions (`f : α → β`, `[Monad m]`, `[BEq α]`) on known call-site arguments, eliminating indirect closure calls and dictionary lookups.
- **`@[never_extract]`**: Prevents the `ExtractClosed` pass from hoisting a runtime-effectful or linearity-marking expression (`markLinear`, `Void.mk`) out as a global closed constant.
- **`Array.emptyWithCapacity n` / `Std.HashMap.emptyWithCapacity (capacity := n)`**: Always pre-size hot containers when the target size is known or estimable.

---

## 5. Inspecting Lean 4.36 LCNF & IR Directly

Never guess whether Lean specialized a closure, unboxed a scalar, or inserted `reset`/`reuse` — inspect the compiler passes on a single definition (always use `in` and remove traces before committing):

```lean
set_option trace.Compiler.specialize true in      -- higher-order & typeclass specialization
set_option trace.Compiler.resetReuse true in      -- FBIP constructor reset/reuse insertion
set_option trace.Compiler.inferBorrow true in     -- borrowed (@&) vs owned parameter inference
set_option trace.Compiler.explicitRc true in      -- Perceus inc/dec placement
set_option trace.Compiler.explicitBoxing true in  -- unexpected scalar boxing/unboxing
set_option trace.Compiler.result true in          -- final LCNF before IR lowering
set_option trace.compiler.ir.result true in       -- final IR emitted to C/LLVM
def myHotFn ... := ...
```

*(Note the capitalization in Lean 4.36: LCNF passes use `Compiler.*`; the final IR pass uses lowercase `compiler.ir.result`.)*

What to look for in traces:
- **`inc` right before `Array.set` / `push` / `HashMap.insert`** → accidental sharing; check for live aliases, `xs.size` read after `toVector`, or `get`+`set`.
- **`box` / `unbox` inside tight loops** → polymorphic container holding scalars (`Array UInt8` instead of `ByteArray`), or unspecialized generic function missing `@[specialize]`.
- **Missing `reset`/`reuse` on tree/list transforms** → constructor arity/scalar layout mismatch between input and output constructor, or input variable still live later in the branch.

---

## Quick Checklist
- [ ] Hot numeric/byte buffers use `ByteArray`/`FloatArray`/`ByteSlice`/`String.Slice`, avoiding `Array.mk`/`Array.toList`/`String.ofList`/`String.toList`/`String.toByteArray`/`String.toUTF8` on hot paths.
- [ ] Every `xs.toVector` loop binds `let n := xs.size` *before* consuming `xs`.
- [ ] Pure `ST.Ref`/`StateRefT`/`Mutex.atomically` updates use `modify`/`modifyGet`; nested `Std.HashMap` container updates use `HashMap.modify`/`alter`.
- [ ] `.markLinear` is used only on non-escaping scratch buffers or caller/test entrypoints (never returned from public APIs), verified in compiled binaries with `LEAN_ABORT_ON_NONLINEAR=1`.
- [ ] Deep loops use direct self-tail-recursion, `for`/`while`, or `Std.Iter` (never mutual tail recursion).
- [ ] Hot loops have been spot-checked with scoped `set_option trace.Compiler.* true in` (and traces removed before commit).
