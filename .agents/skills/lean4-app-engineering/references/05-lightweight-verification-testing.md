# 5. Lightweight Verification, Invariants & Testing at Boundaries

*Companion verified examples: [Examples/BoundaryVerification.lean](../examples/Examples/BoundaryVerification.lean)*

Use this guide to decide *what* to prove, *how* to automate proofs cheaply with Lean 4's decision procedures (`omega`, `grind`, `bv_decide`, `Std.WP` + `vcgen`), and *when to test instead of proving*. The goal of application engineering is **high-ROI correctness**: spend 5–20 lines of automated proof where bugs are expensive (bounds, state conservation, bit-packing, termination, parser/codec round-trips), and spend zero hours manually proving unstable business glue.

---

## 1. Pay-As-You-Go Verification: What to Prove vs. What to Test

| Prove (High ROI, Automated in Lean 4) | Test (High Churn / External World) |
| :--- | :--- |
| Array/slice/grid bounds (`omega`, `Fin`, `Vector`) | CLI flag ergonomics, log formatting, error message copy |
| Loop & recursion termination (`termination_by`) | Network/OS/filesystem failure handling & retries |
| Bit-level codecs, masks, endianness, overflow (`bv_decide`) | External API integration, HTTP/SQL interop |
| State-machine invariants & conservation laws (`Std.WP` + `vcgen`) | Performance / memory / Perceus linearity (`LEAN_ABORT_ON_NONLINEAR=1`) |
| Pure core spec ↔ fast tail-rec impl (`fun_induction` + `grind` + `@[csimp]`) | Concurrency interleavings & timeouts (`lake test`) |
| Parser/serializer round-trips on core ASTs | Heuristic scoring, UI/UX layout, exploratory prototypes |

### The `sorry` Hazard in Production Code
**Never leave `sorry` in compiled application code**, even temporarily on a "minor" bounds proof! While `sorry` in a value body panics at runtime via `sorryAx`, `sorry` in an **erased proof** (`arr[i]'sorry`) inhabits false bounds like `3 < 2`, completely bypassing bounds checks and causing **undefined memory corruption / segfaults** at runtime. Treat any `declaration uses 'sorry'` warning as a CI build failure (`lake --wfail build`).

---

## 2. `Bool`–`Prop`–`Decidable` Bridges & `Fin` APIs

- **Prefer `Option (Fin arr.size)` over `Option Nat`** for search/lookup APIs (`findIdx?`, `bsearchIdx`):
  - Zero runtime cost (`Fin` unwraps to `Nat`).
  - Callers immediately write `arr[idx]` with **zero re-checking** and zero `.get!` panics.
- **Dependent `if` (`if h : P then ... else ...`)**:
  Always name the condition `h` whenever the branch indexes an array, narrows a subtype, or recurses with a termination proof.
- **Delegating `Decidable` on wrapper types**:
  Defining `instance : LT LatencyMs where lt a b := a.ms < b.ms` does **not** make `<` decidable (typeclass synthesis won't unfold `LT.lt`). Delegate explicitly in 1 line:
  ```lean
  instance (a b : LatencyMs) : Decidable (a < b) :=
    inferInstanceAs (Decidable (a.ms < b.ms))
  ```
- **Guard against `Fin`'s silent `OfNat` wrap-around**: `(45 : Fin 10)` evaluates to `5`. Construct `Fin` via `⟨i, h⟩` with an explicit proof `h : i < n` (or `Fin.ofNat` only when modular arithmetic is intended).

---

## 3. Practical Termination Engineering (Without Getting Stuck)

### The 5-Step Workflow for Non-Structural Recursion
1. **Prototype with `partial def`** while iterating on the algorithm and testing behavior.
2. **Switch to total `def` + `termination_by <measure>`** (or write `termination_by?` to let Lean suggest a measure like `arr.size - i` or `hi - lo`).
3. **Use simultaneous `match xs, ys with`** — **never** `match (xs, ys) with` (tuple matching hides structural subterms from the termination checker!).
4. **Add preconditions to rule out non-terminating edge cases** (e.g. `div (n k : Nat) (hk : k ≠ 0)` makes `n - k < n` automatic).
5. **Discharge stubborn decreases**:
   - First check whether a local `have : ... := by omega` (or `by grind`) right before the recursive call unblocks Lean's default `decreasing_tactic`.
   - For helper-function size preservation (like `Array.swap` or `insertSorted`), prove a 1-line lemma using **`fun_induction myHelper <;> grind`**, then pass `decreasing_by grind [myHelper_size]`.

### When `partial` Is the Right Engineering Choice
Use `partial` deliberately when termination genuinely depends on the external world or dynamic data:
- Event loops, server accept loops, streaming readers (`dump` until EOF), symlink-aware filesystem walks.
- Recursive calls hidden inside higher-order combinators (`xs.map recFn`) where refactoring into explicit `attach` adds noise without value.
- **Remember**: `partial` is **not contagious** — calling a `partial` function (or using `while`/`repeat`) does not force callers to be `partial`. Its only cost is that `partial` functions are opaque to proofs and type-level reduction (and require `[Inhabited α]` / `[Nonempty α]` on the return type).

---

## 4. Lean 4's Four Automated Proof Engines for Engineers

### 1. `omega` — Linear Integer & Natural Arithmetic
Fast, predictable solver for `Nat`/`Int` inequalities, `Array`/`Vector`/`ByteArray` bounds, `Fin`, `hi - lo` termination measures, and `UInt*` conversions. Use `omega` as your default first-line bounds tactic.

### 2. `grind` + `fun_induction` — Data-Structure & Accumulator Automation
`grind` combines congruence closure, E-matching (`@[grind =]`, `@[grind ->]`), case splitting, and linear arithmetic. Paired with `fun_induction`, it crushes boilerplate induction proofs (including accumulator-equivalence proofs for `@[csimp]` and `Array.swap` length preservation) in 1 line:
```lean
private theorem fastSumAux_eq (acc : Nat) (xs : List Nat) :
    fastSumAux acc xs = acc + specSum xs := by
  fun_induction fastSumAux <;> grind [specSum]
```
Annotate your own invariant-preserving APIs with **`@[simp, grind =]`** (e.g. `(g.set ...).rows = g.rows`) so downstream callers get automated proof discharge for free — and use `(hr : r < g.rows := by grind)` on default bounds arguments when `omega` alone would need `simp`!

### 3. `bv_decide` — Bit-Level Protocols, Masks & Fixed-Width Arithmetic
`import Std.Tactic.BVDecide` provides a bit-blaster + SAT solver + compiled LRAT proof checker over `BitVec w`, `UInt8..64`, `Int8..64`, and `Bool`. Use it to prove:
- Wire-header bit-packing/unpacking round-trips (`WireHeader.decode (WireHeader.encode h) = h`),
- Bitmask/shift optimizations equivalent to reference specs,
- Absence of fixed-width integer overflow/underflow.

```lean
theorem WireHeader.decode_encode (h : WireHeader) :
    WireHeader.decode (WireHeader.encode h) = h := by
  cases h with
  | mk v f l =>
    simp only [decode, encode, WireHeader.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> bv_decide
```
**Trust-base note**: `bv_decide` checks its LRAT certificate using a compiled native checker (`Lean.ofReduceBool`), which adds `._native.bv_decide.ax_*` axioms to `#print axioms`. This is expected for `bv_decide` (not a `sorry` or soundness failure); do not flag `._native.bv_decide.ax_*` as an error when auditing axioms.

### 4. `Std.WP` + `vcgen` (`≥v4.35`) — Hoare-Logic Verification of Imperative `do` Code
*(Version note: **`Std.WP` + `vcgen`** was introduced in **Lean `v4.35+`**, superseding the deprecated `mvcgen` tactic in `Std.Do`; acknowledge its experimental status with `set_option experimental.vcgen true`. On **Lean `v4.28–4.34`**, use `import Std.Do` with `mvcgen` instead.)*

Use `Std.WP` to prove state invariants and error postconditions directly on monadic `do` programs (`StateM`, `ExceptT`, `for` loops) without manually unfolding `bind` chains:
```lean
open Std.WP

set_option experimental.vcgen true in
theorem transfer_conserves_total (amount : Nat) (total : Nat) :
    ⦃ fun (s : Nat × Nat) => s.1 + s.2 = total ⦄
      transfer amount
    ⦃ fun _ s => s.1 + s.2 = total;
      estack⟨fun _ s => s.1 + s.2 = total⟩ ⦄ := by
  unfold transfer
  vcgen with finish
```
- `estack⟨...⟩` supplies one exception postcondition per `ExceptT` layer in the transformer stack.
- `vcgen with finish` runs a `grind`-mode discharger sharing `vcgen`'s internal E-graph (pass `finish` or `intro`, not a general tactic like `grind`).
- Tag compositional specifications of helper functions with `@[spec]` so `vcgen` uses them automatically without unfolding.

---

## 5. Testing & CI Hygiene

1. **Compile-time pure unit tests with `#guard`**:
   - Put fast pure regression checks (`#guard expr == expected`) right next to the implementation or in a `section Tests` block — they run automatically on every `lake build`!
   - Under `module`, `#guard` runs in the `meta` phase, so add `meta import` for any imported modules it calls (or place tests in a non-`module` test file).
2. **Diagnostic & error-message regression tests with `#guard_msgs`**:
   - Lock down expected pretty-printing, macro error messages, and compiler output (`#guard_msgs in #eval ...`).
   - **Never put side-effectful file/network IO in `#eval`**: Lean re-evaluates `#eval` unpredictably during LSP refreshes and `stdin` is empty.
3. **Compiled runtime & integration test suite (`lake test`)**:
   - Configure `testDriver = "myAppTests"` in `lakefile.toml` (or `@[test_driver]` in `lakefile.lean`) with an executable returning `IO UInt32` (non-zero on failure). On repos without `testDriver`, inspect `lakefile.*` and run `lake exe <testTarget>`.
   - Run CI tests with **`LEAN_ABORT_ON_PANIC=1`** (catches silent `panic!`/`get!`/`a[i]!` corruption) and, on `v4.35+`, **`LEAN_ABORT_ON_NONLINEAR=1`** (catches Perceus cloning regressions on `.markLinear` paths)!
4. **Zero-warning / zero-`sorry` CI gate**:
   - Use **`lake --wfail build`** (fails on any warning, including `declaration uses 'sorry'`) as the project-wide zero-`sorry` gate.
   - Use `#print axioms MyTheorem` to audit individual critical theorems — do **not** rely on `#print axioms MyApp.main` alone, since `main` never references standalone spec theorems or `@[csimp]` replacement proofs!

---

## Quick Checklist
- [ ] `lake build` passes with zero `declaration uses 'sorry'` warnings across all built modules.
- [ ] Index-returning helpers return `Option (Fin arr.size)` rather than raw `Option Nat`.
- [ ] Wrapper `LT`/`LE` types declare delegated `Decidable` instances (`inferInstanceAs`).
- [ ] Pure algorithmic functions use `termination_by` + `omega`/`grind` (with `match x, y with`, not tuple match); `partial` is reserved for genuinely unbounded/IO loops.
- [ ] Bit-level codecs use `bv_decide`; stateful pure `do` invariants use `Std.WP` + `vcgen` (`≥4.35`) or `Std.Do` + `mvcgen` (`≤4.34`); fast tail-rec replacements use `fun_induction` + `grind` + `@[csimp]`.
- [ ] Pure tests run via `#guard` on `lake build`; IO, concurrency, `LEAN_ABORT_ON_PANIC=1`, and `LEAN_ABORT_ON_NONLINEAR=1` tests run in compiled executables.
