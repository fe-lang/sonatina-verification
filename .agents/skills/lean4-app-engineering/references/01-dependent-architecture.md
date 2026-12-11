# 1. Dependent-Type Application Architecture

*Companion verified examples: [Examples/DependentArchitecture.lean](../examples/Examples/DependentArchitecture.lean)*

Use this guide when designing domain types, invariants, state machines, schemas, typed configurations, or core ASTs in a Lean 4 application. The central rule of dependently typed software engineering in Lean 4 is **graduated precision**: reach for the *simplest* type-level mechanism that makes illegal states unrepresentable without leaking implementation details into downstream signatures or triggering `▸`/cast gymnastics.

---

## 1. The Invariant Spectrum: Pick the Right Mechanism

Prefer mechanisms earlier in this ladder unless a later one pays for itself:

| Level | Pattern | Runtime Cost | Best For | Avoid When |
| :--- | :--- | :--- | :--- | :--- |
| 1 | **Opaque smart constructor** (`structure` with `private mk ::` + erased `Prop` fields) | Zero (proofs erased; single non-proof field unwraps) | `Port`, `NonEmptyString`, `Email`, `BoundedBuffer`, validated IDs | Unvalidated scratch structs inside parsers |
| 2 | **Subtype** (`{ x : α // P x }`, `Fin n`) | Zero (unwraps to `α`) | Function preconditions/postconditions, bounds-carrying indices (`Option (Fin arr.size)`) | Complex multi-field domain types (use a named `structure` instead) |
| 3 | **Array-backed sized / sliced types** (`Vector α n`, `String.Slice`, `sl.Subslice`, `ByteSlice`) | Zero over `Array`/`ByteArray`/offset pairs | Fixed-length numeric/frame buffers, zero-copy parsers (`≥4.27`), `let mut` loops needing constant length | Dynamic growable buffers where size varies per branch |
| 4 | **Tarski universe** (`Code` inductive + `abbrev asType : Code → Type`) + **`Std.DHashMap`** | Same as tagged dispatch / hash map | Closed external type sets (SQL, JSON/RPC, FFI, config schemas) where behavior branches on the type | Open user-extensible sets (use typeclasses instead) |
| 5 | **Indexed family (GADT)** (`inductive Op : S → S → Type`) | Tagged constructors (indices erased if `Prop`, kept if `Type`-relevant) | Protocol typestates, well-typed core IR/ASTs, deterministic proof-carrying witnesses | General collection types (never replace `Array`/`List` with inductive `Vect`) |

### Why Lean 4 Prefers Erased Invariants Over Indexed Collections
Unlike Idris or older Agda tutorials, **never write an inductive cons-list `Vect α n` for application data**:
- Lean's stdlib `Vector α n` is `structure Vector (α : Type u) (n : Nat) where toArray : Array α; size_toArray : toArray.size = n`. It gives $O(1)$ indexing, Perceus in-place updates, `#v[...]` literal syntax, and zero runtime overhead over `Array α` ([02-runtime-performance-fbip.md](./02-runtime-performance-fbip.md)).
- `String` (`≥4.27`) is `ByteArray` + erased `isValidUTF8`; `s.Pos` (on `String` or `String.Slice`) and `sl.Subslice` (on `sl : String.Slice`, e.g., `s.toSlice.Subslice`) give compile-time UTF-8 boundary validity with zero copying.
- Prefer **unbundled `.Raw` + `.Raw.WF`** (`Std.DHashMap.Raw`, `Std.HashMap.Raw`, `Std.TreeMap.Raw`) only inside **nested inductive types** (e.g., `inductive MyJson | obj (fields : Std.HashMap.Raw String MyJson)`), where Lean's nested-inductive reduction cannot lift a bundled `WF` proof field across the recursive type parameter. Everywhere else, use the bundled `Std.HashMap` / `Std.DHashMap` / `Std.TreeMap`.

---

## 2. Parse, Don't Validate (Boundary Refinement)

Validate untrusted input **once** at system boundaries (CLI args, JSON/HTTP payloads, wire frames, env vars) and return a refined `structure` with `private mk ::` so internal code never re-validates or handles impossible branches.

```lean
structure Port where
  private mk ::
  val : UInt16
  nonzero : val ≠ 0
deriving DecidableEq, Repr
```

### Engineering Rules for Refined Types
1. **Use `private mk ::` (in `module` files, or `private` smart constructors otherwise)**: External modules can read `p.val` and `p.nonzero` but **cannot** fabricate a `Port` bypassing `Port.parse?` ([04-typeclasses-api-modules.md](./04-typeclasses-api-modules.md)).
2. **Keep single-field wrappers zero-cost**: Because `nonzero : Prop` is erased and `val : UInt16` is the sole computational field, `Port` compiles directly to an unboxed `uint16_t`.
3. **Avoid `OfNat` traps on bounded types**: `Fin n`'s built-in `OfNat` performs silent **modular wrap-around** (`(45 : Fin 10) = 5`). Never rely on numeric literals for bounded domain IDs unless wrap-around is desired; provide `parse? : Nat → Option T` or a compile-time validated macro ([06-systems-ffi-metaprogramming.md](./06-systems-ffi-metaprogramming.md)).
4. **Use `UIntN.ofNatLT n h`** when you already proved `h : n < UInt16.size` — it avoids runtime modulo and simplifies cleanly via `UInt16.toNat_ofNatLT`.

---

## 3. Tarski Universes (`Code → Type`) & Dependently Typed Maps

You cannot pattern-match on `α : Type` in Lean. Whenever an application must branch structurally on types from a **closed set** (database columns, config keys, wire codecs, shader uniforms, FFI types), define a **Tarski universe**: a datatype of codes plus an `abbrev` interpretation function.

```lean
inductive FieldTy | nat | str | bool
deriving DecidableEq, Hashable, Repr

abbrev FieldTy.asType : FieldTy → Type
  | .nat  => Nat
  | .str  => String
  | .bool => Bool
```

### Four Critical Tarski Universe Patterns & Gotchas
1. **Always use `abbrev` for `asType`**: Using `def` blocks typeclass synthesis (`BEq`, `OfNat`, `ToString`) and dot notation from seeing through `t.asType`.
2. **Typeclass search will NOT case-split on a code variable `t : FieldTy`**:
   ```lean
   -- FAILS: Lean will not split on `t` to find `BEq t.asType`
   -- instance {t : FieldTy} : BEq t.asType where beq x y := x == y

   -- WORKS: match on `t` explicitly, then expose the instance
   def FieldTy.beq : (t : FieldTy) → t.asType → t.asType → Bool
     | .nat, a, b => a == b
     | .str, a, b => a == b
     | .bool, a, b => a == b

   instance {t : FieldTy} : BEq t.asType where beq := FieldTy.beq t
   ```
3. **Pair codes with `Std.DHashMap` instead of nested tuple records**:
   - Tuple-encoded typed records (`Record : List FieldSpec → Type`) suffer from $O(n)$ access, special-case pattern-match leakage across every helper (`[]`, `[f]`, `f₁ :: f₂ :: fs`), and **"re-indexing identities"** (recursive helpers that walk and rebuild tuples at runtime purely to adjust a type-level schema label).
   - With `abbrev ConfigStore := Std.DHashMap FieldKey (fun k => k.ty.asType)`, lookup `cfg.get? kWorkers` returns `Option Nat` in **$O(1)$** with zero casts and zero runtime re-indexing!
4. **Module-system gotcha — mark concrete keys `abbrev` (not plain `def` or `@[expose] def`)**:
   Under Lean 4's `module` system, a plain `def kWorkers : FieldKey := ⟨"workers", .nat⟩` is opaque across modules (and even `@[expose] def` is `@[semireducible]`, so `OfNat kWorkers.ty.asType 8` fails typeclass synthesis!). Declare schema/key constants as **`abbrev kWorkers : FieldKey := ...`** so both typeclass search and cross-module compilation reduce `kWorkers.ty.asType` to `Nat`.

### When to Choose Tarski Universes vs. Typeclasses
- **Choose a Tarski universe** when the type set is closed (wire format, SQL, config), you want compiler exhaustiveness checks when adding a new type, or you need runtime introspection / enumeration over the schema.
- **Choose typeclasses** when downstream callers must add new domain types without editing your core library.

---

## 4. Indexed Families (GADTs): Typestate Protocols & Core ASTs

Indexed families shine for **protocol state machines** (connections, file/transaction lifecycles, parser states) and **intrinsically typed core IRs** where impossible transitions become compile errors:

```lean
inductive ConnState | closed | connected | authed

inductive ConnOp : ConnState → ConnState → Type where
  | connect (host : String) (port : Port) : ConnOp .closed .connected
  | auth (token : NonEmptyString)         : ConnOp .connected .authed
  | query (sql : String)                  : ConnOp .authed .authed
  | close {s : ConnState}                 : ConnOp s .closed
```

### Lean's Four Rules for Parameters vs. Indices
Parameters appear *before* `:` (named, invariant across all constructors); indices appear *after* `:` (vary per constructor).
1. **Parameters must be identical in every constructor** — varying or renaming a parameter triggers `Mismatched inductive type parameter`.
2. **All parameters must precede all indices** — putting an invariant `α : Type u` after a varying index (`: Nat → Type u → Type u`) demotes `α` to an index.
3. **Universe rule**: Unless the inductive type lands in `Prop` (which is impredicative and accepts indices/fields of any universe), **every constructor argument** (data fields and non-parameter indices quantified by a constructor) must have a type living in a universe **`≤`** the inductive type's resulting `Sort`. Putting an invariant type argument `α : Type u` *after* a varying index turns it into a constructor argument of type `Type u : Type (u + 1)`, forcing the inductive type up into `Type (u + 1)` instead of `Type u`. Put invariant type arguments before `:` (`inductive Box (α : Type u) : Nat → Type u`).
4. **Always name parameters explicitly before `:`** rather than relying on Lean's post-colon auto-promotion; inspect the result with `#print MyType` (`number of parameters: ...`).

### Keep Indexed Cores Behind Thin Macros/Wrappers
Indexed evidence families (like schema membership or typestate witnesses) are brittle as *user-facing* surface syntax: when `by repeat constructor` fails, Lean prints raw unfolded terms (`Member k (List.map ... [])`). Keep the indexed family as a **typed internal core** and wrap it with a thin macro or custom elaborator that emits clean domain diagnostics ([06-systems-ffi-metaprogramming.md](./06-systems-ffi-metaprogramming.md)).

---

## 5. Definitional Equality Traps & How to Avoid Cast (`▸`) Hell

When a function `f` appears inside a type signature, **its internal recursion and match structure leaks into your public API**:
- **`Nat.add` recurses on its second argument**: `0 + k` and `(n + 1) + k` are **stuck** (NOT definitionally equal to `k` or `(n + k) + 1`), whereas `k + 0 ≡ k` and `k + (n + 1) ≡ (k + n) + 1`.
- **Match-shape leakage**: A type-level helper with special cases (like a schema-to-tuple function branching on `[]`, `[f]`, `f₁ :: f₂ :: fs`) forces *every* consumer function to replicate the exact same case split just to make types reduce.
- **Re-indexing identity trap**: If changing an index requires writing a recursive function that rebuilds a structure identically at runtime just to satisfy the typechecker, your index is over-constrained — switch to an erased invariant (`Array` + `Prop`) or `DHashMap`.

### Rules of Thumb
1. **Treat frequent `▸` / `cast` / `Eq.rec` in application code as an architectural smell.** Step down one level on the Invariant Spectrum (e.g., `Vector α n` with `omega`/`grind` over `toArray`, or `Array α` + erased invariant) rather than fighting definitional equality on arithmetic indices.
2. **Never put `partial` functions in types**: `partial` definitions are completely opaque during typechecking and never unfold.
3. **Use `Vector` when a `let mut` loop preserves array length — bind `n` BEFORE `toVector`**: Inside `for h : i in 0...n`, a mutable `let mut arr : Array α` loses `arr.size = n` across iterations. Bind `let n := xs.size` *first*, then convert via `let mut out : Vector _ n := xs.toVector` (zero runtime cost and preserves RC = 1!), mutate `out := out.set i ...`, and return `out.toArray` ([02-runtime-performance-fbip.md](./02-runtime-performance-fbip.md)).
4. **Embed cheap decidable invariants via `Bool` → `Prop`**: `CoeSort Bool Prop` turns `b : Bool` into `b = true : Prop`, letting boundary constructors require e.g. `(h : disjoint s1 s2 := by decide)` with clean refutation messages on failure.

---

## Quick Checklist
- [ ] Untrusted inputs are parsed once at the boundary into `private mk ::` refined types.
- [ ] No inductive cons-list `Vect` is used where `Vector α n` or `Array α` + invariant belongs.
- [ ] Closed type universes use `abbrev asType`, explicit code-matching typeclass helpers, and `abbrev` keys (for `module` compatibility); dynamic records prefer `Std.DHashMap` over tuple-encoded records.
- [ ] Inductive parameters come before `:` and precede all indices.
- [ ] Application logic contains minimal or zero `▸` / `cast` transports and zero runtime re-indexing traversals.
