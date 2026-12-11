module

public import Std.Data.HashMap
meta import Std.Data.HashMap

public section

namespace Examples.ApiModules

/-! ## 1. Module Visibility & Invariant Encapsulation (`private mk ::`, `@[expose]`) -/

/--
A dense 2D grid with a private constructor so external callers cannot violate `cells.size = rows * cols`.
`rows` and `cols` are public fields; internal helpers stay `private`.
-/
structure Grid (α : Type) where
  private mk ::
  rows : Nat
  cols : Nat
  cells : Array α
  size_eq : cells.size = rows * cols

namespace Grid

/--
Smart constructor kept non-`@[expose]`: under Lean 4's `module` system, a `public` non-`@[expose]`
def may call `private mk ::`, whereas an `@[expose]` def exports its body and cannot touch private
declarations. Expose dimension equations via `@[simp, grind =]` theorems instead!
-/
def replicate {α : Type} (rows cols : Nat) (init : α) : Grid α :=
  ⟨rows, cols, Array.replicate (rows * cols) init, by simp⟩

@[simp, grind =] theorem rows_replicate {α : Type} (r c : Nat) (x : α) :
    (replicate r c x).rows = r := by simp [replicate]
@[simp, grind =] theorem cols_replicate {α : Type} (r c : Nat) (x : α) :
    (replicate r c x).cols = c := by simp [replicate]

/-- Bounds predicate MUST be an `abbrev` (`@[reducible]`) so `omega` / `decide` can unfold it. -/
abbrev InBounds {α : Type} (g : Grid α) (idx : Nat × Nat) : Prop :=
  idx.1 < g.rows ∧ idx.2 < g.cols

private theorem flatIdx_lt {α : Type} {g : Grid α} {r c : Nat} (hr : r < g.rows) (hc : c < g.cols) :
    r * g.cols + c < g.cells.size := by
  rw [g.size_eq]
  have h1 : (r + 1) * g.cols ≤ g.rows * g.cols := Nat.mul_le_mul_right g.cols hr
  have h2 : r * g.cols + c < (r + 1) * g.cols := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  omega

/-- Keep the implementation in a non-`@[expose]` `def` so `private` proofs stay encapsulated. -/
def get {α : Type} (g : Grid α) (idx : Nat × Nat) (h : g.InBounds idx) : α :=
  g.cells[idx.1 * g.cols + idx.2]'(flatIdx_lt h.1 h.2)

/-- Custom 2D indexing `grid[(r, c)]` with automatic bounds proof obligation. -/
instance {α : Type} : GetElem (Grid α) (Nat × Nat) α Grid.InBounds where
  getElem g idx h := g.get idx h

def set {α : Type} (g : Grid α) (r c : Nat) (v : α)
    (hr : r < g.rows := by grind) (hc : c < g.cols := by grind) : Grid α :=
  ⟨g.rows, g.cols, g.cells.set (r * g.cols + c) v (flatIdx_lt hr hc), by simp [g.size_eq]⟩

@[simp, grind =] theorem rows_set {α : Type} (g : Grid α) (r c : Nat) (v : α)
    (hr : r < g.rows) (hc : c < g.cols) : (g.set r c v hr hc).rows = g.rows := by simp [set]
@[simp, grind =] theorem cols_set {α : Type} (g : Grid α) (r c : Nat) (v : α)
    (hr : r < g.rows) (hc : c < g.cols) : (g.set r c v hr hc).cols = g.cols := by simp [set]

end Grid

#guard
  let g := (Grid.replicate 2 3 0).set 1 2 42
  have hr : g.rows = 2 := by simp [g]
  have hc : g.cols = 3 := by simp [g]
  g[(1, 2)] == 42 && g[(0, 0)] == 0

/-! ## 2. Custom Key Type with `LawfulBEq` + `LawfulHashable` for `Std.HashMap` -/

structure Endpoint where
  host : String
  port : UInt16
deriving DecidableEq, Repr

instance : Hashable Endpoint where
  hash e := mixHash (hash e.host) (hash e.port)

-- `DecidableEq` gives a `LawfulBEq` instance automatically, which makes `LawfulHashable` automatic.
def routeTable : Std.HashMap Endpoint String :=
  (∅ : Std.HashMap Endpoint String)
    |>.insert ⟨"api.local", 443⟩ "gateway"
    |>.insert ⟨"auth.local", 8443⟩ "identity"

#guard routeTable.get? ⟨"api.local", 443⟩ == some "gateway"

/-! ## 3. Multi-State Stacks via `semiOutParam` (`MonadStateOf` + `getThe` / `modifyThe`) -/

structure Metrics where
  requests : Nat := 0
deriving DecidableEq, Repr

structure Cache where
  entries : Array String := #[]
deriving DecidableEq, Repr

abbrev ServerM := StateT Metrics (StateT Cache Id)

/-- `MonadStateOf` uses `semiOutParam`, allowing one stack to carry multiple distinct states. -/
def handleRequest {m : Type → Type} [Monad m]
    [MonadStateOf Metrics m] [MonadStateOf Cache m] (key : String) : m Nat := do
  modifyThe Metrics fun st => { st with requests := st.requests + 1 }
  modifyThe Cache fun c => { c with entries := c.entries.push key }
  return (← getThe Metrics).requests

#guard
  let ((n, m), c) := ((handleRequest "k1" : ServerM Nat).run {}).run {}
  n == 1 && m.requests == 1 && c.entries == #["k1"]

/-! ## 4. Dependent `CoeFun` for Ergonomic Callable Domain Objects -/

structure Validator where
  Output : Type
  run : String → Option Output

instance : CoeFun Validator (fun v => String → Option v.Output) where
  coe v := v.run

-- Use `abbrev` (`@[reducible]` + `@[expose]`) so typeclass synthesis sees `natValidator.Output ≡ Nat`.
abbrev natValidator : Validator := ⟨Nat, String.toNat?⟩

#guard natValidator "42" == some 42
#guard natValidator "abc" == none

end Examples.ApiModules
