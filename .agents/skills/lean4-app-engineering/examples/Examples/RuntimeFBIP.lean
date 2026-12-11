module

public import Std.Data.ByteSlice
public import Std.Data.HashMap
meta import Std.Data.ByteSlice
meta import Std.Data.HashMap

public section

namespace Examples.RuntimeFBIP

/-! ## 1. In-Place Perceus Updates (Bind `n := xs.size` BEFORE `toVector`!) -/

/--
Scales every element in-place when `xs` is uniquely owned (RC = 1).

CRITICAL: Bind `let n := xs.size` *before* `xs.toVector`! Reading `xs.size` after `xs.toVector`
keeps `xs` alive across the conversion (`RC == 2`), forcing an O(n) copy.
Also do NOT call `.markLinear` on a returned value of a general public API (its sticky bit
cannot be cleared and would panic callers that later share the result).
-/
def scaleInPlace (xs : Array Int) (factor : Int) : Array Int := Id.run do
  let n := xs.size
  let mut out : Vector Int n := xs.toVector
  for h : i in 0...n do
    out := out.set i (out[i] * factor)
  return out.toArray

#guard scaleInPlace #[1, -2, 3] 10 == #[10, -20, 30]

/-- `Vector` wraps `Array` with zero overhead and keeps `n` fixed across `let mut` updates. -/
def incrementVector {n : Nat} (v : Vector Nat n) : Vector Nat n := Id.run do
  let mut out := v
  for h : i in 0...n do
    out := out.set i (out[i] + 1)
  return out

#guard incrementVector #v[10, 20, 30] == #v[11, 21, 31]

/--
Idiomatic `.markLinear` placement: on an internal scratch buffer that never escapes the function.
Under `LEAN_ABORT_ON_NONLINEAR=1`, any accidental copy inside this pipeline panics immediately.
-/
def sumScaledScratch (n : Nat) (factor : Int) : Int := Id.run do
  let mut scratch := (Array.emptyWithCapacity n).markLinear
  for i in 0...n do
    scratch := scratch.push (Int.ofNat i * factor)
  return scratch.foldl (· + ·) 0

#guard sumScaledScratch 5 3 == 30

/-! ## 2. In-Place Nested Container Updates in `Std.HashMap` (`alter` / `modify`) -/

/--
Updates a nested `Array` inside a `Std.HashMap` in place using `alter`.
Doing `let arr := (m[k]?.getD #[]).push v; m.insert k arr` holds `arr` at RC = 2 and clones in O(n)!
-/
def appendToBucket (m : Std.HashMap String (Array Nat)) (k : String) (v : Nat) :
    Std.HashMap String (Array Nat) :=
  m.alter k fun
    | some arr => some (arr.push v)
    | none     => some #[v]

#guard
  let m := appendToBucket (appendToBucket ∅ "a" 1) "a" 2
  m.get? "a" == some #[1, 2]

/-! ## 3. Constructor Recycling (FBIP) on Algebraic Data Types -/

inductive BinTree (α : Type) where
  | leaf
  | node (left : BinTree α) (val : α) (right : BinTree α)
deriving DecidableEq, Repr

/--
When `t` has RC = 1, Perceus emits `reset`/`reuse` so the `.node` allocation is recycled in place
without heap allocation. Inspect with `set_option trace.Compiler.resetReuse true in`.
-/
def BinTree.mapInPlace {α β : Type} (f : α → β) : BinTree α → BinTree β
  | .leaf => .leaf
  | .node l v r => .node (l.mapInPlace f) (f v) (r.mapInPlace f)

#guard
  BinTree.mapInPlace (· * 2) (.node (.node .leaf 1 .leaf) 2 (.node .leaf 3 .leaf)) ==
  .node (.node .leaf 2 .leaf) 4 (.node .leaf 6 .leaf)

/-! ## 4. `ST` / `StateRefT`: Avoiding the `get` + `set` RC Cloning Trap -/

/--
Inside `ST` / `StateRefT`, `ref.modify` uses `Ref.take`/`Ref.put` so the stored `Array` stays
uniquely owned (RC = 1) during `.push`. Doing `let a ← ref.get; ref.set (a.push x)` increments RC
to 2 and forces a full array copy on every iteration!
-/
def buildSquaresST (n : Nat) : Array Nat :=
  runST fun σ => do
    let acc ← ST.mkRef (σ := σ) (Array.emptyWithCapacity n)
    for i in 0...n do
      acc.modify (·.push (i * i))
    acc.get

#guard buildSquaresST 5 == #[0, 1, 4, 9, 16]

/-! ## 5. Zero-Copy `String.Slice` and `ByteSlice` Processing -/

/--
Parses `"  key = value  "` using zero-copy `String.Slice` operations, copying only the final
extracted strings once at the API boundary.
-/
def parseHeaderLine (line : String) : Option (String × String) := do
  let trimmed := line.trimAscii
  let sep ← trimmed.find? '='
  let key := (trimmed.sliceTo sep).trimAscii
  let val := ((trimmed.sliceFrom sep).dropPrefix "=").trimAscii
  if key.isEmpty then none else some (key.copy, val.copy)

#guard parseHeaderLine "  Content-Type = application/json  " == some ("Content-Type", "application/json")
#guard parseHeaderLine "   = missing-key" == none
#guard parseHeaderLine "no-equals" == none

/-- Slices a `ByteArray` header + payload view without copying underlying bytes. -/
def splitFrame? (buf : ByteArray) (headerLen : Nat) : Option (ByteSlice × ByteSlice) :=
  if headerLen ≤ buf.size then
    let hdr := buf.toByteSlice 0 headerLen
    let body := buf.toByteSlice headerLen buf.size
    some (hdr, body)
  else
    none

#guard
  let raw := "HDR:payload".toUTF8
  match splitFrame? raw 4 with
  | some (h, b) => h.size == 4 && b.size == 7
  | none => false

/-! ## 6. Verified Fast Replacement with `@[csimp]` -/

/-- Simple structural specification used in proofs. -/
def specSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + specSum xs

/-- Tail-recursive accumulator implementation used at runtime (direct self-tail-call). -/
def fastSumAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => fastSumAux (acc + x) xs

def fastSum (xs : List Nat) : Nat := fastSumAux 0 xs

private theorem fastSumAux_eq (acc : Nat) (xs : List Nat) :
    fastSumAux acc xs = acc + specSum xs := by
  fun_induction fastSumAux <;> grind [specSum]

/-- Compiler replaces all subsequent runtime calls to `specSum` with `fastSum`. -/
@[csimp]
theorem specSum_eq_fastSum : @specSum = @fastSum := by
  funext xs
  simp [fastSum, fastSumAux_eq]

#guard specSum [1, 2, 3, 4, 5] == 15

end Examples.RuntimeFBIP
