module

public import Std.Tactic.BVDecide
public import Std.WP

public section

namespace Examples.BoundaryVerification

/-! ## 1. Bounds-Preserving `Fin` Return Types & `Decidable` Delegation -/

/-- Returning `Option (Fin arr.size)` lets callers index `arr[i]` with zero re-checking. -/
def findIdx? {α : Type} (arr : Array α) (p : α → Bool) : Option (Fin arr.size) :=
  go 0
where
  go (i : Nat) : Option (Fin arr.size) :=
    if h : i < arr.size then
      if p arr[i] then some ⟨i, h⟩
      else go (i + 1)
    else none
  termination_by arr.size - i

#guard
  let xs := #["alpha", "beta", "gamma"]
  match findIdx? xs (·.startsWith "b") with
  | some idx => xs[idx] == "beta"
  | none => false

/-- Wrapping `Nat` with delegated `LT` + `Decidable` (TC search won't unfold `LT.lt` automatically). -/
structure LatencyMs where
  ms : Nat
deriving DecidableEq, Repr

instance : LT LatencyMs where
  lt a b := a.ms < b.ms

instance (a b : LatencyMs) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.ms < b.ms))

#guard decide (LatencyMs.mk 12 < LatencyMs.mk 50)

/-! ## 2. Clean Termination Proof (`termination_by` + `omega`) on Binary Search -/

/-- Total binary search on a sorted array — no `partial`, no `sorry`. -/
def bsearchIdx (arr : Array Nat) (target : Nat) : Option (Fin arr.size) :=
  go 0 arr.size (by omega)
where
  go (lo hi : Nat) (hle : hi ≤ arr.size) : Option (Fin arr.size) :=
    if h : lo < hi then
      let mid := lo + (hi - lo) / 2
      have hmid : mid < arr.size := by omega
      let v := arr[mid]
      if v == target then some ⟨mid, hmid⟩
      else if v < target then go (mid + 1) hi hle
      else go lo mid (by omega)
    else
      none
  termination_by hi - lo

#guard (bsearchIdx #[2, 5, 8, 12, 20] 12).map (·.val) == some 3
#guard (bsearchIdx #[2, 5, 8, 12, 20] 9).isNone

/-! ## 3. Bit-Level Protocol Verification with `bv_decide` -/

/-- Packed 16-bit wire header: `[version:4 | flags:4 | payloadLen:8]`. -/
structure WireHeader where
  version : BitVec 4
  flags   : BitVec 4
  len     : BitVec 8
deriving DecidableEq, Repr

def WireHeader.encode (h : WireHeader) : BitVec 16 :=
  (h.version.zeroExtend 16 <<< 12) |||
  (h.flags.zeroExtend 16 <<< 8) |||
  h.len.zeroExtend 16

def WireHeader.decode (raw : BitVec 16) : WireHeader where
  version := (raw >>> 12).truncate 4
  flags   := (raw >>> 8).truncate 4
  len     := raw.truncate 8

/-- Verified lossless bit-packing round-trip via SAT/bitblasting + LRAT proof checking. -/
theorem WireHeader.decode_encode (h : WireHeader) :
    WireHeader.decode (WireHeader.encode h) = h := by
  cases h with
  | mk v f l =>
    simp only [decode, encode, WireHeader.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> bv_decide

#guard
  let hdr : WireHeader := ⟨0x3#4, 0xA#4, 0x7F#8⟩
  WireHeader.decode (WireHeader.encode hdr) == hdr

/-! ## 4. Hoare-Logic Verification of Stateful `do` Programs (`Std.WP` + `vcgen`) -/

open Std.WP

/-- Transfers `amount` from account `fromBal` to `toBal` inside `StateM (Nat × Nat)` + `ExceptT`. -/
def transfer (amount : Nat) : ExceptT String (StateM (Nat × Nat)) Unit := do
  let (src, dst) ← get
  if amount ≤ src then
    set (src - amount, dst + amount)
  else
    throw "insufficient funds"

set_option experimental.vcgen true in
/-- Proves total balance is preserved on BOTH normal return and error exit via `vcgen`. -/
theorem transfer_conserves_total (amount : Nat) (total : Nat) :
    ⦃ fun (s : Nat × Nat) => s.1 + s.2 = total ⦄
      transfer amount
    ⦃ fun _ s => s.1 + s.2 = total;
      estack⟨fun _ s => s.1 + s.2 = total⟩ ⦄ := by
  unfold transfer
  vcgen with finish

end Examples.BoundaryVerification
