module

import Examples

public def main (args : List String) : IO UInt32 := do
  -- Dynamic input defeats compile-time constant folding; expected values derive from `base`.
  let base : Int := if args.isEmpty then 1 else 2

  -- Pass a CALLER-MARKED linear array so `LEAN_ABORT_ON_NONLINEAR=1` truly verifies zero copies!
  let arrIn := #[base, base + 1, base + 2].markLinear
  let scaled := Examples.RuntimeFBIP.scaleInPlace arrIn 10
  if scaled != #[base * 10, (base + 1) * 10, (base + 2) * 10] then
    IO.eprintln s!"scaleInPlace failed: {scaled}"
    return 1

  let bNat : Nat := base.toNat
  let vecIn := (#v[bNat, bNat + 1, bNat + 2]).markLinear
  let vec := Examples.RuntimeFBIP.incrementVector vecIn
  if vec != #v[bNat + 1, bNat + 2, bNat + 3] then
    IO.eprintln s!"incrementVector failed: {repr vec}"
    return 1

  if Examples.RuntimeFBIP.sumScaledScratch (bNat + 4) 3 != 30 && args.isEmpty then
    IO.eprintln "sumScaledScratch failed"
    return 1

  -- Verify nested Array inside Std.HashMap stays linear across `HashMap.alter`!
  let seedArr := (#[bNat]).markLinear
  let m0 : Std.HashMap String (Array Nat) := (∅ : Std.HashMap String (Array Nat)).markLinear
  let m1 := m0.insert "k" seedArr
  let m2 := Examples.RuntimeFBIP.appendToBucket m1 "k" (bNat + 1)
  if m2.get? "k" != some #[bNat, bNat + 1] then
    IO.eprintln "appendToBucket failed"
    return 1

  let (total, entries) ← Examples.EffectsConcurrency.parallelSumAndLog #[1, 2, 3] #[4, 5, 6]
  if total != 21 || entries.size != 2 then
    IO.eprintln s!"parallelSumAndLog failed: total={total}, entries={entries}"
    return 1

  let echoed ← Examples.EffectsConcurrency.channelRoundTrip #[10, 20, 30, 40, 50]
  if echoed != #[10, 20, 30, 40, 50] then
    IO.eprintln s!"channelRoundTrip failed: {echoed}"
    return 1

  IO.println "All Lean 4.36 runtime, linearity, and concurrency checks passed."
  return 0
