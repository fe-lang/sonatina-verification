import Sonatina.Analysis.Exchange

/-! Native measurements of right-arm search, reconstruction and certified exchange.
The symmetry proof is erased. The certified phase times building the candidate term. -/

set_option autoImplicit false
open Sonatina.Sequent Sonatina.Sequent.Exchange
open Structural

private abbrev Tag : Ty Structural.Base := .sum .one .one
private abbrev Term := Acyclic Structural [Pair Tag] [Tag, Tag]
private abbrev Sibling := Consumer Structural .one [Pair Tag] [Tag, Tag]
private abbrev Hit := (d : Term) × Site valBase d

private def terminal : Term :=
  ⟨.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) (swap Tag), trivial⟩

private def branch (left : Sibling) (hl : left.isAcyclic) (right : Term) : Term :=
  ⟨.cut (.inr .unit) (.right (.right .nil)) (.caseSum left (.both .nil) (.diag _) (.drop right.val)), hl, right.property⟩

private def wrap (x : Term) : Term :=
  ⟨.join (.cut .unit .nil .covar) (.right .nil) (.right (.right .nil)) (.drop x.val), trivial, x.property⟩

private def bit : Val valBase Tag → Nat
  | .inl _ => 0
  | .inr _ => 1

private def observe (xy : Val valBase (Pair Tag)) := bit xy.1 + bit xy.2
private def admit (_ : Env valBase [Tag, Tag]) := True

private def certified (x : Hit) : Term :=
  (x.2.certify valBase pureOp noEff admit observe
    (x.2.symmetric valBase pureOp noEff admit observe fun _ => Nat.add_comm _ _)).term

/-- Trace pointer misses only. The native runner expects one deliberate miss per fixture. -/
@[noinline] private def track (label : String) (x y : Sibling) : Bool :=
  withPtrEq x y (fun _ => dbgTrace label (fun _ => true)) (fun _ => rfl)

private def checkArms (left : Sibling) : Nat → Command Structural [Pair Tag] [Tag, Tag] → Bool
  | 0, _ => true
  | n + 1, .cut (@Producer.inr _ .one .one [] .unit) (.right (.right .nil)) (.caseSum l (.both .nil) (.both (.both .nil)) (.drop r)) =>
    track "copied left arm" left l && checkArms left n r
  | _, _ => false

/-- IO barriers keep dynamic inputs and recorded outputs inside the timing window. -/
@[noinline] private def stage {α β : Type} (label : String) (f : α → β) (xs : Array α) :
    IO (Array β) := do
  let source ← IO.mkRef xs
  let target ← IO.mkRef (#[] : Array β)
  let start ← IO.monoNanosNow
  let before ← IO.getNumHeartbeats
  let input ← source.get
  target.set (input.map f)
  let beats := (← IO.getNumHeartbeats) - before
  let ns := (← IO.monoNanosNow) - start
  IO.println s!"{label} {xs.size} {ns} {beats}"
  target.get

private def trial (depth size : Nat) : IO Unit := do
  let skipped := size.repeat wrap terminal
  let left : Sibling := .drop skipped.val
  let d := depth.repeat (branch left skipped.property) terminal
  let label := s!"{depth} {size}"
  let batch := Array.replicate (8192 / depth) d
  let hits ← stage s!"{label} find" (fun x => (find x).map fun s => (⟨x, s⟩ : Hit)) batch
  let sites ← hits.mapM fun
    | some s => pure s
    | none => throw (IO.userError "missing exchange")
  let rebuilt ← stage s!"{label} plug" (fun x => x.2.plug ⟨.covar, trivial⟩) sites
  let terms ← stage s!"{label} certify" certified sites
  let answer := fun x : Term =>
    let xy := Structural.run x.val x.property ⟨Sum.inl (), Sum.inr (), ⟨⟩⟩
    (bit xy.1, bit xy.2)
  unless answer d == (1, 0) do throw (IO.userError "expected exchange")
  -- Exercise selection outside the timed phases, charging for a remaining exchange.
  let found := find d
  let proof := bySymmetry valBase pureOp noEff admit observe (fun _ => Nat.add_comm _ _) found
  let chosen := select valBase pureOp noEff admit observe found (some (.isTrue proof))
    (fun t => if (find (V := valBase) t).isSome then 1 else 0)
  for t in (rebuilt ++ terms).push chosen.winner.term do
    unless answer t == (0, 1) && checkArms left depth t.val do
      throw (IO.userError "incorrect replacement")
  -- Same shape as the retained sibling, freshly constructed outside the timed phases.
  unless track "fresh left arm" left (.drop (wrap ((size - 1).repeat wrap terminal)).val) do
    throw (IO.userError "missing control")

def main : IO Unit := do
  IO.println "depth left_size phase iterations total_ns small_allocations"
  for depth in [8, 64, 512] do
    for size in [1, 1024] do trial depth size
