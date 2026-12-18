import SonatinaExamples.Erc20

/-! # ABI, arithmetic, event ordering and static-mode regressions

The deterministic test hash projects the leading address word. The theorem
for the compiled program quantifies over all present-account call environments with
collision freedom on the participating accounts.
-/
set_option autoImplicit false

namespace Sonatina.Examples.Erc20.Checks

def call (recipient quantity : Nat) (sig : Nat := selector) : CallData :=
  CallData.basic 10 0 (beBytes 4 sig ++ beBytes 32 recipient ++ beBytes 32 quantity) (readBE 32)

def initial (b : Nat) : Storage :=
  fun k => if k = 10 then 100 else if k = 20 then b else 77

inductive Observation where
  | success (gas : Nat) (data : Bytes) (sender recipient frame : Nat) (logs : List Log)
  | revert (gas : Nat) (data : Bytes)
  deriving DecidableEq

def run (cd : CallData) (b : Nat := 5) : Option Observation := do
  let (g,out) ← Machine.run cd code code.length ⟨0,[],World.entry (initial b)⟩
  match out with
  | .returned data st logs _ _ => return .success g data (st 10) (st 20) (st 77) logs
  | .reverted data => return .revert g data

/-- Check the compiled image once across layout, successful transfers,
balance failures and malformed calls. Named projections expose each result. -/
private theorem executions :
    (code.length,(encode code).length,peak,gas) = (157,313,10,some 50639) ∧
    (run (call 20 30) = some (.success 50606 (beBytes 32 1) 70 35 77
      [⟨[topic,10,20],beBytes 32 30⟩]) ∧
     run (call 10 30) = some (.success 4179 (beBytes 32 1) 100 5 77
      [⟨[topic,10,10],beBytes 32 30⟩]) ∧
     run (call 20 0) = some (.success 50606 (beBytes 32 1) 100 5 77
      [⟨[topic,10,20],beBytes 32 0⟩])) ∧
    (run (call 20 101) = some (.revert 2342 []) ∧
     run (call 10 101) = some (.revert 2342 []) ∧
     run (call 20 1) (wordMod-1) = some (.revert 4570 [])) ∧
    (run (call 20 30 0) = some (.revert 90 []) ∧
     run (call (2^160) 1) = some (.revert 129 []) ∧
     run {call 20 30 with callvalue := 1} = some (.revert 51 []) ∧
     run {call 20 30 with bytes := beBytes 4 selector} = some (.revert 29 [])) := by decide +kernel

theorem layout : type_of% executions.1 := executions.1
theorem distinct : type_of% executions.2.1.1 := executions.2.1.1
theorem self : type_of% executions.2.1.2.1 := executions.2.1.2.1
theorem zeroQuantity : type_of% executions.2.1.2.2 := executions.2.1.2.2
theorem insufficient : type_of% executions.2.2.1.1 := executions.2.2.1.1
theorem selfInsufficient : type_of% executions.2.2.1.2.1 := executions.2.2.1.2.1
theorem overflow : type_of% executions.2.2.1.2.2 := executions.2.2.1.2.2
theorem wrongSelector : type_of% executions.2.2.2.1 := executions.2.2.2.1
theorem badAddress : type_of% executions.2.2.2.2.1 := executions.2.2.2.2.1
theorem nonpayable : type_of% executions.2.2.2.2.2.1 := executions.2.2.2.2.2.1
theorem truncated : type_of% executions.2.2.2.2.2.2 := executions.2.2.2.2.2.2

def readOnly : Access → Prop
  | .sload _ => True
  | .sstore _ | .log | .tload _ | .tstore _ | .selfbalance | .external _ | .query => False

theorem apart : Apart (call 20 30) := by
  intro _
  exact (show src (call 20 30) ≠ dst (call 20 30) by decide +kernel)

theorem live : Success (call 20 30) (initial 5) 70 35 code gas :=
  transferCorrect (call 20 30) (initial 5) apart rfl
    (by decide +kernel) (by decide +kernel)

theorem noStatic {g : Nat} {out : Outcome} :
    ¬ Machine.EndsIn (call 20 30) code readOnly ⟨0,[],World.entry (initial 5)⟩ g out :=
  live.notStatic (fun h => h)

theorem aliasRejected :
    ¬ Apart {call 20 30 with hash := fun _ => 0} := by
  intro ok
  exact ok (by decide +kernel) rfl

/-- A missing scratch token rules out KECCAK256, even on an otherwise
well-formed balance map. -/
theorem noScratch {p : Cells} {x : Nat}
    (h : spec.Pre (⟨.slot,x⟩,(none,p))) : False := by
  have miss := (Prelude.PRSA.Join.empty h.sep.1).1
  exact nomatch h.px.2.down.symm.trans miss

theorem noBalance {s : R} {x : Nat} (free : s.2 (wrap256 x) = none)
    (h : spec.Pre (⟨.store,(x,(1 : Nat))⟩,s)) : False := by
  have miss := (Prelude.PRSA.Join.empty (h.sep.2 (wrap256 x) |> fun eq => by
    change Prelude.PRSA.Join _ _ (s.2 (wrap256 x)) at eq
    rw [free] at eq
    exact eq)).1
  exact nomatch (Heap.PointsTo.cell h.px.2).symm.trans miss

end Sonatina.Examples.Erc20.Checks
