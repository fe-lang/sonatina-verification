import Backend.Reg.Lower
import Backend.Reg.Pure

/-! # A budget can exclude even an equivalent program -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Reg.Checks.Diagnostic
open Sequent

private abbrev L := WordArith.sig ()
private abbrev W : Ty Unit := .base ()
private abbrev ops : PureOp L numeral := WordArith.nat (V := numeral) (w := ()) rfl
private abbrev rt := silent L numeral
private abbrev tests := Contextual.Tests.ofModel (D := [W]) (Γ := [W])
  (LawfulElgotModel.rel rt.machine ops)

private def direct : Command L [W] [W] := .cut .var (.left .nil) (.covar .here)
private def nested : Command L [W] [W] := .cut .var (.left .nil) (.muTilde direct)
private def equivalent : Candidate tests direct := ⟨nested, fun _ _ _ => Iff.rfl⟩
private def input : Input numbers [W] := .one numbers (fun s => (s 0).num)
private abbrev limited := compiler.{0,0,0,0,0,0,0} (rt := rt) (lib := empty) (ops := ops) (A := W)
  numbers (compileWord ()) (fun _ => none) input (maxRegs := some 2)
private def ready := (limited.target.prepare direct).toOption.get (by decide +kernel)

private def failure : Driver.Reject RegReject := ⟨[.cut,.muTilde],.regLimit⟩

local instance : DecidableEq limited.target.Err :=
  inferInstanceAs (DecidableEq (Driver.Reject RegReject))

theorem nestedLimit : limited.target.emit nested = .error failure :=
  Driver.rejected (by decide +kernel)

theorem admission :
    limited.target.admit (F := Except limited.target.Err) tests (base := ready.val) ready.property equivalent =
      .error failure :=
  Driver.rejected (by decide +kernel)

theorem excluded (pool : List (limited.Eligible ready.val))
    (cost : Driver.Artifact limited.target → Nat) :
    (Candidate.choose cost pool).winner.term.source ≠ nested :=
  Driver.failedUnselectable pool cost nested nestedLimit

end Sonatina.Reg.Checks.Diagnostic
