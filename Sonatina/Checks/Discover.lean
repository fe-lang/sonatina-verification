import Sonatina.Analysis.Fork

/-! # Support, admissibility and stable order in bounded discovery -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Discover
open Sequent Binding Sonatina.Discover

private abbrev M := LawfulElgotModel.observe Structural Structural.valBase
  Structural.pureOp
private abbrev D : Ctx Empty := [.one]
private abbrev closed := Command Structural D []
private def stop : closed := .cut .unit .nil (.covar .here)
private def inner : Command Structural D [.one] := .cut .var (.left .nil) (.drop stop)

theorem cannotLoseInput : scan M (Rule.reduce M) inner = [] := (rfl)

/-- The same rewrite is legal under a binder, which becomes a drop. -/
theorem binder :
    (scan M (Rule.reduce M) (.cut .unit .nil (.muTilde inner) : closed)).map Candidate.term =
      [.cut .unit .nil (.drop stop),.cut .unit .nil (.drop stop)] := (rfl)

private def loop : closed := .loop .unit .nil (.covar .here)

private def trial := checked (tests := Contextual.Tests.ofModel (D := D) (Γ := []) M)
  (fun _ => [false,true]) (fun d hint =>
    let rule : Rule M := if hint then Rule.unroll M else Rule.splitJoin M
    (rule d).bind (plug M .hole))

theorem neither : trial stop = [] := (rfl)
theorem oneProposal : (trial loop).length = 1 := (rfl)
theorem tied : (Candidate.choose (fun _ => 1) (trial loop)).winner.term = loop := (rfl)

/-- Identical arm types alone supply no common primitive. -/
theorem bareFork :
    let arm : Consumer Structural .one D [.one] := .drop (.cut .var (.left .nil) (.covar .here))
    let d : Command Structural D [.one,.sum .one .one] :=
      .cut .var (.right (.left .nil)) (.caseSum arm (.both .nil) arm)
    Fork.factor M (fun {_ _} x => nomatch x) d = none := (rfl)

end Sonatina.Checks.Discover
