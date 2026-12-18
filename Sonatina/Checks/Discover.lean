import Sonatina.Analysis.Fork

/-! # Support, admissibility and stable order in bounded discovery -/

set_option autoImplicit false
namespace Sonatina.Checks.Discover
open Sequent Binding Sonatina.Discover

private abbrev M := LawfulElgotModel.observe Structural Structural.valBase
  Structural.pureOp
private abbrev Δ : Ctx Empty := [.one]
private abbrev closed := Command Structural [] Δ
private def stop : closed := .cut .unit .nil .covar
private def inner : Command Structural [.one] Δ := .cut .var (.left .nil) (.drop stop)

theorem losesInput :
    (scan M (Rule.reduce M) (.full inner)).map Candidate.term =
      [⟨[], .skip .nil, [.one], .keep .nil, stop⟩] := rfl

/-- The same rewrite under a binder turns that binder into a drop. -/
theorem binder :
    (scan M (Rule.reduce M) (.full (.cut .unit .nil (.muTilde inner) : closed))).map Candidate.term =
      [.full (.cut .unit .nil (.drop stop)), .full (.cut .unit .nil (.drop stop))] := (rfl)

/-- A statically selected arm can remove an external exit at the root. -/
private def bypass : Command Structural [] [.one,.one] :=
  .cut (.inr (A := .one) .unit) .nil (.caseSum (.drop stop) .nil (.left (.right .nil)) (.drop stop))

theorem losesExit :
    (scan M (Rule.reduce M) (.full bypass)).map Candidate.term =
      [⟨[], .nil, [.one], .skip (.keep .nil), .cut .unit .nil (.drop stop)⟩] := rfl

/-- A second edit preserves the original occurrence even when the root
already has a proper thinning in both directions. -/
theorem composeEmbeddings :
    let source : BiThinned (Command Structural) [.one,.one] [.one,.one] :=
      ⟨[.one], .skip (.keep .nil), [.one], .keep (.skip .nil), inner⟩
    (scan M (Rule.reduce M) source).map Candidate.term =
      [⟨[], .skip (.skip .nil), [.one], .keep (.skip .nil), stop⟩] := rfl

theorem skippedHandler :
    let d : closed := .join bypass .nil (.both .nil) .covar
    (scan M (Rule.reduce M) (.full d)).map Candidate.term = [.full (.cut .unit .nil (.drop stop))] := rfl

private def loop : closed :=
  .cut .unit .nil (.loop (.drop (.cut (.inl .unit) .nil
    (.caseSum .covar .nil (.left (.right .nil)) .covar))))

private def trial := checked (tests := Contextual.Tests.ofModel (Δ := Δ) (Γ := []) M)
  (fun _ => [false,true]) (fun d hint =>
    let rule : Rule M := if hint then Rule.unroll M else Rule.splitJoin M
    (rule d.term).map (close M d))

theorem neither : trial (.full stop) = [] := (rfl)
theorem oneProposal : (trial (.full loop)).length = 1 := (rfl)
theorem tied : (Candidate.choose (fun _ => 1) (trial (.full loop))).winner.term = .full loop := (rfl)

/-- Identical arm types alone supply no common primitive. -/
theorem bareFork :
    let arm : Consumer Structural .one [.one] Δ := .drop (.cut .var (.left .nil) .covar)
    let d : Command Structural [.one,.sum .one .one] Δ :=
      .cut .var (.right (.left .nil)) (.caseSum arm (.both .nil) (.both .nil) arm)
    Fork.factor M (fun {_ _} x => nomatch x) d = none := (rfl)

end Sonatina.Checks.Discover
