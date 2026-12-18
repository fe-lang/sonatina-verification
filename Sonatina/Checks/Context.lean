import Sonatina.Checks.Iteration
import Sonatina.Core.Choice
import Sonatina.Sequent.Verify
import Sonatina.Sequent.Context

/-!
# Syntactic contexts, exact request agreement and divergent candidates
-/

set_option autoImplicit false
namespace Sonatina.Checks.Contexts
open Prelude Binding Sequent

universe s p e v c u

section Lift

variable {L : Sig.{s,p,e}} {A B X : Ty L.Base}
variable (M : LawfulElgotModel.{s,p,e,v,c} L) (test : L.Eff .one (.sum .one .one))

/-- An open loop shares its initial input with the body. After resuming a
join it requests a branch decision. The left arm is the hole and the right
arm exits with the captured value. -/
def branch (X : Ty L.Base) : Context L (.cmd [X,X]) [X] (.cmd [X]) [X] :=
  let exit : Consumer L .one [X] [X] :=
    .drop (.cut .var (.left .nil) .covar)
  let inside : Context L (.cmd [X,X]) [X] (.cmd [X,X]) [X] :=
    .push (.push (.push .hole .drop) (.caseLeft (.both .nil) (.left (.both .nil)) exit))
      (.perform test .unit (.right .nil))
  let outside : Context L (.cmd [X,X]) [X] (.cmd [X]) [X] :=
    .push (.push (.push (.push (.push .hole .drop)
      (.joinRight (.cut .unit .nil .covar) (.right .nil) (.right (.right .nil)))) .drop) .loop)
      (.cut .var (.both .nil))
  inside.comp outside

theorem unroll (k : Consumer L X [X] [X,X,X]) (ρ : Env M.ValBase [X]) :
    M.Rel (((branch test X).plug (.cut .var (.both .nil) k.loop)).eval M.toElgotModel ρ)
      (((branch test X).plug (.cut .var (.both .nil) k.twice.loop)).eval M.toElgotModel ρ) :=
  (branch test X).plugCongr M (fun τ => Command.loopUnroll2 M .var (.both .nil) k τ) ρ

theorem joinCase (q : Producer L (.sum A B) [X])
    (l : Consumer L A [X] [X,X,X]) (r : Consumer L B [] [X,X,X])
    (k : Consumer L X [X] [X,X]) (ρ : Env M.ValBase [X]) :
    M.Rel (((branch test X).plug (.join
      (.cut q (.both .nil) (.caseSum l (.left .nil) (.diag _) r)) (.both .nil) (.diag _) k)).eval M.toElgotModel ρ)
      (((branch test X).plug (.cut q (.both .nil)
        (.caseSum (l.follow (.both .nil) k) (.both .nil) (.diag _) (r.follow (.right .nil) k)))).eval M.toElgotModel ρ) :=
  (branch test X).plugCongr M (fun τ =>
    Command.joinCase M q (.both .nil) ⟨l, .left .nil, .diag _, r⟩ (.both .nil) (.diag _) k τ) ρ

theorem cutCase (q : Producer L (.sum A B) [X])
    (l : Consumer L A [X] [X,X]) (r : Consumer L B [X] [X,X]) (ρ : Env M.ValBase [X]) :
    M.Rel (((branch test X).plug (.cut .var (.both .nil)
      (.muTilde (.cut q (.right (.left .nil)) (.caseSum l (.both .nil) (.diag _) r))))).eval M.toElgotModel ρ)
      (((branch test X).plug (.cut q (.both .nil)
        (.caseSum (l.sinkPure .var (.left .nil)) (.both .nil) (.diag _) (r.sinkPure .var (.left .nil))))).eval M.toElgotModel ρ) :=
  (branch test X).plugCongr M (fun τ =>
    Command.cutCase M .var (.both .nil) q (.left .nil) l (.diag _) .nil r τ) ρ

theorem performComm (u : L.Eff X A) (v : L.Eff X B)
    (d : Command L [B,A] [X,X]) (comm : ∀ x, M.Commutes u x v x) :
    let ctx := branch test X
    let t := Command.swapPerform u .var v .var (.both .nil) (.left .nil) (.both d)
    Judgment.Equivalent M (.cmd [X])
      (ctx.plug (.perform u .var (.both .nil)
        (.muTilde (.perform v .var (.right (.left .nil)) (.muTilde d)))))
      (ctx.plug t) :=
  (branch test X).plugCongr M (fun τ =>
    Command.performComm M u .var (.both .nil) v .var (.left .nil) (.both d) τ (comm _))

/-- When the left arm sheds a shared occurrence, the right arm keeps
the capture. The original cover is tightened to a right-only use. -/
theorem reduce (d : Command L [X] [X,X]) :
    Judgment.Agrees M (.cmd [X]) ((branch test X).plug d) ((branch test X).plugThinned d.reduce) :=
  (branch test X).plugThinnedCongr M (d.reduceSound M)

theorem shrink (X : Ty L.Base) :
    let d : Command L [X] [.one] := .cut .var (.left .nil) (.drop (.cut .unit .nil .covar))
    let ctx : Context L (.cmd [.one]) [X] (.cns (.sum .one X) [.one]) [X] :=
      .push (.push .hole .drop) (.caseLeft (.both .nil) (.both .nil)
        (.drop (.cut .var (.left .nil) (.drop (.cut .unit .nil .covar)))))
    ctx.plugThinned d.reduce = .full (.caseSum (.drop (.cut .unit .nil .covar))
      (.right .nil) (.both .nil) (.drop d)) := rfl

end Lift

section Binder
variable {L : Sig.{s,p,e}} {A B : Ty L.Base}

/-- When the first component disappears, the enclosing binder keeps only the second. -/
theorem project :
    let ctx : Context L (.cmd [B]) [A,B] (.cns (.tensor A B) [B]) [] :=
      .push .hole (.splitBoth)
    let use : Command L [B] [B] := .cut .var (.left .nil) .covar
    let d : Command L [A,B] [B] := .cut .var (.left (.right .nil)) (.drop use)
    ctx.plugThinned d.reduce = .full (.splitSnd use) := rfl

/-- Losing the incoming value changes the binder to a drop. The second
input remains shared with the join handler, in the same position. -/
theorem underJoin :
    let use : Command L [B] [B] := .cut .var (.left .nil) .covar
    let hole : Command L [A,B] [B] := .cut .var (.left (.right .nil)) (.drop use)
    let handler : Consumer L A [B] [B] := .drop (.cut .var (.left .nil) .covar)
    let ctx : Context L (.cmd [B]) [A,B] (.cmd [B]) [.sum A A, B] :=
      .push (.push (.push (.push .hole .muTilde)
        (.caseRight .covar (.right .nil) (.left (.right .nil)))) (.cut .var (.left (.right .nil))))
        (.joinLeft (.left (.both .nil)) (.both .nil) handler)
    ctx.plugThinned hole.reduce =
      .full (.join (.cut .var (.left (.right .nil))
        (.caseSum .covar (.right .nil) (.left (.right .nil)) (.drop use))) (.left (.both .nil)) (.both .nil) handler) := by
  intro use hole handler ctx
  have dead : hole.reduce = (⟨[B], .skip (.keep .nil), [B], .keep .nil, use⟩ : BiThinned (Command L) [A,B] [B]) := rfl
  rw [dead]
  rfl

end Binder

section LostExit

variable {L : Sig.{s,p,e}} (M : LawfulElgotModel.{s,p,e,v,c} L)

/-- Equal-typed alternatives must stay distinct. The right injection reaches
the second exit, so the first (bound) exit vanishes on reduction. -/
private def bypass : Command L [] [.one,.one] :=
  .cut (.inr .unit) .nil (.caseSum .covar .nil (.left (.right .nil)) .covar)

private def discharge : Command L [.one] [.one,.one] :=
  .join bypass (.right .nil) (.left (.right .nil)) (.drop (.cut .var (.left .nil) .covar))

/-- The handler alone kept the second external exit and the input alive. -/
theorem deadJoin :
    (discharge (L := L)).reduce =
      ⟨[], .skip .nil, [.one], .keep (.skip .nil), .cut .unit .nil .covar⟩ := rfl

theorem deadJoinSound (ρ : Env M.ValBase [.one]) :
    M.Rel (discharge.eval M.toElgotModel ρ)
      ((Command.cut .unit .nil .covar).evalIn M.toElgotModel (.keep (.skip .nil)) ⟨⟩) :=
  discharge.reduceSound M ρ

private def oneShot : Command L [] [.one] := .cut .unit .nil (.loop (.drop bypass))

/-- A missing back edge replaces iteration by exactly one cut. -/
theorem deadLoop :
    (oneShot (L := L)).reduce = .full (.cut .unit .nil (.drop (.cut .unit .nil .covar))) := rfl

theorem deadLoopSound :
    M.Rel (oneShot.eval M.toElgotModel ⟨⟩)
      ((Command.cut .unit .nil (.drop (.cut .unit .nil .covar))).eval M.toElgotModel ⟨⟩) :=
  oneShot.reduceSound M ⟨⟩

end LostExit

namespace Exact

/-- The sole request has a unique argument and arbitrarily many replies. -/
inductive Read : Ty Unit → Ty Unit → Type where
  | ask : Read .one (.base ())

private abbrev L : Sig := ⟨Unit, fun _ _ => Empty, Read⟩
private abbrev T : Ty L.Base := .base ()
private abbrev V : L.Base → Type := fun _ => Nat
private def ops : PureOp L V := fun f => nomatch f

private local instance : DecidableEq (Request L.Base L.Eff V)
  | ⟨Read.ask, _⟩, ⟨Read.ask, _⟩ => .isTrue rfl

private def choose : Command L [T] [T,T] :=
  let arm : Consumer L .one [T] [T] := .drop (.cut .var (.left .nil) .covar)
  .cut (.inl .unit) (.right .nil) (.caseSum arm (.both .nil) (.left (.right .nil)) arm)

private def query : Command L [] [T,T,T] :=
  .perform Read.ask .unit .nil (.muTilde
    (.cut (.inr (A := .one) .unit) (.right .nil) (.caseSum (.drop (.cut .var (.left .nil) .covar))
      (.both .nil) (.left (.right (.right .nil))) (.drop choose))))

private def next : Consumer L T [] [T,T] :=
  .drop (.perform Read.ask .unit .nil (.muTilde choose))

private def last : Consumer L T [] [T] :=
  .drop (.perform Read.ask .unit .nil .covar)

private def before : Command L [] [T] := .join (.join query .nil (.diag _) next) .nil (.diag _) last
private def after : Command L [] [T] := .join (query.route .pack) .nil (.diag _) (next.cascade .nil last)

/-- Both joins issue all three requests in precisely the same order, for
every finite script including scripts that stop early. -/
theorem joinRequests :
    Container.Free.Agreement
      (before.evalFree V ops ⟨⟨⟨trivial,trivial,trivial⟩, trivial,trivial⟩, trivial⟩ ⟨⟩)
      (after.evalFree V ops ⟨⟨trivial,trivial,trivial⟩, ⟨⟨⟨trivial,trivial⟩, trivial⟩, trivial⟩⟩ ⟨⟩) :=
  before.evalFree_agreement ops after _ _ _ _
    (query.joinAssoc (LawfulElgotModel.rel Container.Script.machine ops) .nil next .nil last ⟨⟩)

end Exact

namespace Divergence
open Iteration

private abbrev model := LawfulElgotModel.rel machine ops
private abbrev tests := Contextual.Tests.ofExactModel (Δ := []) (Γ := [Word]) model

/-- No output annotation is required to certify an unrolling of a loop
with no finite runs. -/
def spin : Candidate tests forever :=
  ⟨.cut .var (.left .nil) Consumer.covar.twice.loop,
    fun ρ => Command.loopUnroll2 model .var (.left .nil) .covar ρ⟩

theorem noResult (n : Nat) (out : Relational.Out Unit Unit (ExitVal V [])) :
    ¬ Nonempty (spin.term.eval model.toElgotModel ⟨n, ⟨⟩⟩ () out) :=
  fun run => noOutcome .nil n out ((spin.correct ⟨n, ⟨⟩⟩ () out).mpr run)

/-- Relational eligibility does not certify termination. A total proof
would produce a finite path even at this input. -/
theorem noTotal {r : Container.DepPoly ((Eff L.Base L.Eff V).runtime Unit Unit)}
    {Q : Relational.Out Unit Unit (ExitVal V []) → Type u}
    (ev : Container.Evidence r machine) (n : Nat) :
    ¬ Nonempty (Command.Verify ops r true Q spin.term ⟨n, ⟨⟩⟩ ()) := by
  rintro ⟨h⟩
  obtain ⟨out, run, _⟩ := h.total ev
  exact noResult n out ⟨run⟩

theorem finite {Δ : Ctx L.Base} (d : Command L [Word] Δ) (c : Candidate (.ofExactModel model) d)
    (n : Nat) (out : Relational.Out Unit Unit (ExitVal V Δ))
    (path : d.eval model.toElgotModel ⟨n, ⟨⟩⟩ () out) :
    Nonempty (c.term.eval model.toElgotModel ⟨n, ⟨⟩⟩ () out) :=
  (c.correct ⟨n, ⟨⟩⟩ () out).mp ⟨path⟩

theorem cannotReplace :
    ¬ Relational.Agree (guarded.eval model.toElgotModel ⟨(5 : Nat), ⟨⟩⟩)
      (spin.term.evalIn model.toElgotModel (.skip .nil) ⟨(5 : Nat), ⟨⟩⟩) := by
  intro h
  let ρ : Env V [Word] := ⟨(5 : Nat), ⟨⟩⟩
  exact distinct (model.trans h (model.trans (spin.term.evalThin model (.skip .nil) ρ)
    (model.trans (model.bindCongr (model.symm (spin.correct ρ)) (fun _ => model.refl _))
      (model.symm (forever.evalThin model (.skip .nil) ρ)))))

end Divergence
end Sonatina.Checks.Contexts
