import Sonatina.Checks.Iteration
import Sonatina.Core.Choice
import Sonatina.Sequent.Verify

/-!
# Syntactic contexts, exact request agreement and divergent candidates
-/

set_option autoImplicit false
set_option genInjectivity false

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
  let exit : Consumer L .one [X,X] [X] :=
    .drop (.cut .var (.left .nil) (.covar (.there .here)))
  let inside : Context L (.cmd [X,X]) [X] (.cmd [X,X]) [X] :=
    .push (.push (.push .hole .drop) (.caseLeft (.both .nil) exit))
      (.perform test .unit (.right .nil))
  let outside : Context L (.cmd [X,X]) [X] (.cmd [X]) [X] :=
    .push (.push (.push (.push .hole .drop)
      (.joinRight (.cut .unit .nil (.covar .here)) (.right .nil))) .drop)
      (.loop .var (.both .nil))
  inside.comp outside

theorem unroll (k : Consumer L X [X,X,X] [X]) (ρ : Env M.ValBase [X]) :
    M.Rel (((branch test X).plug (.loop .var (.both .nil) k)).eval M.toElgotModel ρ)
      (((branch test X).plug (.loop .var (.both .nil) k.twice)).eval M.toElgotModel ρ) :=
  (branch test X).plugCongr M (fun τ => Command.loopUnroll2 M .var (.both .nil) k τ) ρ

theorem joinCase (q : Producer L (.sum A B) [X])
    (l : Consumer L A [X,X,X] [X]) (r : Consumer L B [X,X,X] [])
    (k : Consumer L X [X,X] [X]) (ρ : Env M.ValBase [X]) :
    M.Rel (((branch test X).plug (.join
      (.cut q (.both .nil) (.caseSum l (.left .nil) r)) (.both .nil) k)).eval M.toElgotModel ρ)
      (((branch test X).plug (.cut q (.both .nil)
        (.caseSum (l.follow (.both .nil) k) (.both .nil) (r.follow (.right .nil) k)))).eval M.toElgotModel ρ) :=
  (branch test X).plugCongr M (fun τ =>
    Command.joinCase M q (.both .nil) l (.left .nil) r (.both .nil) k τ) ρ

theorem cutCase (q : Producer L (.sum A B) [X])
    (l : Consumer L A [X,X] [X]) (r : Consumer L B [X,X] [X]) (ρ : Env M.ValBase [X]) :
    M.Rel (((branch test X).plug (.cut .var (.both .nil)
      (.muTilde (.cut q (.right (.left .nil)) (.caseSum l (.both .nil) r))))).eval M.toElgotModel ρ)
      (((branch test X).plug (.cut q (.both .nil)
        (.caseSum (l.sinkPure .var (.left .nil)) (.both .nil) (r.sinkPure .var (.left .nil))))).eval M.toElgotModel ρ) :=
  (branch test X).plugCongr M (fun τ =>
    Command.cutCase M .var (.both .nil) q (.left .nil) l .nil r τ) ρ

theorem performComm (u : L.Eff X A) (v : L.Eff X B)
    (d : Command L [X,X] [B,A]) (comm : ∀ x, M.Commutes u x v x) :
    let ctx := branch test X
    let t := Command.swapPerform u .var v .var (.both .nil) (.left .nil) d
    Judgment.Agrees M (.cmd [X])
      (ctx.plug (.perform u .var (.both .nil)
        (.muTilde (.perform v .var (.right (.left .nil)) (.muTilde d)))))
      (ctx.plugThinned t) :=
  (branch test X).plugThinnedCongr M (fun τ =>
    Command.performComm M u .var (.both .nil) v .var (.left .nil) d τ (comm _))

/-- When the left arm sheds a shared occurrence, the right arm keeps
the capture. The original cover is tightened to a right-only use. -/
theorem reduce (d : Command L [X,X] [X]) :
    Judgment.Agrees M (.cmd [X]) ((branch test X).plug d) ((branch test X).plugThinned d.reduce) :=
  (branch test X).plugThinnedCongr M (d.reduceSound M)

theorem shrink (X : Ty L.Base) :
    let d : Command L [.one] [X] := .cut .var (.left .nil) (.drop (.cut .unit .nil (.covar .here)))
    let ctx : Context L (.cmd [.one]) [X] (.cns (.sum .one X) [.one]) [X] :=
      .push (.push .hole .drop) (.caseLeft (.both .nil)
        (.drop (.cut .var (.left .nil) (.drop (.cut .unit .nil (.covar .here))))))
    ctx.plugThinned d.reduce = .full (.caseSum (.drop (.cut .unit .nil (.covar .here)))
      (.right .nil) (.drop d)) := rfl

end Lift

section Binder
variable {L : Sig.{s,p,e}} {A B : Ty L.Base}

/-- A discarded first component changes the binder mask, with no extra
syntax for the unused position. -/
theorem project :
    let ctx : Context L (.cmd [B]) [A,B] (.cns (.tensor A B) [B]) [] :=
      .push .hole (.split (.keep (.keep .nil)))
    let use : Command L [B] [B] := .cut .var (.left .nil) (.covar .here)
    let d : Command L [B] [A,B] := .cut .var (.left (.right .nil)) (.drop use)
    ctx.plugThinned d.reduce = .full (.splitSnd use) := rfl

/-- Losing the incoming value changes the binder to a drop. The second
input remains shared with the join handler, in the same position. -/
theorem underJoin :
    let use : Command L [A,B] [B] := .cut .var (.left .nil) (.covar (.there .here))
    let hole : Command L [A,B] [A,B] := .cut .var (.left (.right .nil)) (.drop use)
    let handler : Consumer L A [B] [B] := .drop (.cut .var (.left .nil) (.covar .here))
    let ctx : Context L (.cmd [A,B]) [A,B] (.cmd [B]) [.sum A A, B] :=
      .push (.push (.push (.push .hole .muTilde)
        (.caseRight (.covar .here) (.right .nil))) (.cut .var (.left (.right .nil))))
        (.joinLeft (.left (.both .nil)) handler)
    ctx.plugThinned hole.reduce =
      .full (.join (.cut .var (.left (.right .nil))
        (.caseSum (.covar .here) (.right .nil) (.drop use))) (.left (.both .nil)) handler) := by
  intro use hole handler ctx
  have dead : hole.reduce = (⟨[B], .skip (.keep .nil), use⟩ : Thinned (Command L [A,B]) [A,B]) := rfl
  rw [dead]
  rfl

end Binder

namespace Exact

/-- The sole request has a unique argument and arbitrarily many replies. -/
inductive Read : Ty Unit → Ty Unit → Type where
  | ask : Read .one (.base ())

private abbrev L : Sig := ⟨Unit, fun _ _ => Empty, Read⟩
private abbrev T : Ty L.Base := .base ()
private abbrev V : L.Base → Type := fun _ => Nat
private def ops : PureOp L V := fun f => nomatch f

private local instance : DecidableEq (Request L V)
  | ⟨Read.ask, _⟩, ⟨Read.ask, _⟩ => .isTrue rfl

private def query : Command L [T,T,T] [] := .perform Read.ask .unit .nil (.covar .here)

private def next {D : Ctx L.Base} : Consumer L T (T :: D) [] :=
  .drop (.perform Read.ask .unit .nil (.covar .here))

private def before : Command L [T] [] := .join (.join query .nil next) .nil next
private def after : Command L [T] [] := .join (query.route .pack) .nil (next.cascade .nil next)

/-- Both joins issue all three requests in precisely the same order, for
every finite script including scripts that stop early. -/
theorem joinRequests :
    Container.Free.Agreement
      (before.evalFree V ops ⟨⟨trivial, trivial⟩, trivial⟩ ⟨⟩)
      (after.evalFree V ops ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩ ⟨⟩) :=
  before.evalFree_agreement ops after _ _ _ _
    (query.joinAssoc (LawfulElgotModel.rel Container.Script.machine ops) .nil next .nil next ⟨⟩)

end Exact

namespace Divergence
open Iteration

private abbrev model := LawfulElgotModel.rel machine ops
private abbrev tests := Contextual.Tests.ofModel (D := [Word]) (Γ := [Word]) model

/-- No output annotation is required to certify an unrolling of a loop
with no finite runs. -/
def spin : Candidate tests forever :=
  ⟨.loop .var (.left .nil) (Consumer.covar .here).twice,
    fun ρ => Command.loopUnroll2 model .var (.left .nil) (.covar .here) ρ⟩

theorem noResult (n : Nat) (out : Relational.Out Unit Unit (ExitVal V [Word])) :
    ¬ Nonempty (spin.term.eval model.toElgotModel ⟨n, ⟨⟩⟩ () out) :=
  fun run => noOutcome n out ((spin.correct ⟨n, ⟨⟩⟩ () out).mpr run)

/-- Relational eligibility does not certify termination. A total proof
would produce a finite path even at this input. -/
theorem noTotal {r : Container.DepPoly ((Eff L V).runtime Unit Unit)}
    {Q : Relational.Out Unit Unit (ExitVal V [Word]) → Type u}
    (ev : Container.Evidence r machine) (n : Nat) :
    ¬ Nonempty (Command.Verify ops r true Q spin.term ⟨n, ⟨⟩⟩ ()) := by
  rintro ⟨h⟩
  obtain ⟨out, run, _⟩ := h.total ev
  exact noResult n out ⟨run⟩

theorem finite (d : Command L [Word] [Word]) (c : Candidate tests d)
    (n : Nat) (out : Relational.Out Unit Unit (ExitVal V [Word]))
    (path : d.eval model.toElgotModel ⟨n, ⟨⟩⟩ () out) :
    Nonempty (c.term.eval model.toElgotModel ⟨n, ⟨⟩⟩ () out) :=
  (c.correct ⟨n, ⟨⟩⟩ () out).mp ⟨path⟩

theorem cannotReplace : ¬ Contextual.Equivalent tests guarded spin.term :=
  fun h => distinct (fun s out => (h ⟨(5 : Nat), ⟨⟩⟩ s out).trans
    (spin.correct ⟨(5 : Nat), ⟨⟩⟩ s out).symm)

end Divergence
end Sonatina.Checks.Contexts
