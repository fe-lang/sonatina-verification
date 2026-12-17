import Sonatina.Analysis.Consumer
import Sonatina.Checks.Sequent

/-!
# Where a producer admission is chosen

Each admission constrains just one arm to return zero. The cut premise
chooses one admission. A pure supplier has both proofs at the same answer.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Admissions

open Prelude Sonatina.Sequent Exchange
open Structural

private def offered : Container.DepPoly (valueInteraction valBase (.sum Tag Tag) []) where
  Pre _ := Bool
  Post _ a t := match t with
    | .inl x => if a then Unit else PLift (x = Sum.inl ())
    | .inr y => if a then PLift (y = Sum.inl ()) else Unit

private def zero : Container.DepPoly (interaction valBase [Tag] []) where
  Pre _ := Unit
  Post _ _ x := PLift (ExitVal.get x = Sum.inl ())

private def forget : Consumer Structural (.sum Tag Tag) [Tag] [] := .caseSum (.covar .here) .nil (.covar .here)
private def leftZero : Producer Structural (.sum Tag Tag) [] := .inl (.inl .unit)

/-- The actual producer meets both admissions and the cut returns zero. -/
def inhabited : Container.Evidence offered (leftZero.evalVal valBase pureOp) ×
    Container.Evidence zero
      ((Command.cut leftZero .nil forget).runPure valBase pureOp ⟨trivial, trivial⟩) :=
  ⟨fun _ a => by cases a; exact ⟨rfl⟩; exact (), fun _ _ => ⟨rfl⟩⟩

/-- Choosing independently lets the left arm pick false and the right pick true. -/
def independent :
    ((a : Bool) × ((x : Val valBase Tag) → offered.Post ⟨⟩ a (.inl x) → zero.Post ⟨⟩ () (Sum.inl x))) ×
    ((a : Bool) × ((y : Val valBase Tag) → offered.Post ⟨⟩ a (.inr y) → zero.Post ⟨⟩ () (Sum.inl y))) :=
  ⟨⟨false, fun _ e => e⟩, ⟨true, fun _ e => e⟩⟩

/-- Under either shared admission the unconstrained arm may return one. -/
theorem noShared
    (req : forget.Requirements valBase pureOp ⟨trivial, trivial⟩ .nil offered zero) : False :=
  match req ⟨⟩ () with
  | ⟨false, _, right⟩ => nomatch (right (Sum.inr ()) ()).down
  | ⟨true, left, _⟩ => nomatch (left (Sum.inr ()) ()).down

private def tagged : Container.DepPoly (interaction valBase [.sum Tag Tag] []) where
  Pre := offered.Pre
  Post ρ a z := offered.Post ρ a (ExitVal.get z)

/-- Keeping the tag lets each caller admission select its matching witness. -/
def perAdmission :
    (Consumer.covar .here : Consumer Structural (.sum Tag Tag) [.sum Tag Tag] []).Requirements
      valBase pureOp trivial .nil offered tagged :=
  fun _ h => ⟨h, fun _ e => e⟩

theorem noFixed (a : Bool) (handle : (h : Bool) → (t : Val valBase (.sum Tag Tag)) →
    offered.Post ⟨⟩ a t → offered.Post ⟨⟩ h t) : False :=
  noShared fun _ _ => ⟨a, fun x => handle false (.inl x), fun y => handle true (.inr y)⟩

end Sonatina.Checks.Admissions

namespace Sonatina.Checks.Consumer

open Prelude Sonatina.Sequent Exchange
open Structural

-- A nested case preserves the pair on the first two routes. The last
-- route splits the payload and exchanges the fields.
private abbrev PairTy := Ty.tensor Tag Tag
private abbrev Input := Ty.sum PairTy (.sum PairTy PairTy)
private def choose : Consumer Structural Input [PairTy] [] :=
  .caseSum (.covar .here) .nil (.caseSum (.muTilde (.cut .var (.left .nil) (.covar .here)))
    .nil (.splitBoth (send (second Tag))))

private def payload : Val valBase Input → Val valBase PairTy
  | .inl xy | .inr (.inl xy) | .inr (.inr xy) => xy

private instance : DecidableEq (Val valBase Tag) := inferInstanceAs (DecidableEq (Sum Unit Unit))

/-- No input can invoke an impossible continuation, even under an empty postcondition. -/
theorem absurdVacuous :
    let k : Consumer Structural .zero [Tag] [] := .absurd
    (k.decideFinite trivial ⟨⟩ (fun _ _ => Empty) (fun x => nomatch x)).isYes = true := rfl

/-- Both exits carry unit. Only the exit occurrence distinguishes the two
arms, so a caller requiring the first exit must reject the second. -/
theorem secondExitRejected :
    let k : Consumer Structural Tag [.one, .one] [] :=
      .caseSum (.covar .here) .nil (.covar (.there .here))
    (k.decideFinite ⟨trivial, trivial⟩ ⟨⟩ (fun _ z => PLift (Sum.isLeft z = true))
      (fun _ z => Dec.ofDecidable (Sum.isLeft z = true))).isYes = false := rfl

/-- The body ignores the tag but the relation requires the left tag. -/
theorem dropRequiresAll {R : Ty Structural.Base} {Γ : Ctx Structural.Base}
    (d : Command Structural [R] Γ) (hd : d.isStraight) (ρ : Env valBase Γ) :
    ((Sequent.Consumer.drop (A := Tag) d).decideFinite hd ρ
      (fun t _ => PLift (t = Sum.inl ()))
      (fun t _ => Dec.ofDecidable (t = Sum.inl ()))).isYes = false := rfl

/-- The two outputs refer to the same occurrence of the tag. -/
theorem sharedAgrees :
    let k : Consumer Structural Tag [PairTy] [] :=
      .muTilde (.cut (.pair .var (.both .nil) .var) (.left .nil) (.covar .here))
    (k.decideFinite trivial ⟨⟩
      (fun _ out => PLift ((ExitVal.get out).1 = (ExitVal.get out).2))
      (fun _ out => Dec.ofDecidable ((ExitVal.get out).1 = (ExitVal.get out).2))).isYes = true := rfl

/-- Only the second tag is bound. The obligation can still distinguish both
fields of the offered pair, even though their types coincide. -/
theorem maskedProjection :
    let k : Consumer Structural PairTy [Tag] [] :=
      .splitSnd (.cut .var (.left .nil) (.covar .here))
    let check := fun (field : Val valBase PairTy → Val valBase Tag) =>
      (k.decideFinite trivial ⟨⟩
        (fun xy out => PLift (ExitVal.get out = field xy))
        (fun xy out => Dec.ofDecidable (ExitVal.get out = field xy))).isYes
    check Prod.snd = true ∧ check Prod.fst = false := ⟨rfl, rfl⟩

/-- The same arm syntax reads a different retained tag in each branch. -/
theorem armSupports :
    let arm : Consumer Structural .one [Tag] [Tag] :=
      .drop (.cut .var (.left .nil) (.covar .here))
    let k : Consumer Structural Tag [Tag] [Tag, Tag] :=
      .caseSum arm (.left (.right .nil)) arm
    let test := fun ρ => (k.decideFinite ⟨trivial, trivial⟩ ρ (fun t out => PLift (ExitVal.get out = t))
      (fun t out => Dec.ofDecidable (ExitVal.get out = t))).isYes
    test ⟨Sum.inl (), Sum.inr (), ⟨⟩⟩ = true ∧
    test ⟨Sum.inr (), Sum.inl (), ⟨⟩⟩ = false := ⟨rfl, rfl⟩

/-- A projection fails only on the last route with unequal fields. -/
theorem projectionRejected :
    (choose.decideFinite ⟨trivial, trivial, trivial⟩ ⟨⟩ (fun t out => PLift ((payload t).1 = (ExitVal.get out).1))
      (fun t out => Dec.ofDecidable ((payload t).1 = (ExitVal.get out).1))).isYes = false := rfl

private def same (xy : Val valBase PairTy) : Bool := decide (xy.1 = xy.2)

/-- The same case preserves whether the two fields agree. -/
theorem symmetryAccepted :
    (choose.decideFinite ⟨trivial, trivial, trivial⟩ ⟨⟩ (fun t out => PLift (same (payload t) = same (ExitVal.get out)))
      (fun t out => Dec.ofDecidable (same (payload t) = same (ExitVal.get out)))).isYes = true := rfl

end Sonatina.Checks.Consumer

namespace Sonatina.Checks.Admissions

open Prelude Sonatina.Sequent Exchange
open Structural

universe s p i j a b

/-- Collect all guarantees of a pure supplier at its single answer. -/
def together {C : Container.{s,p}} (P : Container.DepPoly.{s,p,i,j} C) : Container.DepPoly C where
  Pre _ := Unit
  Post u _ x := (h : P.Pre u) → P.Post u h x

def regroup {C : Container.{s,p}} (P : Container.DepPoly.{s,p,i,j} C) (f : Container.Section C) :
    Iso (Container.Evidence P f) (Container.Evidence (together P) f) where
  to h u _ := h u
  inv h u := h u ()
  invTo _ := rfl
  toInv _ := rfl

/-- The existing cut consumes the regrouped proof at the term's original cover. -/
def verifyTogether {A R : Ty Structural.Base} {Γ Δ Θ : Ctx Structural.Base} (p : Producer Structural A Γ)
    (w : Binding.Cover Γ Δ Θ) (k : Consumer Structural A [R] Δ) (hk : k.isStraight)
    {P : Container.DepPoly.{_,_,i,j} (valueInteraction valBase A Γ)}
    {S : Container.DepPoly.{_,_,a,b} (interaction valBase [R] Θ)}
    (good : Container.Evidence P (fun ρ => p.evalVal valBase pureOp ρ))
    (req : k.Requirements valBase pureOp hk w (together P) S) :
    Container.Evidence S (fun ρ => (Command.cut p w k).runPure valBase pureOp hk ρ) :=
  p.verifyCut valBase pureOp w k hk (P := together P) (S := S)
    ((regroup P (fun ρ => p.evalVal valBase pureOp ρ)).to good)
    (k.toAccepts valBase pureOp hk w (together P) S req)

def sharedBoth : forget.Requirements valBase pureOp ⟨trivial, trivial⟩ .nil (together offered) zero :=
  fun _ _ => ⟨(), fun _ h => h false, fun _ h => h true⟩

/-- Despite noShared, every pure supplier satisfying offered yields zero. -/
def forEverySection (p : Container.Section (valueInteraction valBase (.sum Tag Tag) []))
    (h : Container.Evidence offered p) :
    Container.Evidence zero ((forget.lens valBase pureOp ⟨trivial, trivial⟩ .nil).run p) :=
  let accepts := forget.toAccepts valBase pureOp ⟨trivial, trivial⟩ .nil (together offered)
    zero sharedBoth
  fun u a => (accepts u a).eval ((regroup offered p).to h)

def forEveryProducer (p : Producer Structural (.sum Tag Tag) [])
    (h : Container.Evidence offered (p.evalVal valBase pureOp)) :
    Container.Evidence zero ((Command.cut p .nil forget).runPure valBase pureOp ⟨trivial, trivial⟩) :=
  verifyTogether p .nil forget ⟨trivial, trivial⟩ (P := offered) (S := zero) h sharedBoth

private def leftOnly : Container.DepPoly (valueInteraction valBase (.sum Tag Tag) []) where
  Pre _ := Unit
  Post u _ := offered.Post u false

private def rightOne : Producer Structural (.sum Tag Tag) [] := .inr (.inr .unit)

/-- Without the right guarantee, a conforming producer returns one. -/
def missingRight : Container.Evidence leftOnly (rightOne.evalVal valBase pureOp) ×
    PLift (forget.Requirements valBase pureOp ⟨trivial, trivial⟩ .nil (together leftOnly) zero →
      False) :=
  ⟨fun _ _ => (), ⟨fun req =>
    let bad := verifyTogether rightOne .nil forget ⟨trivial, trivial⟩ (P := leftOnly) (S := zero)
      (fun _ _ => ()) req
    nomatch (bad ⟨⟩ ()).down⟩⟩

/-- Regrouping a provider's evidence cannot justify changing a request's permission. -/
def admitsForbidden :
    Container.FreeDep (together (Container.DepPoly.noCall Container.identity))
      (fun _ => Unit) (Container.Free.call (C := Container.identity) ()) :=
  .request () fun _ _ => .pure ()

end Sonatina.Checks.Admissions
