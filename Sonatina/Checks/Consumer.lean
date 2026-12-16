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

private def offered : Container.DepPoly (interaction (.sum Tag Tag) []) where
  Pre _ := Bool
  Post _ a t := match t with
    | .inl x => if a then Unit else PLift (x = Sum.inl ())
    | .inr y => if a then PLift (y = Sum.inl ()) else Unit

private def zero : Container.DepPoly (interaction Tag []) where
  Pre _ := Unit
  Post _ _ x := PLift (x = Sum.inl ())

private def forget : Consumer .pure (.sum Tag Tag) [Tag] [] := .caseSum (.covar .here) (.covar .here)
private def leftZero : Producer (.sum Tag Tag) [] := .inl (.inl .unit)

/-- The actual producer meets both admissions and the cut returns zero. -/
def inhabited : Container.Evidence offered leftZero.run ×
    Container.Evidence zero (Command.cut leftZero .nil forget).run :=
  ⟨fun _ a => by cases a; exact ⟨rfl⟩; exact (), fun _ _ => ⟨rfl⟩⟩

/-- Choosing independently lets the left arm pick false and the right pick true. -/
def independent :
    ((a : Bool) × ((x : Val Tag) → offered.Post ⟨⟩ a (.inl x) → zero.Post ⟨⟩ () x)) ×
    ((a : Bool) × ((y : Val Tag) → offered.Post ⟨⟩ a (.inr y) → zero.Post ⟨⟩ () y)) :=
  ⟨⟨false, fun _ e => e⟩, ⟨true, fun _ e => e⟩⟩

/-- Under either shared admission the unconstrained arm may return one. -/
theorem noShared (req : forget.Requirements .nil offered zero) : False :=
  match req ⟨⟩ () with
  | ⟨false, _, right⟩ => nomatch (right (Sum.inr ()) ()).down
  | ⟨true, left, _⟩ => nomatch (left (Sum.inr ()) ()).down

/-- Keeping the tag lets each caller admission select its matching witness. -/
def perAdmission : (Consumer.covar .here).Requirements .nil offered offered :=
  fun _ h => ⟨h, fun _ e => e⟩

theorem noFixed (a : Bool) (handle : (h : Bool) → (t : Val (.sum Tag Tag)) →
    offered.Post ⟨⟩ a t → offered.Post ⟨⟩ h t) : False :=
  noShared fun _ _ => ⟨a, fun x => handle false (.inl x), fun y => handle true (.inr y)⟩

end Sonatina.Checks.Admissions

namespace Sonatina.Checks.Consumer

open Prelude Sonatina.Sequent Exchange

-- A nested case preserves the pair on the first two routes. The last
-- route splits the payload and exchanges the fields.
private abbrev PairTy := Ty.tensor Tag Tag
private abbrev Input := Ty.sum PairTy (.sum PairTy PairTy)
private def choose : Consumer .pure Input [PairTy] [] :=
  .caseSum (.covar .here) (.caseSum (.muTilde (.cut .var (.left .nil) (.covar .here)))
    (.split (send (second Tag))))

private def payload : Val Input → Val PairTy
  | .inl xy | .inr (.inl xy) | .inr (.inr xy) => xy

private instance : DecidableEq (Val Tag) := inferInstanceAs (DecidableEq (Sum Unit Unit))

/-- The body ignores the tag but the relation requires the left tag. -/
theorem dropRequiresAll {R : Ty} {Γ : Ctx} (d : Command .pure [R] Γ) (ρ : Env Γ) :
    ((Sequent.Consumer.drop (A := Tag) d).decideFinite ρ
      (fun t _ => PLift (t = Sum.inl ()))
      (fun t _ => Dec.ofDecidable (t = Sum.inl ()))).isYes = false := rfl

/-- A projection fails only on the last route with unequal fields. -/
theorem projectionRejected :
    (choose.decideFinite ⟨⟩ (fun t out => PLift ((payload t).1 = out.1))
      (fun t out => Dec.ofDecidable ((payload t).1 = out.1))).isYes = false := rfl

private def same (xy : Val PairTy) : Bool := decide (xy.1 = xy.2)

/-- The same case preserves whether the two fields agree. -/
theorem symmetryAccepted :
    (choose.decideFinite ⟨⟩ (fun t out => PLift (same (payload t) = same out))
      (fun t out => Dec.ofDecidable (same (payload t) = same out))).isYes = true := rfl

end Sonatina.Checks.Consumer

namespace Sonatina.Checks.Admissions

open Prelude Sonatina.Sequent Exchange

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

/-- The existing cut consumes the regrouped proof at the term's original split. -/
def verifyTogether {A R : Ty} {Γ Δ Θ : Ctx} (p : Producer A Γ)
    (w : Binding.Split Γ Δ Θ) (k : Consumer .pure A [R] Δ)
    {P : Container.DepPoly.{_,_,i,j} (interaction A Γ)}
    {S : Container.DepPoly.{_,_,a,b} (interaction R Θ)}
    (good : Container.Evidence P p.run) (req : k.Requirements w (together P) S) :
    Container.Evidence S (Command.cut p w k).run :=
  p.verifyCut w k (P := together P) (S := S) ((regroup P p.run).to good)
    (k.toAccepts w (together P) S req)

def sharedBoth : forget.Requirements .nil (together offered) zero :=
  fun _ _ => ⟨(), fun _ h => h false, fun _ h => h true⟩

/-- Despite noShared, every pure supplier satisfying offered yields zero. -/
def forEverySection (p : Container.Section (interaction (.sum Tag Tag) []))
    (h : Container.Evidence offered p) :
    Container.Evidence zero ((forget.lens .nil).run p) :=
  fun u a => (forget.toAccepts .nil (together offered) zero sharedBoth u a).eval
    ((regroup offered p).to h)

def forEveryProducer (p : Producer (.sum Tag Tag) []) (h : Container.Evidence offered p.run) :
    Container.Evidence zero (Command.cut p .nil forget).run :=
  verifyTogether p .nil forget (P := offered) (S := zero) h sharedBoth

private def leftOnly : Container.DepPoly (interaction (.sum Tag Tag) []) where
  Pre _ := Unit
  Post u _ := offered.Post u false

private def rightOne : Producer (.sum Tag Tag) [] := .inr (.inr .unit)

/-- Without the right guarantee, a conforming producer returns one. -/
def missingRight : Container.Evidence leftOnly rightOne.run ×
    PLift (forget.Requirements .nil (together leftOnly) zero → False) :=
  ⟨fun _ _ => (), ⟨fun req =>
    let bad := verifyTogether rightOne .nil forget (P := leftOnly) (S := zero)
      (fun _ _ => ()) req
    nomatch (bad ⟨⟩ ()).down⟩⟩

/-- Regrouping a provider's evidence cannot justify changing a request's permission. -/
def admitsForbidden :
    Container.FreeDep (together (Container.DepPoly.noCall Container.identity))
      (fun _ => Unit) (Container.Free.call (C := Container.identity) ()) :=
  .request () fun _ _ => .pure ()

end Sonatina.Checks.Admissions
