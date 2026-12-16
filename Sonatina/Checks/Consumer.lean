import Sonatina.Analysis.Consumer
import Sonatina.Checks.Sequent

/-!
# Where a producer admission is chosen

Each admission constrains just one arm to return zero. Forgetting the
outer tag requires both arms to return zero under the same admission.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Admissions

open Prelude Sonatina.Sequent Exchange
open scoped Prelude

private def offered : Container.DepPoly (interaction (.sum Tag Tag) []) where
  Pre _ := Bool
  Post _ a t := match t with
    | .inl x => if a then Unit else x ≡ Sum.inl ()
    | .inr y => if a then y ≡ Sum.inl () else Unit

private def zero : Container.DepPoly (interaction Tag []) where
  Pre _ := Unit
  Post _ _ x := x ≡ Sum.inl ()

private def forget : Consumer (.sum Tag Tag) [Tag] := .caseSum .covar .covar
private def leftZero : Producer (.sum Tag Tag) [] := .inl (.inl .unit)

/-- The actual producer meets both admissions and the cut returns zero. -/
def inhabited : Container.Evidence offered leftZero.run ×
    Container.Evidence zero (Command.cut leftZero .nil forget).run :=
  ⟨fun _ a => by cases a <;> constructor, fun _ _ => .refl⟩

/-- Choosing independently lets the left arm pick false and the right pick true. -/
def independent :
    ((a : Bool) × ((x : Val Tag) → offered.Post ⟨⟩ a (.inl x) → zero.Post ⟨⟩ () x)) ×
    ((a : Bool) × ((y : Val Tag) → offered.Post ⟨⟩ a (.inr y) → zero.Post ⟨⟩ () y)) :=
  ⟨⟨false, fun _ e => e⟩, ⟨true, fun _ e => e⟩⟩

/-- Under either shared admission the unconstrained arm may return one. -/
def noShared (req : forget.Requirements .nil offered zero) : Empty :=
  match req ⟨⟩ () with
  | ⟨false, _, right⟩ => nomatch (right (Sum.inr ()) ()).toEq
  | ⟨true, left, _⟩ => nomatch (left (Sum.inr ()) ()).toEq

/-- Keeping the tag lets each caller admission select its matching witness. -/
def perAdmission : Consumer.covar.Requirements .nil offered offered :=
  fun _ h => ⟨h, fun _ e => e⟩

def noFixed (a : Bool) (handle : (h : Bool) → (t : Val (.sum Tag Tag)) →
    offered.Post ⟨⟩ a t → offered.Post ⟨⟩ h t) : Empty :=
  noShared fun _ _ => ⟨a, fun x => handle false (.inl x), fun y => handle true (.inr y)⟩

end Sonatina.Checks.Admissions

namespace Sonatina.Checks.Consumer

open Prelude Sonatina.Sequent Exchange
open scoped Prelude

-- A nested case preserves the pair on the first two routes. The last
-- route splits the payload and exchanges the fields.
private abbrev PairTy := Ty.tensor Tag Tag
private abbrev Input := Ty.sum PairTy (.sum PairTy PairTy)
private def choose : Consumer Input [PairTy] :=
  .caseSum .covar (.caseSum (.muTilde (.cut .var (.left .nil) .covar))
    (.split (send (second Tag))))

private def payload : Val Input → Val PairTy
  | .inl xy | .inr (.inl xy) | .inr (.inr xy) => xy

/-- A projection fails only on the last route with unequal fields. -/
def projectionRejected :
    (choose.decideFinite ⟨⟩ (fun t out => (payload t).1 ≡ out.1)
      (fun t out => decideEq (α := Sum Unit Unit) (payload t).1 out.1)).isYes ≡ false := .refl

private def same (xy : Val PairTy) : Bool := (decideEq (α := Sum Unit Unit) xy.1 xy.2).isYes

/-- The same case preserves whether the two fields agree. -/
def symmetryAccepted :
    (choose.decideFinite ⟨⟩ (fun t out => same (payload t) ≡ same out)
      (fun t out => decideEq (same (payload t)) (same out))).isYes ≡ true := .refl

end Sonatina.Checks.Consumer

namespace Sonatina.Checks.Admissions

open Prelude Sonatina.Sequent Exchange
open scoped Prelude

/-- A section supplies the postconditions for both admissions at the same answer. -/
private def both : Container.DepPoly (interaction (.sum Tag Tag) []) where
  Pre _ := Unit
  Post u _ x := (a : offered.Pre u) → offered.Post u a x

def toBoth (p : Container.Section (interaction (.sum Tag Tag) []))
    (h : Container.Evidence offered p) : Container.Evidence both p :=
  fun u _ => h u

def fromBoth (p : Container.Section (interaction (.sum Tag Tag) []))
    (h : Container.Evidence both p) : Container.Evidence offered p :=
  fun u => h u ()

def sharedBoth : forget.Requirements .nil both zero :=
  fun _ _ => ⟨(), fun _ h => h false, fun _ h => h true⟩

/-- Despite `noShared`, every section satisfying `offered` makes the cut return zero. -/
def forEverySection (p : Container.Section (interaction (.sum Tag Tag) []))
    (h : Container.Evidence offered p) :
    Container.Evidence zero ((forget.lens .nil).run p) :=
  fun u a => (forget.toAccepts .nil both zero sharedBoth u a).eval (toBoth p h)

def forEveryProducer (p : Producer (.sum Tag Tag) []) (h : Container.Evidence offered p.run) :
    Container.Evidence zero (Command.cut p .nil forget).run :=
  forEverySection p.run h

end Sonatina.Checks.Admissions
