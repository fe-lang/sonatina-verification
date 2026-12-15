import Sonatina.Sequent
import Sonatina.Core.Choice
import Sonatina.Analysis.Sharing
import Sonatina.Checks.Store
import Sonatina.Checks.Reassociation
import Sonatina.Checks.Sequent

/-!
# Clients with independently sized data and evidence
-/

set_option autoImplicit false

universe s y w r a b c u v k

namespace Sonatina.Checks.Universes

open Prelude
open scoped Prelude

/-- Small identity runs can support independently sized admissions and results. -/
def identitySpec (P : Nat → Type u) (Q : (n : Nat) → P n → Nat → Type v) :
    Verification.Spec (Rel.id (A := Nat)) where
  Pre := P
  Post x a y _ := Q x a y

def identityValid (P : Nat → Type u) (Q : (n : Nat) → P n → Nat → Type v)
    (h : (n : Nat) → (a : P n) → Q n a n) : Verification.Valid (identitySpec P Q) :=
  fun x a _ run => Identity.transport (Q x a) run (h x a)

/-- A dependent wand accepts an extension at any witness level. -/
def extend {R : Type r} [PRSA R] (A : R → Type a) (B : {i : R} → A i → R → Type b)
    (C : {i j : R} → (x : A i) → B x j → R → Type c)
    (P : {t : R} → Verification.Left A B C t → Type u)
    (Q : {t : R} → Verification.Right A B C t → Type v)
    (h : {t : R} → (z : Verification.Left A B C t) → P z → Q (Verification.assoc A B C z))
    {t : R} (ab : PRSA.Conj A B t) : Verification.Rule A B C P Q ab :=
  fun split part => h ⟨ab, split, part⟩

def box : Container where
  Shape := Type
  Pos X := X → X

def keep : Container.Section box := fun _ => id

/-- The source labels range over types. The merged destination has a single small label. -/
def merge : Sharing.Arrow (C := box) (fun (i : Type) _ => i)
    (fun _ X f => (a : X) × (f a ≡ a))
    (Sharing.duplicated (fun _ => keep)) (Sharing.single Type keep) :=
  Sharing.share _ _ (fun _ _ => .refl)

def checkFrame {K : Type k} {V : Type v} [DecidableEq K] {A : Type a}
    (j : K) (old new : V) (F : Heap K V → Type w) (value : A) :
    Contextual.Equivalent (Store.tests (Store.Own j old F) (Store.update j new)
      (Store.finish value)) (.write value) .skip :=
  Store.erase value (Store.framedContract value (Store.updateEvidence new))

section ResourceLenses

open PRSA.Poly
universe cmd resp cmd' resp' pre post pre' post' result proof

/-- The same verified local adapter works for caller predicates and evidence
of independent sizes. The algebra fixes the universe of its split witnesses. -/
def adaptCaller {R : Type r} [PRSA R]
    {P : PRSA.Poly.{r,cmd,resp} R} {Q : PRSA.Poly.{r,cmd',resp'} R}
    {A : Contract.{r,cmd,resp,pre,post} P} {B : Contract.{r,cmd',resp',pre',post'} Q}
    {f : Local P Q} (ok : f.Verified A B)
    {X : R → Type result} {D : (u : R) → X u → Type proof}
    {i : R} {m : P.Step X i} (w : Verify A.framed D m) :
    Verify B.framed D (f.extend.apply m) :=
  (verifyIso B.framed D _).inv (ok.extend.check ((verifyIso A.framed D m).to w))

/-- An existing verified lens can change both boundaries independently.
A second implementation can be certified using the commuting square. -/
def changeBoundary {R : Type r} [PRSA R]
    {P : PRSA.Poly.{r,cmd,resp} R} {Q : PRSA.Poly.{r,cmd',resp'} R}
    {P' Q' : PRSA.Poly R} {l : Lens P Q} {m : Lens P' Q'}
    {left : Lens.Rename P P'} {right : Lens.Rename Q Q'}
    {A : Spec.{r,cmd,resp,pre,post} P} {B : Spec.{r,cmd',resp',pre',post'} Q}
    {A' : P'.Spec} {B' : Q'.Spec}
    (a : left.Verified A A') (b : right.Verified B B')
    (s : Lens.Square l m left.to right.to) (f : l.Lift A B) :
    m.Lift A' B' :=
  a.reindex b s f

end ResourceLenses

section
open Sonatina.Sequent Exchange

/-- A client keeps the original admission even when data, answers and
both parts of the specification live in unrelated universes. -/
def exchangePost {Atom : Type s} {A : Ty Atom} (V : Atom → Type v) (O : Type y)
    {S : Container.DepPoly.{max v y, y, a, b} (interaction V O (Inputs A))}
    (good : Container.Evidence S ((program (first A) (second A)).run V O))
    (ρ : Env V O (Inputs A)) (admit : S.Pre ρ) :
    S.Post ρ admit ((program (first A) (second A)).reduce.run V O ρ) :=
  preserve V O S good ρ admit

end

end Sonatina.Checks.Universes
