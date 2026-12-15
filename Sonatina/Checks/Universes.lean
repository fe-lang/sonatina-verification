import Sonatina.Sequent
import Sonatina.Core.Choice
import Sonatina.Analysis.Sharing
import Sonatina.Checks.Store
import Sonatina.Core.Route
import Sonatina.Checks.Reassociation
import Sonatina.Binding

/-!
# Clients with independently sized data and evidence
-/

set_option autoImplicit false

universe s d y w r a b c u v k

namespace Sonatina.Checks.Universes

open Prelude
open scoped Prelude

/-- Removing a transfer works at independent source, destination, output and run levels. -/
def bypass {S : Type s} {D : Type d} {Y : Type y} (f : S → D) (body : Rel.{d, y, w} D Y) :
    Rel.Agreement ((Route.via id (.enter f)).run body) ((Route.enter f).run body) :=
  Route.lift body (fun _ => .refl)

/-- Small identity runs can support independently sized admissions and results. -/
def identitySpec (P : Nat → Type u) (Q : (n : Nat) → P n → Nat → Type v) :
    Verification.Spec (Rel.id (A := Nat)) where
  Pre := P
  Post x a y _ := Q x a y

def identityValid (P : Nat → Type u) (Q : (n : Nat) → P n → Nat → Type v)
    (h : (n : Nat) → (a : P n) → Q n a n) : Verification.Valid (identitySpec P Q) :=
  fun x a _ run => Identity.transport (Q x a) run (h x a)

/-- Each run between small values carries a small type as data. -/
def tagged : Rel Nat Nat := fun _ _ => Type

example : (bypass id tagged 0 1).to ⟨0, ⟨.refl⟩, 0, ⟨.refl⟩, Nat⟩ ≡
    ⟨0, ⟨.refl⟩, Nat⟩ := .refl

/-- Routing through a larger destination raises the run level. The body tag survives. -/
def path : Route (Type 1) Nat := .enter (fun _ => Type)
def body : Rel (Type 1) Nat := fun _ _ => Type

def direct : Verification.Spec tagged where
  Pre _ := Unit
  Post _ _ _ tag := tag → tag

def routed : Verification.Spec (path.run body) where
  Pre _ := Type 1
  Post _ A _ run := (A → A) × (run.2.2 → run.2.2)

def transport : Verification.Lift (fun x y => (path.normal body x y).symm) direct routed where
  pre _ _ := ()
  post _ _ _ _ h := ⟨id, h⟩

example : (transport.verify (fun _ _ _ _ => id) 0 (Type) 1
    ((path.normal body 0 1).inv Nat)).2 (7 : Nat) ≡ (7 : Nat) := .refl

/-- A dependent wand accepts an extension at any witness level. -/
def extend {R : Type r} [PRSA R] (A : R → Type a) (B : {i : R} → A i → R → Type b)
    (C : {i j : R} → (x : A i) → B x j → R → Type c)
    (P : {t : R} → Verification.Left A B C t → Type u)
    (Q : {t : R} → Verification.Right A B C t → Type v)
    (h : {t : R} → (z : Verification.Left A B C t) → P z → Q (Verification.assoc A B C z))
    {t : R} (ab : PRSA.Conj A B t) : Verification.Rule A B C P Q ab :=
  fun split part => h ⟨ab, split, part⟩

def assembly : Hole.Assembly Unit where
  Context _ := Type
  Filler X _ := X
  Fits _ _ := Type 1

def filled : assembly.Term () := assembly.insert Nat (PRSA.idLeft ()) ⟨(7 : Nat), Type⟩

def observer : Contextual.Tests (assembly.Term ()) Type where
  Test := Type 2
  observe _ term := term.parts.px

example : (Candidate.choose (Δ := observer) (source := filled) (fun _ => 0)
    [.refill (assembly.focus filled) ⟨(8 : Nat), Type⟩ (fun _ => .refl)]).winner.term.parts.qx ≡
    (7 : Nat) := .refl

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

section Sequents

open Sonatina.Sequent

universe ty val res pre post op req reply admit promise

/-- Both command indices and the external call contract survive reduction.
Each kind of code, value and evidence can inhabit its own universe. -/
def runReduced {Ty : Type ty} {V : Ty → Type val} {R : Type res} [PRSA R]
    {L : Language.{ty,val,res,pre,post,op,req,reply,admit,promise} R V}
    {i : R} {Γ : List Ty} {Z : Ports Ty}
    {S : Contract.{pre,post,val,max ty val} (All V Γ) (Message V Z)}
    (cmd : Command L i Γ Z S) {provider : Container.Section L.Requests}
    (good : Container.Evidence L.assumes provider) (x : All V Γ) (h : S.Pre x) :
    S.Post x h ((cmd.reduce.term.exec x).run provider) :=
  cmd.reduce.term.sound.run good x h

end Sequents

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

open Sonatina.Binding

/-- A verified provider interface can have its own pre- and postcondition
levels. Reuse a lift to it through the actual change of binding. -/
def reroute {R : Type r} [PRSA R] {S : Type s} {A B D Z X : List S}
    (c : Contracted A B D Z) (p : Elem.Same A X) (P : Protocol.{s,r,cmd,resp} R S)
    {U : Spec.{r,max cmd s,resp,pre,post} (P.ports (Site A B))}
    {V : Spec.{r,max cmd s,resp,pre',post'} (P.ports (fun x => Elem x Z))}
    (f : (P.wire c.resolve).Lift U V)
    {Y : R → Type result} {H : (u : R) → Y u → Type proof}
    {i : R} {m : (P.ports (Site A B)).Step Y i} (w : Verify U H m) :
    Verify V H ((P.wire (c.reassociate p).resolve).apply m) :=
  let g := Lens.Lift.move (m := P.wire (c.reassociate p).resolve) ((c.preserves p).square P) f
  (verifyIso V H _).inv (g.check ((verifyIso U H m).to w))

/-- Resource and specification universes stay independent of the
signature universe fixed by the three fragments. -/
def openRotation {R : Type r} [PRSA R] {S : Type s}
    {A B C M Z : Interface S} (w : Comp A B M) (t : Comp M C Z)
    (P : Protocol.{s,r,cmd,resp} R S)
    (U : Spec.{r,max cmd s,resp,pre,post} (P.ports (Sources A B C Z))) :
    let d := Boundary.tag A B C Z
    let r := w.reassociate t
    let f := d.before w t
    let g := d.after r.outer r.inner
    Lens.Lift.Above (l := P.wire f) (m := P.wire g) (r.square P)
      (P.admit f f U (fun _ _ => .refl)) (P.admit f g U r.same) :=
  (w.reassociate t).above P U

/-- Reuse a verified caller at a separately specified target interface. -/
def moveCaller {R : Type r} [PRSA R] {S : Type s}
    {A B C M Z : Interface S} (w : Comp A B M) (t : Comp M C Z)
    (P : Protocol.{s,r,cmd,resp} R S)
    {U : Spec.{r,max cmd s,resp,pre,post} (P.ports (Sources A B C Z))}
    {V : Spec.{r,max cmd s,resp,pre',post'}
      (P.ports (fun x => Elem x (Destinations A B C Z)))}
    (l : (P.wire ((Boundary.tag A B C Z).before w t)).Lift U V)
    {Y : R → Type result} {H : (u : R) → Y u → Type proof}
    {i : R} {m : (P.ports (Sources A B C Z)).Step Y i} (h : Verify U H m) :
    let r := w.reassociate t
    Verify V H ((P.wire ((Boundary.tag A B C Z).after r.outer r.inner)).apply m) :=
  let g := ((w.reassociate t).transport P l).1
  (verifyIso V H _).inv (g.check ((verifyIso U H m).to h))

universe body

/-- A selected cut fixes the local interface independently of the root
specifications, the type of client bodies and the runtime algebra. -/
def nestedCaller {R : Type r} [PRSA R] {S : Type s} {Body : Interface S → Type body}
    {F T : Frontier S} {A Z : Interface S} {d : Tree Body T Z} (i : d.Position F A)
    (p : Tree.Pass Body) (P : Protocol.{s,r,cmd,resp} R S)
    {U : Spec.{r,max cmd s,resp,pre,post} (P.ports (Tree.Source T Z))}
    {V : Spec.{r,max cmd s,resp,pre',post'} (P.ports (Tree.Target T Z))}
    (l : (P.wire d.route).Lift U V)
    {Y : R → Type result} {H : (u : R) → Y u → Type proof}
    {j : R} {m : (P.ports (Tree.Source T Z)).Step Y j} (h : Verify U H m) :
    Verify V H ((P.wire (p.within i).term.route).apply m) :=
  (p.within i).verify P l h

end ResourceLenses

section OpenSequents

open Sonatina.Sequent
universe ty val res pre post op req reply admit promise

/-- Entry through a public label can have its own admission and result evidence. -/
def runOpen {Ty : Type ty} {V : Ty → Type val} {R : Type res} [PRSA R]
    {L : Language.{ty,val,res,pre,post,op,req,reply,admit,promise} R V}
    {i : R} {Γ : List Ty} {Z : Ports Ty} {K : Labels Ty}
    {S : Sonatina.Sequent.Spec.{ty,val,pre,post} V Γ Z K}
    (cmd : Code L i Γ Z K S) {provider : Container.Section L.Requests}
    (good : Container.Evidence L.assumes provider) (x : Input V Γ K.exports) (h : S.Pre x) :
    S.Post x h ((cmd.eval x).run provider) :=
  cmd.verified.run good x h

end OpenSequents

end Sonatina.Checks.Universes
