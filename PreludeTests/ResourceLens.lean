import Prelude

/-! Checks for translation across a retained caller frame. -/

set_option autoImplicit false
set_option genInjectivity false

namespace PreludeTests.ResourceLens

open Prelude PRSA PRSA.Poly
open scoped Prelude

namespace Ordinary

universe r c b c' b' x p q p' q'
variable {C : Container.{c,b}} {D : Container.{c',b'}}

abbrev trivial (C : Container) : Poly PUnit.{r+1} where
  Pre _ := C.Shape
  Post _ c _ := C.Pos c

def adapter (f : Container.Hom C D) : Local (trivial.{r} C) (trivial.{r} D) :=
  Local.mk fun c =>
    { left := .unit, right := .unit, px := f.shape c, sep := .unit
      qx := fun _ d => f.position c d }

def pack {X : Type x} (a : C.Ext X) : (trivial.{r} C).Step (fun _ => X) .unit :=
  { left := .unit, right := .unit, px := a.1, sep := .unit, qx := fun _ => a.2 }

/-- With trivial resources an ordinary lens acts exactly as before. -/
def agrees {X : Type x} (f : Container.Hom C D) (a : C.Ext X) :
    (adapter.{r} f).extend.apply (pack a) ≡ pack (f.apply a) := .refl

def contract (A : Container.DepPoly.{_,_,p,q} C) : Contract (trivial.{r} C) :=
  fun _ => { Pre := A.Pre, Post := fun c h d => A.Post c h d.2 }

/-- With a unique resource and split, the ordinary and local verifications
recover each other's admission and evidence for every reply. -/
def liftIso (f : Container.Hom C D) (A : Container.DepPoly.{_,_,p,q} C)
    (B : Container.DepPoly.{_,_,p',q'} D) :
    Iso (f.Lift A B) ((adapter.{r} f).Verified (contract A) (contract B)) where
  to w _ c h := ⟨(w c h).admit, fun d => (w c h).decode d.2.value⟩
  inv w c h :=
    let step := w .unit c h
    ⟨step.admit, fun d => step.decode ⟨.unit, {received := .unit, split := .unit, value := d}⟩⟩
  invTo _ := .refl
  toInv _ := .refl

end Ordinary

namespace Cells

/-- Two adapter slots and a caller slot. Each slot has at most one owner. -/
abbrev Store := Option Nat × Option Nat × Option Nat
abbrev both (a b : Nat) : Store := (some a, some b, none)
abbrev second (b : Nat) : Store := (none, some b, none)
abbrev total (a b z : Nat) : Store := (some a, some b, some z)
abbrev vacant : Store := (none, none, none)

/-- A request carries a word and ownership of exactly the indicated slots.
The response must return the same slots. -/
abbrev call (own : Store) : Poly Store where
  Pre r := Nat × (r ≡ own)
  Post _ _ r := Nat × (r ≡ own)

def spec (own : Store) (op : Nat → Nat) : Contract (call own) := fun _ =>
  { Pre := fun c => (n : Nat) × (c.1 ≡ n)
    Post := fun _ h d => d.2.1 ≡ op h.1 }

def unique {a b c d : Store} (e : Sep a b c) (j : Sep a b d) : c ≡ d :=
  Identity.cong₂ Prod.mk (Join.det e.1 j.1)
    (Identity.cong₂ Prod.mk (Join.det e.2.1 j.2.1) (Join.det e.2.2 j.2.2))

variable {req held all : Store}

/-- Keep held while invoking the callee on req. Recover ownership of all
from the actual split supplied on return. -/
def wrap (e : Sep req held all) (k : Nat → Nat) : Local (call all) (call req) :=
  Local.mk fun c =>
    { px := ⟨c.1, .refl⟩
      sep := Identity.transport (Sep req held) c.2.symm e
      qx := fun {_ u} j y =>
        ⟨k y.1, unique (Identity.transport (fun r => Sep held r u) y.2 j) (comm e)⟩ }

def wrapOk (e : Sep req held all) (k op : Nat → Nat) :
    (wrap e k).Verified (spec all (k ∘ op)) (spec req op) :=
  fun _ _ h => ⟨h, fun _ post => Identity.cong k post⟩

def outer (a b : Nat) : Sep (second b) (some a, none, none) (both a b) :=
  (.refl, .refl, .refl)

def inner (b : Nat) : Sep vacant (second b) (second b) := (.refl, .refl, .refl)

def caller (a b z n : Nat) : (call (both a b)).Step (fun _ => Nat) (total a b z) :=
  { left := both a b, right := (none, none, some z)
    px := ⟨n, .refl⟩, sep := (.refl, .refl, .refl), qx := fun _ y => y.1 + z }

def echo (t : Store) : Container.Section ((call vacant).signature t) :=
  fun s => ⟨_, comm s.split, s.cmd⟩

def echoOk (t : Store) : Container.Evidence ((spec vacant id).framed t) (echo t) :=
  fun _ h => h.2

def scale (a : Nat) (x : Nat) := x * a
def shift (b : Nat) (x : Nat) := x + b

def pipeline (a b : Nat) :=
  (wrap (outer a b) (scale a)).extend.trans (wrap (inner b) (shift b)).extend

def execute (a b z n : Nat) :=
  run ((pipeline a b).apply (caller a b z n)) (echo _)

/-- Test both decoders, the order of the operations and the outer capture. -/
def returns (a b z n : Nat) : execute a b z n ≡ ⟨total a b z, (n + b) * a + z⟩ := .refl

def fusedReturns (a b z n : Nat) :
    run (((wrap (outer a b) (scale a)).fuse (wrap (inner b) (shift b))).extend.apply
      (caller a b z n)) (echo _) ≡ execute a b z n := .refl

/-- Derive the same result from the caller and the two contracts. -/
def verified (a b z n : Nat) :
    (execute a b z n).2 ≡ (n + b) * a + z :=
  let specA := spec (both a b) (scale a ∘ (shift b ∘ id))
  let w : Check specA.framed (fun _ v => v ≡ (n + b) * a + z) (caller a b z n) :=
    ⟨⟨n, .refl⟩, fun _ h => Identity.cong (fun x => x + z) h⟩
  let f := wrapOk (outer a b) (scale a) (shift b ∘ id)
  let g := wrapOk (inner b) (shift b) id
  ((f.extend.trans g.extend).check w).run (echoOk _)

/-- A provider cannot duplicate the caller's slot, even by changing its value. -/
def noAlias {a b z z' : Nat} {u : Store}
    (j : Sep ((pipeline a b).apply (caller a b z 0)).right (none, none, some z') u) :
    Empty :=
  Join.exclusive j.2.2

end Cells

namespace Tagged

/-- The carrier has one point and each composition carries two bits. -/
inductive Point where
  | here

def flip (e : Bool × Bool) := (e.1, if e.1 then !e.2 else e.2)

/-- Rotation sends (inner, outer) to (flip outer, inner). The inverse rotation
recovers both pairs. No coherence axiom relates longer sequences of rotations. -/
instance : PRSA Point where
  Eqv _ _ := Unit
  eqvRefl _ := ()
  eqvSymm _ := ()
  eqvTrans _ _ := ()
  Sep _ _ _ := Bool × Bool
  unit := .here
  idLeft _ := (false, false)
  idLeftInv _ := ()
  comm e := e
  assocMid _ _ := .here
  assocOuter _ outer := flip (outer ())
  assocInner inner _ := inner ()
  resp _ _ _ e := e

abbrev one : Poly Point where
  Pre _ := Unit
  Post _ _ _ := Unit

def pass : Local one one :=
  Local.mk fun _ =>
    { left := .here, right := .here, px := (), sep := (false, false), qx := fun _ _ => () }

def spec : Contract one := fun _ =>
  { Pre := fun _ => Unit
    Post := fun c _ d => d.2 ≡ c }

def valid : pass.Verified spec spec :=
  fun _ _ _ => ⟨(), fun _ _ => .refl⟩

def observe : one.Step (fun _ => Bool) .here :=
  { left := .here, right := .here, px := (), sep := (false, false), qx := fun split _ => split.2 }

def answer : Container.Section (one.signature .here) :=
  fun _ => ⟨.here, { received := .here, split := (true, false), value := () }⟩

def staged := pass.extend.trans pass.extend
def fused := (pass.fuse pass).extend

def stagedOk : staged.Lift spec.framed spec.framed := valid.extend.trans valid.extend
def fusedOk : fused.Lift spec.framed spec.framed := (valid.fuse valid).extend

def sameIssue : staged.send ⟨observe.px, observe.sep⟩ ≡
    fused.send ⟨observe.px, observe.sep⟩ := .refl

def twoRotations : (run (staged.apply observe) answer).2 ≡ false := .refl
def oneRotation : (run (fused.apply observe) answer).2 ≡ true := .refl

/-- A continuation can distinguish these translations even with a constant provider. -/
def distinguishes (h : (run (staged.apply observe) answer).2 ≡
    (run (fused.apply observe) answer).2) : Empty :=
  Identity.transport (fun b => if b then Empty else Unit) (twoRotations.symm.trans
    (h.trans oneRotation)) ()

def noAgreement (h : Container.Hom.Agreement (staged.hom .here) (fused.hom .here)) : Empty :=
  distinguishes (Identity.cong Sigma.snd
    (Lens.runAgreement (l := staged) (m := fused) observe (h _) answer))

/-! A change of presentation can absorb the extra rotation at the boundary. -/

open Lens

def change : Lens one one :=
  fun _ s => ⟨{ s with split := flip s.split }, fun _ d => { d with split := flip d.split }⟩

def twice : (change.trans change).Agrees (Lens.id one) :=
  fun t s => by
    cases s with
    | mk cmd pair =>
      rcases pair with ⟨a, b⟩
      cases a <;> cases b <;>
        refine ⟨.refl, ?_⟩ <;>
        intro d <;>
        rcases d with ⟨u, ⟨⟨x, y⟩, value⟩⟩ <;>
        cases x <;> cases y <;> exact .refl

def rename : Rename one one := ⟨change, change, twice, twice⟩

def comparison : Square staged fused (Lens.id one) change :=
  fun t s => by
    cases s with
    | mk cmd pair =>
      rcases pair with ⟨a, b⟩
      cases a <;> cases b <;>
        refine ⟨.refl, ?_⟩ <;>
        intro d <;>
        rcases d with ⟨u, ⟨⟨x, y⟩, value⟩⟩ <;>
        cases x <;> cases y <;> exact .refl

def withChangedProvider :
    run (staged.apply observe) ((change.hom .here).run answer) ≡
      run (fused.apply observe) answer :=
  Square.run (l := staged) (m := fused) (u := Lens.id one) (v := change)
    comparison observe answer

/-! An admission can require a particular first bit of the resumption.
The final Bool is proof-relevant data in the provider's presentation. -/

def marked : one.Spec := fun _ =>
  { Pre := fun _ => Bool
    Post := fun _ h d => (if h then d.2.split.1 ≡ true else Unit) × Bool }

def changed : change.Lift marked marked :=
  fun _ _ h => ⟨h, fun _ v => (v.1, !v.2)⟩

def roundTrip : Lift.Above twice (changed.trans changed) (.id marked) :=
  fun t s h => by
    rcases s with ⟨cmd, ⟨a, b⟩⟩
    cases a <;> cases b <;>
      refine ⟨.refl, ?_⟩ <;>
      intro d post <;>
      rcases d with ⟨u, ⟨⟨x, y⟩, value⟩⟩ <;>
      rcases post with ⟨w, bit⟩ <;>
      cases x <;> cases y <;> cases bit <;> exact .refl

def lifted : rename.Verified marked marked :=
  ⟨changed, changed, roundTrip, roundTrip⟩

def markStaged : staged.Lift marked marked :=
  fun _ _ h => ⟨h, fun _ w => w⟩

def markFused : fused.Lift marked marked :=
  fun _ _ h => ⟨h, fun _ w => (w.1, !w.2)⟩

def overComparison : Square.Verified comparison markStaged markFused (.id marked) changed :=
  fun t s h => by
    rcases s with ⟨cmd, ⟨a, b⟩⟩
    cases a <;> cases b <;>
      refine ⟨.refl, ?_⟩ <;>
      intro d post <;>
      rcases d with ⟨u, ⟨⟨x, y⟩, value⟩⟩ <;>
      cases x <;> cases y <;> exact .refl

def derived : fused.Lift marked marked :=
  (Rename.Verified.refl marked).reindex (m := fused) lifted comparison markStaged

def answerOk : Container.Evidence (marked .here) answer :=
  fun _ h => match h with
    | false => ⟨(), false⟩
    | true => ⟨.refl, false⟩

def callerProof : Check marked (fun _ _ => Bool) observe :=
  ⟨true, fun _ post => post.2⟩

def observed : (⟨.here, true, true⟩ : (_ : Point) × (_ : Bool) × Bool) ≡
    ⟨(run (fused.apply observe) answer).1, (run (fused.apply observe) answer).2,
      (derived.check callerProof).run answerOk⟩ := .refl

def verifiedRun :
    (⟨(run (staged.apply observe) ((change.hom .here).run answer)).1,
      (run (staged.apply observe) ((change.hom .here).run answer)).2,
      (markStaged.check callerProof).run (changed.provider answerOk)⟩ :
      (_ : Point) × (_ : Bool) × Bool) ≡
    ⟨(run (fused.apply observe) answer).1, (run (fused.apply observe) answer).2,
      (markFused.check callerProof).run answerOk⟩ :=
  Lift.Above.run overComparison answerOk callerProof

/-- The same underlying lens admits another lift that omits the change of
evidence. The commuting square of polynomial maps cannot rule this out. -/
def unchanged : fused.Lift marked marked :=
  fun _ _ h => ⟨h, fun _ w => w⟩

def missingChange (k : Square.Verified comparison markStaged unchanged (.id marked) changed) :
    Empty :=
  let h := Lift.Above.run k answerOk callerProof
  Identity.transport (fun z => if z.2.2 then Unit else Empty) h ()

end Tagged

namespace Reuse
open Cells

abbrev request (b : Nat) := call (second b)
abbrev increment (b : Nat) := (spec (second b) Nat.succ).framed

/-- The caller keeps z. The first reply supplies both the input and the
exclusive slot for the second call. Its split justifies the next issue. -/
def twice (z b n : Nat) :
    (request b).Step ((request b).Step (fun _ => Nat)) (both z b) :=
  { left := second b, right := (some z, none, none)
    px := ⟨n, .refl⟩, sep := outer z b
    qx := fun j y => { px := y, sep := comm j, qx := fun _ y' => y'.1 + z } }

def result (z b n : Nat) (u : Store) (r : Nat) :=
  (u ≡ both z b) × (r ≡ n + 2 + z)

def valid (z b n : Nat) :
    Verify (increment b) (fun _ next => Verify (increment b) (result z b n) next) (twice z b n) :=
  ⟨⟨n, .refl⟩, fun _ _ h => ⟨⟨n + 1, h⟩, fun j y post =>
    ⟨unique (Identity.transport (fun r => Sep (some z, none, none) r _) y.2 j)
      (comm (outer z b)), Identity.cong (fun x => x + z) post⟩⟩⟩

def provider (b : Nat) (t : Store) : Container.Section ((request b).signature t) :=
  fun s => ⟨_, comm s.split, s.cmd.1 + 1, s.cmd.2⟩

def providerOk (b : Nat) (t : Store) : Container.Evidence (increment b t) (provider b t) :=
  fun _ h => Identity.cong Nat.succ h.2

def execute (z b n : Nat) :=
  let k := run (twice z b n) (provider b _)
  run k.2 (provider b _)

def restored (z b n : Nat) : result z b n (execute z b n).1 (execute z b n).2 :=
  let w := ((verifyIso _ _ _).to (valid z b n)).run (providerOk b _)
  ((verifyIso _ _ _).to w).run (providerOk b _)

def noDuplicate {b : Nat} {t : Store} (e : Sep (second b) (second b) t) : Empty :=
  Join.exclusive e.2.1

end Reuse

section Strength

universe r c b x v p q i j

/-- Tensorial strength carries a captured value and its evidence through
one call. The two result predicates have independent universe levels. -/
def retain {R : Type r} [PRSA R] {P : Poly.{r,c,b} R} {a f t : R}
    {X : R → Type x} {F : R → Type v} (A : Contract.{r,c,b,p,q} P)
    (D : (u : R) → X u → Type i) (E : (u : R) → F u → Type j)
    (m : P.Step X a) (σ : Sep a f t) (y : F f)
    (w : Verify A.framed D m) (e : E f y) :
    Verify A.framed (fun _ z => E z.left z.px × D z.right z.qx)
      (m.under (Y := Star F X) σ (fun j x => ⟨y, j, x⟩)) :=
  Verify.under (A := A) (D := D) w σ (fun _ _ post => ⟨e, post⟩)

end Strength
end PreludeTests.ResourceLens
