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

/-- Sending the second slot exposes its current value. A reply can
return that slot with a different value. -/
abbrev slot (s : Store) := (n : Nat) × (s ≡ second n)

abbrev request : Poly Store where
  Pre := slot
  Post _ _ := slot

/-- Each admission records the expected value and a receipt from
earlier calls. The next receipt is evidence, invisible to the program. -/
def increment : Contract request := fun _ =>
  { Pre := fun c => (n : Nat) × (c.1 ≡ n) × Nat
    Post := fun _ h d => (d.2.1 ≡ h.1 + 1) × Nat }

def first (n : Nat) : request.Issue (second n) :=
  ⟨⟨n, .refl⟩, comm (inner n)⟩

def again (n : Nat) (u : Store) (d : request.Reply (first n) u) :
    request.Free (fun _ => Nat) u :=
  .impure d.value (comm d.split) fun _ y => .pure y.1

def twice (n : Nat) : request.Free (fun _ => Nat) (second n) :=
  (Free.call (first n)).bind (again n)

def updated (n : Nat) (s : Store) (x : Nat) :=
  (s ≡ second (n + 2)) × (x ≡ n + 2) × Nat

/-- The first reply supplies the next issue's split, command and admission. -/
def valid (n : Nat) : Free.Verified increment.framed (updated n) (twice n) :=
  let h := Free.Verified.call (S := increment.framed) (first n) ⟨n, .refl, 0⟩
  Free.Verified.bind (k := again n) (E := updated n) h fun _ _ post =>
    .request ⟨n + 1, post⟩ fun d done =>
      let r := d.2.value.2.trans (Identity.cong second done.1)
      .pure ⟨(unique d.2.split (idLeft _)).trans r, done⟩

def add (z : Nat) : Wand (fun _ => Nat) (request.Free (fun _ => Nat)) (some z, none, none) :=
  fun _ x => .pure (x + z)

def program (z n : Nat) := (twice n).under (comm (outer z n)) (add z)

def result (z n : Nat) (s : Store) (x : Nat) :=
  (s ≡ both z (n + 2)) × (x ≡ n + 2 + z) × Nat

def verified (z n : Nat) : Free.Verified increment.framed (result z n) (program z n) :=
  Free.Verified.under (A := increment) (D := updated n) (E := result z n)
    (k := add z) (valid n) (comm (outer z n)) fun j _ post =>
      .pure ⟨unique (Identity.transport (fun r => Sep (some z, none, none) r _) post.1 j)
        (comm (outer z _)), Identity.cong (fun x => x + z) post.2.1, post.2.2⟩

private def replace {n : Nat} {s : Option Nat} :
    {f : Option Nat} → Join (some n) f s → Join (some (n + 1)) f (some (n + 1))
  | none, _ => .refl
  | some _, h => h.elim

def provider : Container.Section (Container.sigma request.signature) := fun t =>
  let s := t.2
  let n := s.cmd.1
  let e := Identity.transport (fun r => Sep r s.frame t.1) s.cmd.2 s.split
  ⟨(t.1.1, some (n + 1), t.1.2.2),
    { received := second (n + 1), split := comm (e.1, replace e.2.1, e.2.2)
      value := ⟨n + 1, .refl⟩ }⟩

def providerOk (record : Nat → Nat → Nat) :
    Container.Evidence (Container.DepPoly.sigma increment.framed) provider :=
  fun _ h => (Identity.cong Nat.succ h.2.1, record h.2.2 h.1)

def execute (z n : Nat) := (program z n).run provider

def restored (z n : Nat) (record : Nat → Nat → Nat) :
    result z n (execute z n).1 (execute z n).2 :=
  (verified z n).run (providerOk record)

def receipts (z n : Nat) (record : Nat → Nat → Nat) :
    (restored z n record).2.2 ≡ record (record 0 n) (n + 1) := .refl

def noDuplicate {a b : Nat} {t : Store} (e : Sep (second a) (second b) t) : Empty :=
  Join.exclusive e.2.1

/-- An unindexed computation can return a different slot without issuing
any command. This cannot be the interpretation of a tree starting at zero. -/
def noJump (m : request.Free (fun _ => Nat) (second 0))
    (h : m.toFree ≡ .pure ⟨second 1, 0⟩) : Empty := by
  cases m with
  | pure _ => nomatch h.toEq
  | impure _ _ _ => nomatch h.toEq

/-- The abstract operation consumes the second cell and replies with a number.
Its contract requires both the updated cell and the corresponding number. -/
abbrev advance : Poly Store where
  Pre := slot
  Post _ _ _ := Nat

def plusTwo : Contract advance := fun _ =>
  { Pre := fun _ => Unit
    Post := fun c _ d => updated c.1 d.1 d.2 }

def lower : Impl advance request
  | _, ⟨n, .refl⟩ => twice n

def lowerOk : lower.Verified plusTwo increment.framed
  | ⟨_, n, .refl⟩, _ => valid n

def issue (z n : Nat) : advance.Issue (both z n) := ⟨⟨n, .refl⟩, outer z n⟩

def finish {P : Poly Store} (z n : Nat) (u : Store) (d : advance.Reply (issue z n) u) :
    P.Free (fun _ => Nat) u := .pure (d.value + z)

def enclosing (z n : Nat) : advance.Free (fun _ => Nat) (both z n) :=
  (Free.call (issue z n)).bind (finish z n)

def enclosingOk (z n : Nat) :
    Free.Verified plusTwo.framed (result z n) (enclosing z n) :=
  .request () fun d post =>
    .pure ⟨unique (Identity.transport (fun r => Sep (some z, none, none) r _) post.1 d.2.split)
      (comm (outer z _)), Identity.cong (fun x => x + z) post.2.1, post.2.2⟩

def lowered (z n : Nat) := (enclosing z n).subst lower.extend

def loweredResult (z n : Nat) (record : Nat → Nat → Nat) :
    result z n ((lowered z n).run provider).1 ((lowered z n).run provider).2 :=
  (Free.Verified.subst lowerOk.extend (enclosingOk z n)).run (providerOk record)

def loweredReceipts (z n : Nat) (record : Nat → Nat → Nat) :
    (loweredResult z n record).2.2 ≡ record (record 0 n) (n + 1) := .refl

/-- Computing the right reply while omitting the writes gives the wrong cell. -/
def skip : Impl advance request := fun _ c => .pure (c.1 + 2)

def skipObserved (z n : Nat) :
    ((enclosing z n).subst skip.extend).run provider ≡ ⟨both z n, n + 2 + z⟩ := .refl

def skipRejected (ok : skip.Verified plusTwo increment.framed) : Empty :=
  let e : second 0 ≡ second 2 := (ok ⟨second 0, 0, .refl⟩ ()).result.1
  nomatch e.toEq

/-- Require the sum and the untouched frame. The second cell is private. -/
def privateCell (z n : Nat) (s : Store) (x : Nat) :=
  (s.1 ≡ some z) × (s.2.2 ≡ none) × (x ≡ n + 2 + z)

/-- The original two calls establish the demand of this continuation. -/
def lowerPrivate (z n : Nat) :
    Free.Verified increment.framed
      (Free.demand increment.framed (privateCell z n) (finish z n))
      (lower.extend _ (issue z n)) :=
  let h := Free.Verified.subst lowerOk.extend (enclosingOk z n)
  Free.Verified.toDemand (finish z n) (m := lower.extend _ (issue z n))
    (Container.FreeDep.mapQ (Q' := fun x => privateCell z n x.1 x.2)
      (fun _ post => ⟨Identity.cong Prod.fst post.1,
        Identity.cong (fun s => s.2.2) post.1, post.2.1⟩) (lowered z n).toFree h)

/-- A pure reply also suffices for the same caller and observer. -/
def skipPrivate (z n : Nat) :
    Free.Verified increment.framed (privateCell z n) ((enclosing z n).subst skip.extend) :=
  Free.Verified.ofDemand (k := finish z n) (m := skip.extend _ (issue z n))
    (.pure (.pure ⟨.refl, .refl, .refl⟩))

/-- Publishing the cell makes the same replacement fail at this site. -/
def skipPublic (z n : Nat) (h : Free.Verified increment.framed
    (Free.demand increment.framed (result z n) (finish z n)) (skip.extend _ (issue z n))) :
    Empty :=
  let e : n ≡ n + 2 := Identity.someInject (Identity.cong (fun s => s.2.1) h.result.result.1)
  (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self n)) e.toEq).elim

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

namespace Tagged

/-- A split-sensitive admission holds at the original call. Adding a
frame changes the issue from (false, false) to (true, true). -/
private def restricted : one.Spec := fun _ =>
  { Pre := fun s => s.split.2 ≡ false
    Post := fun _ _ _ => Unit }

private def send : one.Free (fun _ => Unit) .here :=
  .impure (a := .here) (f := .here) () (false, false) fun _ _ => .pure ()

private def finish : Wand (fun _ => Unit) (one.Free (fun _ => Unit)) .here :=
  fun _ x => .pure x

/-- Both premises succeed in isolation, yet the framed computation has
no verification for this specification. -/
def blocked :
    let D := fun (_ : Point) (_ : Unit) => Unit
    Free.Verified restricted D send ×
      DWand.At Point.here (fun _ => Unit)
        (fun {b _} j x => D b x → Free.Verified restricted D (finish j x)) ×
      (Free.Verified restricted D
        (send.under (f := .here) (t := .here) (true, false) finish) → Empty) :=
  ⟨.request .refl (fun _ _ => .pure ()), fun _ _ h => .pure h, fun h =>
    let e : true ≡ false := h.parts.1
    nomatch e.toEq⟩

end Tagged

namespace Correlation

/-- Two commands distinguished by their tags, each returning a bit. -/
abbrev bits := Ordinary.trivial ⟨Bool, fun _ => Bool⟩

def caller : bits.Free (fun _ => Bool × Bool) .unit :=
  .impure (a := .unit) (f := .unit) false .unit fun _ x =>
    .impure (a := .unit) (f := .unit) true .unit fun _ y => .pure (x, y)

def answer (g : Bool → Bool) : Impl bits.expanded bits :=
  fun _ s => .pure { received := .unit, split := .unit, value := g s.cmd }

variable {T : bits.Spec} {g : Bool → Bool}

def equal (_ : PUnit) (xy : Bool × Bool) := xy.1 ≡ xy.2

abbrev agrees (T : bits.Spec) (g : Bool → Bool) :=
  Free.Verified T equal (caller.subst (answer g))

/-- Each admitted run of a pure implementation ends at its stated answer. -/
def sufficient (h : g false ≡ g true) : agrees T g :=
  Free.Verified.subst ((answer g).specDep T) (m := caller) (D := equal)
    (.request (.pure .unit) fun _ a => by
      cases a.down
      exact .request (.pure .unit) fun _ b => by
        cases b.down
        exact .pure h)

/-- The two paths through the implementation recover the joint requirement. -/
def necessary (h : agrees T g) : g false ≡ g true :=
  let w := Free.Verified.toSpec (answer g) (m := caller) (D := equal) h
  let k := w.parts.2 _ ⟨.refl⟩
  (k.parts.2 _ ⟨.refl⟩).result

/-- Pointwise verification admits mixing the choices once per command. -/
def mix {S : bits.Spec} (ok : (b : Bool) → (answer (fun _ => b)).Verified S T) :
    (answer id).Verified S T :=
  fun s h => ok s.2.cmd s h

/-- No fixed contract on individual issues characterizes this caller's requirement. -/
def noExact (S T : bits.Spec)
    (extract : (g : Bool → Bool) → agrees T g → (answer g).Verified S T)
    (plug : (g : Bool → Bool) → (answer g).Verified S T → agrees T g) : Empty :=
  let mixed := mix (T := T) (S := S) (fun b => extract (fun _ => b) (sufficient .refl))
  nomatch (necessary (plug id mixed)).toEq

/-- Choose the bit once for the whole implementation. Both commands must return it. -/
def sharedBit (b : Bool) : bits.Spec := fun _ =>
  { Pre := fun _ => Unit, Post := fun _ _ d => d.2.value ≡ b }

def extractShared (h : agrees T g) : (b : Bool) × (answer g).Verified (sharedBit b) T :=
  ⟨g false, fun s _ => .pure
    (show g s.2.cmd ≡ g false from
      match s.2.cmd with
      | false => .refl
      | true => (necessary h).symm)⟩

def plugShared (h : (b : Bool) × (answer g).Verified (sharedBit b) T) : agrees T g :=
  let w := fun b => h.2 ⟨.unit, {sent := .unit, frame := .unit, cmd := b, split := .unit}⟩ ()
  sufficient ((w false).result.trans (w true).result.symm)

def askTwice : bits.Free (fun _ => Bool × Bool) .unit :=
  .impure (a := .unit) (f := .unit) false .unit fun _ x =>
    .impure (a := .unit) (f := .unit) false .unit fun _ y => .pure (x, y)

def anyReply : bits.Spec := fun _ =>
  { Pre := fun _ => Unit, Post := fun _ _ _ => Unit }

def providerOk (p : Container.Section (Container.sigma bits.signature)) :
    Container.Evidence (Container.DepPoly.sigma anyReply) p := fun _ _ => ()

def witness : (p : Container.Section (Container.sigma bits.signature)) ×
    Container.Evidence (Container.DepPoly.sigma anyReply) p :=
  ⟨fun _ => ⟨.unit, {received := .unit, split := .unit, value := false}⟩, providerOk _⟩

/-- A section gives the same reply at both occurrences of the identical issue. -/
def everyRunOK (p : Container.Section (Container.sigma bits.signature)) :
    equal (askTwice.run p).1 (askTwice.run p).2 := .refl

/-- Verification must also cover the branch with two different replies. -/
def noVerification (h : Free.Verified anyReply equal askTwice) : Empty :=
  let k := h.parts.2 ⟨.unit, {received := .unit, split := .unit, value := false}⟩ ()
  let e : false ≡ true :=
    (k.parts.2 ⟨.unit, {received := .unit, split := .unit, value := true}⟩ ()).result
  nomatch e.toEq

end Correlation

namespace FrameAccess

abbrev Cell := Option Bool

def flip : Cell → Cell
  | none => none
  | some b => some (!b)

private def twice : (a : Cell) → flip (flip a) ≡ a
  | none | some false | some true => .refl

/-- The reply type enforces the update on the sent cell. -/
abbrev op (f : Cell → Cell) : Poly Cell where
  Pre _ := Unit
  Post a _ b := f a ≡ b

def contract (f : Cell → Cell) : Contract (op f) := fun _ =>
  { Pre := fun _ => Unit, Post := fun _ _ _ => Unit }

private def sendAll (t : Cell) : (op flip).Issue t :=
  { sent := t, frame := none, cmd := (), split := idRight t }

private def after {t u : Cell} (d : (op flip).Reply (sendAll t) u) : flip t ≡ u :=
  d.value.trans d.split

/-- An expanded implementation sends the whole input to both calls and
reconstructs the original split after the second flip. -/
def restore : Impl (op id).expanded (op flip) := fun t s =>
  (Free.call (sendAll t)).bind fun u d =>
    (Free.call (sendAll u)).bind fun v e =>
      let same : t ≡ v := ((twice t).symm.trans (Identity.cong flip (after d))).trans (after e)
      .pure { received := s.sent, value := .refl
              split := Identity.transport (Join s.frame s.sent) same (Join.comm s.split) }

def verified : restore.Verified (contract id).framed (contract flip).framed :=
  fun _ _ => .request () fun _ _ => .request () fun _ _ => .pure ()

private def deliver : {a f t : Cell} → Join a f t → (v : Cell) × Join f (flip a) v
  | none, f, _, _ => ⟨f, idRight f⟩
  | some b, none, _, _ => ⟨some (!b), .refl⟩
  | some _, some _, _, h => h.elim

def provider : Container.Section (Container.sigma (op flip).signature) := fun ⟨_, s⟩ =>
  let r := deliver s.split
  ⟨r.1, { received := flip s.sent, split := r.2, value := .refl }⟩

def providerOk : Container.Evidence (Container.DepPoly.sigma (contract flip).framed) provider :=
  fun _ _ => ()

/-- The caller sends nothing and retains its exclusive bit. -/
def caller := Free.call (P := op id) (t := some false)
  { sent := none, frame := some false, cmd := (), split := .refl }

def preservesFrame : Free.Verified (contract id).framed (fun u _ => some false ≡ u) caller :=
  .request () fun d _ => .pure
    (Identity.transport (fun r => Join (some false) r d.1) d.2.value.symm d.2.split)

def accepted : Free.Verified (contract flip).framed
    (fun u _ => some false ≡ u) (caller.subst restore) :=
  Free.Verified.subst verified preservesFrame

def finalState : some false ≡ ((caller.subst restore).run provider).1 :=
  accepted.run providerOk

/-- Record the sent cell, retained frame and resulting total at each target call. -/
def trace {X : Cell → Type} : {t : Cell} → (op flip).Free X t → List (Cell × Cell × Cell)
  | _, .pure _ => []
  | t, .impure (a := a) (f := f) cmd σ k =>
    let d := provider ⟨t, cmd, σ⟩
    (a, f, d.1) :: trace (k d.2.split d.2.value)

def intermediateState : trace (caller.subst restore) ≡
    [(some false, none, some true), (some true, none, some false)] := .refl

def untouched : Impl (op id) (op flip) := fun _ _ => .pure .refl

def localOk : untouched.Verified (contract id) (contract flip).framed :=
  fun _ _ => .pure ()

def localFinalState : some false ≡ ((caller.subst untouched.extend).run provider).1 :=
  (Free.Verified.subst localOk.extend preservesFrame).run providerOk

def noAccess : trace (caller.subst untouched.extend) ≡ [] := .refl

end FrameAccess

/-! Can ordinary free computations express both indexed extractions? -/
namespace Extraction

universe s p s' p' u v w z i j

section
open Container
variable {C : Container.{s,p}} {D : Container.{s',p'}} {X : Type u} {Y : Type v}
  {S : DepPoly.{s,p,w,z} C} {T : DepPoly.{s',p',w,z} D}
  {E : Y → Type i} {A : X → Type j}

private def demand (k : X → Container.Free C Y) :
    {a : Container.Free C X} → FreeDep S E (a.bind k) → FreeDep S (fun x => FreeDep S E (k x)) a
  | .pure _, h => .pure h
  | .request _ f, h => .request h.parts.1 fun d post => demand k (a := f d) (h.parts.2 d post)

private def spec (f : Container.Impl C D) :
    {a : Container.Free C X} → FreeDep T A (a.subst f) → FreeDep (f.spec T) A a
  | .pure _, h => .pure h.result
  | .request s k, h =>
    let w := demand (fun d => (k d).subst f) (a := f s) h
    .request (FreeDep.admit (f s) w) fun d path =>
      spec f (a := k d) (FreeDep.resume (f s) w path)
end

universe r b c b' c'
variable {R : Type r} [PRSA R] {P : Poly.{r,c,b} R} {Q : Poly.{r,c',b'} R}
  {X : R → Type u} {Y : R → Type v} {t : R} {m : P.Free X t}
  {S : Spec.{r,c,b,w,z} P} {T : Spec.{r,c',b',w,z} Q}
  {E : (u : R) → Y u → Type i} {A : (u : R) → X u → Type j}

def recoverDemand (k : (u : R) → X u → P.Free Y u) (h : Free.Verified S E (m.bind k)) :
    Free.Verified S (Free.demand S E k) m :=
  demand (fun x : Sigma X => (k x.1 x.2).toFree)
    (a := m.toFree) (h.reindex (Free.toFreeBind k m).symm)

def recoverSpec (f : Impl P.expanded Q) (h : Free.Verified T A (m.subst f)) :
    Free.Verified (f.spec T) A m :=
  spec f.toImpl (a := m.toFree) (h.reindex (Free.toFreeSubst f m).symm)

end Extraction

namespace Correlation

/-- Both occurrences have permission even under independent replies. -/
def admitted : Free.Verified anyReply (fun _ _ => Unit) askTwice :=
  .request () fun _ _ => .request () fun _ _ => .pure ()

/-- An admitted provider can distinguish the two different commands in caller. -/
def echo : Container.Section (Container.sigma bits.signature) := fun s =>
  ⟨.unit, {received := .unit, split := .unit, value := s.2.cmd}⟩

def distinguishes :
    Container.Evidence (Container.DepPoly.sigma anyReply) echo ×
    (equal (caller.run echo).1 (caller.run echo).2 → Empty) :=
  ⟨providerOk echo, fun h => nomatch (show false ≡ true from h).toEq⟩

end Correlation

namespace Retain

universe r c b x y p q v w
variable {R : Type r} [PRSA R] {P : Poly.{r,c,b} R}
  {X : R → Type x} {Y : R → Type y} {f : R}
  {D : (u : R) → X u → Type v} {E : (u : R) → Y u → Type w}

/-- The protected resource must remain inside the retained side of every issue. -/
def keeps (f : R) (S : Spec.{r,c,b,p,q} P) : P.Spec := fun t =>
  { Pre := fun s => (S t).Pre s × ((localPart : R) × Sep localPart f s.frame)
    Post := fun s h d => (S t).Post s h.1 d }

variable {S : Spec.{r,c,b,p,q} P} {t : R} {s : P.Issue t}

/-- At issue, the command's resources combine separately with the protected part. -/
def apart (h : (keeps f S t).Pre s) : (u : R) × Sep s.sent f u :=
  let j := assocLeft s.split (comm h.2.2)
  ⟨_, j.2.1⟩

/-- At each return, the reply split carries the same protected part. -/
def resume (h : (keeps f S t).Pre s) {u : R} (d : P.Reply s u) :
    (a : R) × Sep f a u :=
  let j := assoc (comm h.2.2) d.split
  ⟨_, j.2.1⟩

/-- Internal bind carries the exact resource through every request. -/
def under {A : Contract.{r,c,b,p,q} P} :
    {a t : R} → {m : P.Free X a} → Free.Verified A.framed D m →
    (σ : Sep f a t) → {k : Wand X (P.Free Y) f} →
    DWand.At f X (fun j x => D _ x → Free.Verified (keeps f A.framed) E (k j x)) →
    Free.Verified (keeps f A.framed) E (m.under σ k)
  | _, _, .pure x, h, σ, _, ok => ok σ x h.result
  | _, _, .impure _ e next, h, σ, k, ok =>
    let issue := assoc e (comm σ)
    .request ⟨h.parts.1, _, issue.2.2⟩ fun d post =>
      let resume := assoc (comm issue.2.2) d.2.split
      under (A := A) (m := next resume.2.2 d.2.value) (k := k)
        (h.parts.2 ⟨_, resume.2.2, d.2.value⟩ post) resume.2.1 ok

universe c' b' p' q'
variable {Q : Poly.{r,c',b'} R}

/-- At return the frame is retained by the split in the source reply itself. -/
def extend {A : Contract.{r,c,b,p,q} P} {B : Contract.{r,c',b',p',q'} Q}
    {g : Impl P Q} (ok : g.Verified A B.framed)
    (t : R) (s : P.Issue t) (h : (A.framed t).Pre s) :
    Free.Verified (keeps s.frame B.framed)
      (fun u d => (A.framed t).Post s h ⟨u, d⟩) (g.extend t s) := by
  have mOk : Free.Verified B.framed
      (fun u y => (A s.sent).Post s.cmd h ⟨u, y⟩) (g s.sent s.cmd) := ok ⟨s.sent, s.cmd⟩ h
  unfold Impl.extend
  generalize g s.sent s.cmd = m at mOk ⊢
  cases m with
  | pure x => exact .pure mOk.result
  | impure cmd e next =>
    let issue := assoc e s.split
    refine .request ⟨mOk.parts.1, _, issue.2.2⟩ fun d post => ?_
    let resume := assoc (comm issue.2.2) d.2.split
    exact under (A := B) (m := next resume.2.2 d.2.value)
      (D := fun u y => (A s.sent).Post s.cmd h ⟨u, y⟩)
      (Y := P.Reply s) (E := fun u d => (A.framed t).Post s h ⟨u, d⟩)
      (k := fun j y => .pure ⟨j, y⟩)
      (mOk.parts.2 ⟨_, resume.2.2, d.2.value⟩ post) resume.2.1
      (fun _ _ w => .pure w)

/-- Keeping the whole frame also keeps any of its parts. -/
def part {a outer : R} (σ : Sep a f outer) (S : Spec.{r,c,b,p,q} P) :
    (Container.DepPoly.sigma (keeps outer S)).Map (Container.DepPoly.sigma (keeps f S)) :=
  fun _ h =>
    let j := assocLeft h.2.2 σ
    ⟨⟨h.1, _, j.2.2⟩, fun _ post => post⟩

/-- The retained part survives lowering by an extended local implementation. -/
def lower (f : R) {A : Contract.{r,c,b,p,q} P} {B : Contract.{r,c',b',p',q'} Q}
    {g : Impl P Q} (ok : g.Verified A B.framed) :
    g.extend.Verified (keeps f A.framed) (keeps f B.framed) :=
  fun s h => Container.FreeDep.mapSpec (part h.2.2 B.framed) _
    (extend ok s.1 s.2 h.1)

end Retain

namespace Reuse
open Cells

/-- The two increments carry the first slot, at each request and at return. -/
def retains (z n : Nat) :
    Free.Verified (Retain.keeps (some z, none, none) increment.framed)
      (result z n) (program z n) :=
  Retain.under (A := increment) (D := updated n) (E := result z n)
    (k := add z) (valid n) (comm (outer z n)) fun j _ post =>
      .pure ⟨unique (Identity.transport (fun r => Sep (some z, none, none) r _) post.1 j)
        (comm (outer z _)), Identity.cong (fun x => x + z) post.2.1, post.2.2⟩

def enclosingRetains (z n : Nat) :
    Free.Verified (Retain.keeps (some z, none, none) plusTwo.framed)
      (result z n) (enclosing z n) :=
  .request ⟨(), _, idLeft _⟩ fun d h => .pure (((enclosingOk z n).parts.2 d h).result)

def lowerRetains (z n : Nat) :
    Free.Verified (Retain.keeps (some z, none, none) increment.framed)
      (result z n) (lowered z n) :=
  Free.Verified.subst (Retain.lower _ lowerOk) (enclosingRetains z n)

/-- The stronger precondition leaves both increments' receipts intact. -/
def retainedReceipts (z n : Nat) (record : Nat → Nat → Nat) :
    ((lowerRetains z n).run (p := provider)
      (fun s h => providerOk record s h.1)).2.2 ≡ record (record 0 n) (n + 1) := .refl

end Reuse

namespace FrameAccess

def retainsIdentity :
    Free.Verified (Retain.keeps (some false) (contract flip).framed)
      (fun u _ => some false ≡ u) (caller.subst untouched.extend) :=
  .pure .refl

def noToggle (h : Free.Verified (Retain.keeps (some false) (contract flip).framed)
    (fun u _ => some false ≡ u) (caller.subst restore)) : Empty :=
  nomatch (Join.empty h.parts.1.2.2).2.toEq

/-- The response reports exactly the sent cell and returns the same resource. -/
abbrev peek : Poly Cell where
  Pre _ := Unit
  Post a _ b := (seen : Cell) × (seen ≡ a) × (a ≡ b)

def peekSpec : Contract peek := fun _ =>
  { Pre := fun _ => Unit, Post := fun _ _ _ => Unit }

/-- Observe the caller's cell, discard its value, and reconstruct the original split. -/
def inspect : Impl (op id).expanded peek := fun t s =>
  .impure (a := t) (f := none) () (idRight t) fun j y =>
    .pure { received := s.sent, value := .refl
            split := Identity.transport (Join s.frame s.sent) (y.2.2.trans j) (comm s.split) }

def inspectOk : inspect.Verified (contract id).framed peekSpec.framed :=
  fun _ _ => .request () fun _ _ => .pure ()

def unchanged : Free.Verified peekSpec.framed
    (fun u _ => some false ≡ u) (caller.subst inspect) :=
  Free.Verified.subst inspectOk preservesFrame

def peekProvider : Container.Section (Container.sigma peek.signature) := fun s =>
  ⟨s.1, { received := s.2.sent, split := comm s.2.split, value := ⟨s.2.sent, .refl, .refl⟩ }⟩

def peekFinal : some false ≡ ((caller.subst inspect).run peekProvider).1 :=
  unchanged.run (p := peekProvider) (fun _ _ => ())

def rejectRead (h : Free.Verified (Retain.keeps (some false) peekSpec.framed)
    (fun u _ => some false ≡ u) (caller.subst inspect)) : Empty :=
  nomatch (Join.empty h.parts.1.2.2).2.toEq

end FrameAccess

namespace ReplyLocality
open Cells

universe r c b

/-- The returned resource and answer can be computed from the sent part alone. -/
def LocalReply {R : Type r} [PRSA R] {P : Poly.{r,c,b} R}
    (p : Container.Section (Container.sigma P.signature)) :=
  (answer : Container.Section (Container.sigma P.atIndex)) ×
    ((t : R) → (s : P.Issue t) →
      let d := p ⟨t, s⟩
      (⟨d.2.received, d.2.value⟩ : (u : R) × P.Resp s.cmd u) ≡ answer ⟨s.sent, s.cmd⟩)

def increments : LocalReply (P := Reuse.request) Reuse.provider :=
  ⟨fun a => ⟨second (a.2.1 + 1), a.2.1 + 1, .refl⟩, fun _ _ => .refl⟩

private def permissive : Contract (call vacant) := fun _ =>
  { Pre _ := Unit, Post _ _ _ := Unit }

/-- Nothing is sent, yet the answer gives the first retained word. -/
def peek : Container.Section (Container.sigma (call vacant).signature) := fun a =>
  ⟨_, comm a.2.split, a.2.frame.1.getD 0, a.2.cmd.2⟩

def accepted : Container.Evidence (Container.DepPoly.sigma permissive.framed) peek :=
  fun _ _ => ()

private def ask (z : Nat) : (call vacant).Issue (some z, none, none) :=
  { sent := vacant, frame := (some z, none, none), cmd := ⟨0, .refl⟩,
    split := (.refl, .refl, .refl) }

def retained (z : Nat) :
    Free.Verified (Retain.keeps (some z, none, none) permissive.framed)
      (fun _ _ => Unit) (Free.call (ask z)) :=
  .request ⟨(), vacant, .refl, .refl, .refl⟩ fun _ _ => .pure ()

def reveals (z : Nat) : ((Free.call (ask z)).run peek).2.value.1 ≡ z := .refl

def notLocal (h : LocalReply (P := call vacant) peek) : Empty :=
  let same := (h.2 _ (ask 0)).trans (h.2 _ (ask 1)).symm
  let bad : 0 ≡ (1 : Nat) := Identity.cong (fun d => d.2.1) same
  nomatch bad.toEq

end ReplyLocality

end PreludeTests.ResourceLens
