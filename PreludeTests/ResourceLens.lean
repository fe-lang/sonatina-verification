import Prelude

/-! Checks for translation across a retained caller frame. -/

set_option autoImplicit false
set_option genInjectivity false

namespace PreludeTests.ResourceLens

open Prelude PRSA PRSA.Poly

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
theorem agrees {X : Type x} (f : Container.Hom C D) (a : C.Ext X) :
    (adapter.{r} f).extend.apply (pack a) = pack (f.apply a) := rfl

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
  invTo _ := rfl
  toInv _ := rfl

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
  Pre r := Subtype (fun _ : Nat => r = own)
  Post _ _ r := Subtype (fun _ : Nat => r = own)

def spec (own : Store) (op : Nat → Nat) : Contract (call own) := fun _ =>
  { Pre := fun c => { n : Nat // c.1 = n }
    Post := fun _ h d => PLift (d.2.1 = op h.1) }

theorem unique {a b c d : Store} (e : Sep a b c) (j : Sep a b d) : c = d :=
  Prod.ext (Join.det e.1 j.1)
    (Prod.ext (Join.det e.2.1 j.2.1) (Join.det e.2.2 j.2.2))

variable {req held all : Store}

/-- Keep held while invoking the callee on req. Recover ownership of all
from the actual split supplied on return. -/
def wrap (e : Sep req held all) (k : Nat → Nat) : Local (call all) (call req) :=
  Local.mk fun c =>
    { px := ⟨c.1, rfl⟩
      sep := Eq.rec (motive := fun s _ => Sep req held s) e c.2.symm
      qx := fun {_ u} j y =>
        ⟨k y.1, unique (Eq.rec (motive := fun r _ => Sep held r u) j y.2) (comm e)⟩ }

def wrapOk (e : Sep req held all) (k op : Nat → Nat) :
    (wrap e k).Verified (spec all (k ∘ op)) (spec req op) :=
  fun _ _ h => ⟨h, fun _ post => ⟨congrArg k post.down⟩⟩

def outer (a b : Nat) : Sep (second b) (some a, none, none) (both a b) :=
  (⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩)

def inner (b : Nat) : Sep vacant (second b) (second b) := (⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩)

def caller (a b z n : Nat) : (call (both a b)).Step (fun _ => Nat) (total a b z) :=
  { left := both a b, right := (none, none, some z)
    px := ⟨n, rfl⟩, sep := (⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩), qx := fun _ y => y.1 + z }

def echo (t : Store) : Container.Section ((call vacant).signature t) :=
  fun s => ⟨_, comm s.split, s.cmd⟩

def echoOk (t : Store) : Container.Evidence ((spec vacant id).framed t) (echo t) :=
  fun _ h => ⟨h.2⟩

def scale (a : Nat) (x : Nat) := x * a
def shift (b : Nat) (x : Nat) := x + b

def pipeline (a b : Nat) :=
  (wrap (outer a b) (scale a)).extend.trans (wrap (inner b) (shift b)).extend

def execute (a b z n : Nat) :=
  run ((pipeline a b).apply (caller a b z n)) (echo _)

/-- Test both decoders, the order of the operations and the outer capture. -/
theorem returns (a b z n : Nat) : execute a b z n = ⟨total a b z, (n + b) * a + z⟩ := rfl

theorem fusedReturns (a b z n : Nat) :
    run (((wrap (outer a b) (scale a)).fuse (wrap (inner b) (shift b))).extend.apply
      (caller a b z n)) (echo _) = execute a b z n := rfl

/-- Derive the same result from the caller and the two contracts. -/
theorem verified (a b z n : Nat) :
    (execute a b z n).2 = (n + b) * a + z :=
  let specA := spec (both a b) (scale a ∘ (shift b ∘ id))
  let w : Check specA.framed (fun _ v => PLift (v = (n + b) * a + z)) (caller a b z n) :=
    ⟨⟨n, rfl⟩, fun _ h => ⟨congrArg (fun x => x + z) h.down⟩⟩
  let f := wrapOk (outer a b) (scale a) (shift b ∘ id)
  let g := wrapOk (inner b) (shift b) id
  (((f.extend.trans g.extend).check w).run (echoOk _)).down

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
  Eqv _ _ := True
  eqvRefl _ := trivial
  eqvSymm _ := trivial
  eqvTrans _ _ := trivial
  Sep _ _ _ := Bool × Bool
  unit := .here
  idLeft _ := (false, false)
  idLeftInv _ := trivial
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
    Post := fun c _ d => PLift (d.2 = c) }

def valid : pass.Verified spec spec :=
  fun _ _ _ => ⟨(), fun _ _ => ⟨rfl⟩⟩

def observe : one.Step (fun _ => Bool) .here :=
  { left := .here, right := .here, px := (), sep := (false, false), qx := fun split _ => split.2 }

def answer : Container.Section (one.signature .here) :=
  fun _ => ⟨.here, { received := .here, split := (true, false), value := () }⟩

def staged := pass.extend.trans pass.extend
def fused := (pass.fuse pass).extend

def stagedOk : staged.Lift spec.framed spec.framed := valid.extend.trans valid.extend
def fusedOk : fused.Lift spec.framed spec.framed := (valid.fuse valid).extend

theorem sameIssue : staged.send ⟨observe.px, observe.sep⟩ =
    fused.send ⟨observe.px, observe.sep⟩ := rfl

theorem twoRotations : (run (staged.apply observe) answer).2 = false := rfl
theorem oneRotation : (run (fused.apply observe) answer).2 = true := rfl

/-- A continuation can distinguish these translations even with a constant provider. -/
theorem distinguishes (h : (run (staged.apply observe) answer).2 =
    (run (fused.apply observe) answer).2) : False := by
  have bad : false = true := twoRotations.symm.trans (h.trans oneRotation)
  cases bad

theorem noAgreement (h : Container.Hom.Agreement (staged.hom .here) (fused.hom .here)) : False :=
  distinguishes (congrArg Sigma.snd
    (Lens.runAgreement (l := staged) (m := fused) observe (h _) answer))

/-! A change of presentation can absorb the extra rotation at the boundary. -/

open Lens

def change : Lens one one :=
  fun _ s => ⟨{ s with split := flip s.split }, fun _ d => { d with split := flip d.split }⟩

theorem twice : (change.trans change).Agrees (Lens.id one) :=
  fun t s => by
    cases s with
    | mk cmd pair =>
      rcases pair with ⟨a, b⟩
      cases a <;> cases b <;>
        refine ⟨rfl, ?_⟩ <;>
        intro d <;>
        rcases d with ⟨u, ⟨⟨x, y⟩, value⟩⟩ <;>
        cases x <;> cases y <;> rfl

def rename : Rename one one := ⟨change, change, twice, twice⟩

theorem comparison : Square staged fused (Lens.id one) change :=
  fun t s => by
    cases s with
    | mk cmd pair =>
      rcases pair with ⟨a, b⟩
      cases a <;> cases b <;>
        refine ⟨rfl, ?_⟩ <;>
        intro d <;>
        rcases d with ⟨u, ⟨⟨x, y⟩, value⟩⟩ <;>
        cases x <;> cases y <;> rfl

theorem withChangedProvider :
    run (staged.apply observe) ((change.hom .here).run answer) =
      run (fused.apply observe) answer :=
  Square.run (l := staged) (m := fused) (u := Lens.id one) (v := change)
    comparison observe answer

/-! An admission can require a particular first bit of the resumption.
The final Bool is proof-relevant data in the provider's presentation. -/

def marked : one.Spec := fun _ =>
  { Pre := fun _ => Bool
    Post := fun _ h d => PLift (if h then d.2.split.1 = true else True) × Bool }

def changed : change.Lift marked marked :=
  fun _ _ h => ⟨h, fun _ v => (v.1, !v.2)⟩

theorem roundTrip : Lift.Above twice (changed.trans changed) (.id marked) :=
  fun t s h => by
    rcases s with ⟨cmd, ⟨a, b⟩⟩
    cases a <;> cases b <;>
      refine ⟨rfl, ?_⟩ <;>
      intro d post <;>
      rcases d with ⟨u, ⟨⟨x, y⟩, value⟩⟩ <;>
      rcases post with ⟨w, bit⟩ <;>
      cases x <;> cases y <;> cases bit <;> rfl

def lifted : rename.Verified marked marked :=
  ⟨changed, changed, roundTrip, roundTrip⟩

def markStaged : staged.Lift marked marked :=
  fun _ _ h => ⟨h, fun _ w => w⟩

def markFused : fused.Lift marked marked :=
  fun _ _ h => ⟨h, fun _ w => (w.1, !w.2)⟩

theorem overComparison : Square.Verified comparison markStaged markFused (.id marked) changed :=
  fun t s h => by
    rcases s with ⟨cmd, ⟨a, b⟩⟩
    cases a <;> cases b <;>
      refine ⟨rfl, ?_⟩ <;>
      intro d post <;>
      rcases d with ⟨u, ⟨⟨x, y⟩, value⟩⟩ <;>
      cases x <;> cases y <;> rfl

def derived : fused.Lift marked marked :=
  (Rename.Verified.refl marked).reindex (m := fused) lifted comparison markStaged

def answerOk : Container.Evidence (marked .here) answer :=
  fun _ h => match h with
    | false => ⟨⟨trivial⟩, false⟩
    | true => ⟨⟨rfl⟩, false⟩

def callerProof : Check marked (fun _ _ => Bool) observe :=
  ⟨true, fun _ post => post.2⟩

theorem observed : (⟨.here, true, true⟩ : (_ : Point) × (_ : Bool) × Bool) =
    ⟨(run (fused.apply observe) answer).1, (run (fused.apply observe) answer).2,
      (derived.check callerProof).run answerOk⟩ := rfl

theorem verifiedRun :
    (⟨(run (staged.apply observe) ((change.hom .here).run answer)).1,
      (run (staged.apply observe) ((change.hom .here).run answer)).2,
      (markStaged.check callerProof).run (changed.provider answerOk)⟩ :
      (_ : Point) × (_ : Bool) × Bool) =
    ⟨(run (fused.apply observe) answer).1, (run (fused.apply observe) answer).2,
      (markFused.check callerProof).run answerOk⟩ :=
  Lift.Above.run overComparison answerOk callerProof

/-- The same underlying lens admits another lift that omits the change of
evidence. The commuting square of polynomial maps cannot rule this out. -/
def unchanged : fused.Lift marked marked :=
  fun _ _ h => ⟨h, fun _ w => w⟩

theorem missingChange (k : Square.Verified comparison markStaged unchanged (.id marked) changed) :
    False := by
  have h := Lift.Above.run k answerOk callerProof
  have bad : true = false := congrArg (fun z => z.2.2) h
  cases bad

end Tagged

/-- Read a receipt from either end of a transport of dependent evidence. -/
private theorem project {X : Type} {D : X → Type} (π : (x : X) → D x → Nat)
    {x y : X} (e : x = y) {hx : D x} {hy : D y} (eq : Eq.rec (motive := fun z _ => D z) hx e = hy) :
    π x hx = π y hy := by
  cases e
  exact congrArg (π _) eq

namespace Reuse
open Cells

/-- Sending the second slot exposes its current value. A reply can
return that slot with a different value. -/
abbrev slot (s : Store) := { n : Nat // s = second n }

abbrev request : Poly Store where
  Pre := slot
  Post _ _ := slot

/-- Each admission records the expected value and a receipt from
earlier calls. The next receipt is evidence, invisible to the program. -/
def increment : Contract request := fun _ =>
  { Pre := fun c => (n : Nat) × PLift (c.1 = n) × Nat
    Post := fun _ h d => PLift (d.2.1 = h.1 + 1) × Nat }

def first (n : Nat) : request.Issue (second n) :=
  ⟨⟨n, rfl⟩, comm (inner n)⟩

def again (n : Nat) (u : Store) (d : request.Reply (first n) u) :
    request.Free (fun _ => Nat) u :=
  .impure d.value (comm d.split) fun _ y => .pure y.1

def twice (n : Nat) : request.Free (fun _ => Nat) (second n) :=
  (Free.call (first n)).bind (again n)

def updated (n : Nat) (s : Store) (x : Nat) :=
  PLift (s = second (n + 2)) × PLift (x = n + 2) × Nat

/-- The first reply supplies the next issue's split, command and admission. -/
private def againOk (n : Nat) (u : Store) (d : request.Reply (first n) u)
    (post : PLift (d.value.1 = n + 1) × Nat) :
    Free.Verified increment.framed (updated n) (again n u d) :=
  .request ⟨n + 1, post⟩ fun r done =>
    let e := r.2.value.2.trans (congrArg second done.1.down)
    .pure ⟨⟨(unique r.2.split (idLeft _)).trans e⟩, done⟩

def valid (n : Nat) : Free.Verified increment.framed (updated n) (twice n) :=
  .request ⟨n, ⟨rfl⟩, 0⟩ fun d => againOk n d.1 d.2

/-- Sequencing the proofs computes the displayed two requests by reduction. -/
theorem byBind (n : Nat) :
    let h := Free.Verified.call (S := increment.framed) (first n) ⟨n, ⟨rfl⟩, 0⟩
    valid n = Free.Verified.bind (k := again n) (E := updated n) h (againOk n) := rfl

def add (z : Nat) : Wand (fun _ => Nat) (request.Free (fun _ => Nat)) (some z, none, none) :=
  fun _ x => .pure (x + z)

def program (z n : Nat) := (twice n).under (comm (outer z n)) (add z)

def result (z n : Nat) (s : Store) (x : Nat) :=
  PLift (s = both z (n + 2)) × PLift (x = n + 2 + z) × Nat

def verified (z n : Nat) : Free.Verified increment.framed (result z n) (program z n) :=
  Free.Verified.under (A := increment) (D := updated n) (E := result z n)
    (k := add z) (valid n) (comm (outer z n)) fun j _ post =>
      .pure ⟨⟨unique (Eq.rec (motive := fun r _ => Sep (some z, none, none) r _) j post.1.down)
        (comm (outer z _))⟩, ⟨congrArg (fun x => x + z) post.2.1.down⟩, post.2.2⟩

private def replace {n : Nat} {s : Option Nat} :
    {f : Option Nat} → Join (some n) f s → Join (some (n + 1)) f (some (n + 1))
  | none, _ => ⟨⟨rfl⟩⟩
  | some _, h => h.elim

def provider : Container.Section (Container.sigma request.signature) := fun t =>
  let s := t.2
  let n := s.cmd.1
  let e := Eq.rec (motive := fun r _ => Sep r s.frame t.1) s.split s.cmd.2
  ⟨(t.1.1, some (n + 1), t.1.2.2),
    { received := second (n + 1), split := comm (e.1, replace e.2.1, e.2.2)
      value := ⟨n + 1, rfl⟩ }⟩

def providerOk (record : Nat → Nat → Nat) :
    Container.Evidence (Container.DepPoly.sigma increment.framed) provider :=
  fun _ h => (⟨congrArg Nat.succ h.2.1.down⟩, record h.2.2 h.1)

def execute (z n : Nat) := (program z n).run provider

def restored (z n : Nat) (record : Nat → Nat → Nat) :
    result z n (execute z n).1 (execute z n).2 :=
  (verified z n).run (providerOk record)

theorem receipts (z n : Nat) (record : Nat → Nat → Nat) :
    (restored z n record).2.2 = record (record 0 n) (n + 1) := rfl

def noDuplicate {a b : Nat} {t : Store} (e : Sep (second a) (second b) t) : Empty :=
  Join.exclusive e.2.1

/-- An unindexed computation can return a different slot without issuing
any command. This cannot be the interpretation of a tree starting at zero. -/
theorem noJump (m : request.Free (fun _ => Nat) (second 0))
    (h : m.toFree = .pure ⟨second 1, 0⟩) : False := by
  cases m with
  | pure _ => nomatch h
  | impure _ _ _ => nomatch h

/-- The abstract operation consumes the second cell and replies with a number.
Its contract requires both the updated cell and the corresponding number. -/
abbrev advance : Poly Store where
  Pre := slot
  Post _ _ _ := Nat

def plusTwo : Contract advance := fun _ =>
  { Pre := fun _ => Unit
    Post := fun c _ d => updated c.1 d.1 d.2 }

def lower : Impl advance request
  | _, ⟨n, rfl⟩ => twice n

def lowerOk : lower.Verified plusTwo increment.framed
  | ⟨_, n, rfl⟩, _ => valid n

def issue (z n : Nat) : advance.Issue (both z n) := ⟨⟨n, rfl⟩, outer z n⟩

def finish {P : Poly Store} (z n : Nat) (u : Store) (d : advance.Reply (issue z n) u) :
    P.Free (fun _ => Nat) u := .pure (d.value + z)

def enclosing (z n : Nat) : advance.Free (fun _ => Nat) (both z n) :=
  (Free.call (issue z n)).bind (finish z n)

def enclosingOk (z n : Nat) :
    Free.Verified plusTwo.framed (result z n) (enclosing z n) :=
  .request () fun d post =>
    .pure ⟨⟨unique (Eq.rec (motive := fun r _ => Sep (some z, none, none) r _) d.2.split post.1.down)
      (comm (outer z _))⟩, ⟨congrArg (fun x => x + z) post.2.1.down⟩, post.2.2⟩

def lowered (z n : Nat) := (enclosing z n).subst lower.extend

def loweredResult (z n : Nat) (record : Nat → Nat → Nat) :
    result z n ((lowered z n).run provider).1 ((lowered z n).run provider).2 :=
  (Free.Verified.subst lowerOk.extend (enclosingOk z n)).run (providerOk record)

private def receipt {z n x : Nat} {s : Store} (post : result z n s x) := post.2.2

private theorem receiptSubst (z n : Nat) {S : advance.Spec} {T : request.Spec}
    (ok : lower.extend.Verified S T) (good : Container.Evidence (Container.DepPoly.sigma T) provider)
    (h : Free.Verified S (result z n) (enclosing z n)) :
    receipt ((Free.Verified.subst ok h).run good) = (h.run (Container.ImplDep.run ok good)).2.2 :=
  project (D := fun x : Sigma (fun _ : Store => Nat) => result z n x.1 x.2)
    (fun _ d => d.2.2) (Free.runSubst lower.extend provider (enclosing z n))
    (Free.Verified.runSubst ok good h)

theorem loweredReceipts (z n : Nat) (record : Nat → Nat → Nat) :
    receipt (loweredResult z n record) = record (record 0 n) (n + 1) :=
  receiptSubst z n lowerOk.extend (providerOk record) (enclosingOk z n)

/-- Computing the right reply while omitting the writes gives the wrong cell. -/
def skip : Impl advance request := fun _ c => .pure (c.1 + 2)

theorem skipObserved (z n : Nat) :
    ((enclosing z n).subst skip.extend).run provider = ⟨both z n, n + 2 + z⟩ := rfl

theorem skipRejected (ok : skip.Verified plusTwo increment.framed) : False :=
  let e : second 0 = second 2 := (ok ⟨second 0, 0, rfl⟩ ()).result.1.down
  nomatch e

/-- Require the sum and the untouched frame. The second cell is private. -/
def privateCell (z n : Nat) (s : Store) (x : Nat) :=
  PLift (s.1 = some z) × PLift (s.2.2 = none) × PLift (x = n + 2 + z)

/-- The original two calls establish the demand of this continuation. -/
def lowerPrivate (z n : Nat) :
    Free.Verified increment.framed
      (Free.demand increment.framed (privateCell z n) (finish z n))
      (lower.extend _ (issue z n)) :=
  let h := Free.Verified.subst lowerOk.extend (enclosingOk z n)
  Free.Verified.toDemand (finish z n) (m := lower.extend _ (issue z n))
    (Container.FreeDep.mapQ (Q' := fun x => privateCell z n x.1 x.2)
      (fun _ post => ⟨⟨congrArg Prod.fst post.1.down⟩,
        ⟨congrArg (fun s => s.2.2) post.1.down⟩, post.2.1⟩) (lowered z n).toFree h)

/-- A pure reply also suffices for the same caller and observer. -/
def skipPrivate (z n : Nat) :
    Free.Verified increment.framed (privateCell z n) ((enclosing z n).subst skip.extend) :=
  Free.Verified.ofDemand (k := finish z n) (m := skip.extend _ (issue z n))
    (.pure (.pure ⟨⟨rfl⟩, ⟨rfl⟩, ⟨rfl⟩⟩))

/-- Publishing the cell makes the same replacement fail at this site. -/
theorem skipPublic (z n : Nat) (h : Free.Verified increment.framed
    (Free.demand increment.framed (result z n) (finish z n)) (skip.extend _ (issue z n))) :
    False :=
  let e : n = n + 2 := Option.some.inj (congrArg (fun s => s.2.1) h.result.result.1.down)
  Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_succ_self n)) e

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
  { Pre := fun s => PLift (s.split.2 = false)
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
      PLift (Free.Verified restricted D
        (send.under (f := .here) (t := .here) (true, false) finish) → False) :=
  ⟨.request ⟨rfl⟩ (fun _ _ => .pure ()), fun _ _ h => .pure h, ⟨fun h =>
    let e : true = false := h.parts.1.down
    nomatch e⟩⟩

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

def equal (_ : PUnit) (xy : Bool × Bool) := PLift (xy.1 = xy.2)

abbrev agrees (T : bits.Spec) (g : Bool → Bool) :=
  Free.Verified T equal (caller.subst (answer g))

/-- Each admitted run of a pure implementation ends at its stated answer. -/
def sufficient (h : g false = g true) : agrees T g :=
  Free.Verified.subst ((answer g).specDep T) (m := caller) (D := equal)
    (.request (.pure .unit) fun _ a => by
      cases a.down.down
      exact .request (.pure .unit) fun _ b => by
        cases b.down.down
        exact .pure ⟨h⟩)

/-- The two paths through the implementation recover the joint requirement. -/
theorem necessary (h : agrees T g) : g false = g true :=
  let w := Free.Verified.toSpec (answer g) (m := caller) (D := equal) h
  let k := w.parts.2 _ ⟨⟨rfl⟩⟩
  (k.parts.2 _ ⟨⟨rfl⟩⟩).result.down

/-- Pointwise verification admits mixing the choices once per command. -/
def mix {S : bits.Spec} (ok : (b : Bool) → (answer (fun _ => b)).Verified S T) :
    (answer id).Verified S T :=
  fun s h => ok s.2.cmd s h

/-- No fixed contract on individual issues characterizes this caller's requirement. -/
theorem noExact (S T : bits.Spec)
    (extract : (g : Bool → Bool) → agrees T g → (answer g).Verified S T)
    (plug : (g : Bool → Bool) → (answer g).Verified S T → agrees T g) : False :=
  let mixed := mix (T := T) (S := S) (fun b => extract (fun _ => b) (sufficient rfl))
  nomatch necessary (plug id mixed)

/-- Choose the bit once for the whole implementation. Both commands must return it. -/
def sharedBit (b : Bool) : bits.Spec := fun _ =>
  { Pre := fun _ => Unit, Post := fun _ _ d => PLift (d.2.value = b) }

def extractShared (h : agrees T g) : (b : Bool) × (answer g).Verified (sharedBit b) T :=
  ⟨g false, fun s _ => .pure
    ⟨show g s.2.cmd = g false from
      match s.2.cmd with
      | false => rfl
      | true => (necessary h).symm⟩⟩

def plugShared (h : (b : Bool) × (answer g).Verified (sharedBit b) T) : agrees T g :=
  let w := fun b => h.2 ⟨.unit, {sent := .unit, frame := .unit, cmd := b, split := .unit}⟩ ()
  sufficient ((w false).result.down.trans (w true).result.down.symm)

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
    equal (askTwice.run p).1 (askTwice.run p).2 := ⟨rfl⟩

/-- Verification must also cover the branch with two different replies. -/
theorem noVerification (h : Free.Verified anyReply equal askTwice) : False :=
  let k := h.parts.2 ⟨.unit, {received := .unit, split := .unit, value := false}⟩ ()
  let e : false = true :=
    (k.parts.2 ⟨.unit, {received := .unit, split := .unit, value := true}⟩ ()).result.down
  nomatch e

end Correlation

namespace FrameAccess

abbrev Cell := Option Bool

def flip : Cell → Cell
  | none => none
  | some b => some (!b)

private theorem twice : (a : Cell) → flip (flip a) = a
  | none | some false | some true => rfl

/-- The reply type enforces the update on the sent cell. -/
abbrev op (f : Cell → Cell) : Poly Cell where
  Pre _ := Unit
  Post a _ b := PLift (f a = b)

def contract (f : Cell → Cell) : Contract (op f) := fun _ =>
  { Pre := fun _ => Unit, Post := fun _ _ _ => Unit }

private def sendAll (t : Cell) : (op flip).Issue t :=
  { sent := t, frame := none, cmd := (), split := idRight t }

private theorem after {t u : Cell} (d : (op flip).Reply (sendAll t) u) : flip t = u :=
  d.value.down.trans d.split.down.down

/-- An expanded implementation sends the whole input to both calls and
reconstructs the original split after the second flip. -/
def restore : Impl (op id).expanded (op flip) := fun t s =>
  (Free.call (sendAll t)).bind fun u d =>
    (Free.call (sendAll u)).bind fun v e =>
      let same : t = v := ((twice t).symm.trans (congrArg flip (after d))).trans (after e)
      .pure { received := s.sent, value := ⟨rfl⟩
              split := Eq.rec (motive := fun r _ => Join s.frame s.sent r) (Join.comm s.split) same }

def verified : restore.Verified (contract id).framed (contract flip).framed :=
  fun _ _ => .request () fun _ _ => .request () fun _ _ => .pure ()

private def deliver : {a f t : Cell} → Join a f t → (v : Cell) × Join f (flip a) v
  | none, f, _, _ => ⟨f, idRight f⟩
  | some b, none, _, _ => ⟨some (!b), ⟨⟨rfl⟩⟩⟩
  | some _, some _, _, h => h.elim

def provider : Container.Section (Container.sigma (op flip).signature) := fun ⟨_, s⟩ =>
  let r := deliver s.split
  ⟨r.1, { received := flip s.sent, split := r.2, value := ⟨rfl⟩ }⟩

def providerOk : Container.Evidence (Container.DepPoly.sigma (contract flip).framed) provider :=
  fun _ _ => ()

/-- The caller sends nothing and retains its exclusive bit. -/
def caller := Free.call (P := op id) (t := some false)
  { sent := none, frame := some false, cmd := (), split := ⟨⟨rfl⟩⟩ }

def preservesFrame : Free.Verified (contract id).framed (fun u _ => PLift (some false = u)) caller :=
  .request () fun d _ => .pure
    ⟨(Eq.rec (motive := fun r _ => Join (some false) r d.1) d.2.split d.2.value.down.symm).down.down⟩

def accepted : Free.Verified (contract flip).framed
    (fun u _ => PLift (some false = u)) (caller.subst restore) :=
  Free.Verified.subst verified preservesFrame

theorem finalState : some false = ((caller.subst restore).run provider).1 :=
  (accepted.run providerOk).down

/-- Record the sent cell, retained frame and resulting total at each target call. -/
def trace {X : Cell → Type} : {t : Cell} → (op flip).Free X t → List (Cell × Cell × Cell)
  | _, .pure _ => []
  | t, .impure (a := a) (f := f) cmd σ k =>
    let d := provider ⟨t, cmd, σ⟩
    (a, f, d.1) :: trace (k d.2.split d.2.value)

theorem intermediateState : trace (caller.subst restore) =
    [(some false, none, some true), (some true, none, some false)] := rfl

def untouched : Impl (op id) (op flip) := fun _ _ => .pure ⟨rfl⟩

def localOk : untouched.Verified (contract id) (contract flip).framed :=
  fun _ _ => .pure ()

theorem localFinalState : some false = ((caller.subst untouched.extend).run provider).1 :=
  ((Free.Verified.subst localOk.extend preservesFrame).run providerOk).down

theorem noAccess : trace (caller.subst untouched.extend) = [] := rfl

end FrameAccess

namespace Correlation

/-- Both occurrences have permission even under independent replies. -/
def admitted : Free.Verified anyReply (fun _ _ => Unit) askTwice :=
  .request () fun _ _ => .request () fun _ _ => .pure ()

/-- An admitted provider can distinguish the two different commands in caller. -/
def echo : Container.Section (Container.sigma bits.signature) := fun s =>
  ⟨.unit, {received := .unit, split := .unit, value := s.2.cmd}⟩

def distinguishes :
    Container.Evidence (Container.DepPoly.sigma anyReply) echo ×
    PLift (equal (caller.run echo).1 (caller.run echo).2 → False) :=
  ⟨providerOk echo, ⟨fun h => nomatch (show false = true from h.down)⟩⟩

end Correlation

namespace Reuse
open Cells

/-- The two increments carry the first slot, at each request and at return. -/
def retains (z n : Nat) :
    Free.Verified (Retain.keeps (some z, none, none) increment.framed)
      (result z n) (program z n) :=
  Retain.under (A := increment) (D := updated n) (E := result z n)
    (k := add z) (valid n) (comm (outer z n)) fun j _ post =>
      .pure ⟨⟨unique (Eq.rec (motive := fun r _ => Sep (some z, none, none) r _) j post.1.down)
        (comm (outer z _))⟩, ⟨congrArg (fun x => x + z) post.2.1.down⟩, post.2.2⟩

def enclosingRetains (z n : Nat) :
    Free.Verified (Retain.keeps (some z, none, none) plusTwo.framed)
      (result z n) (enclosing z n) :=
  .request ⟨(), _, idLeft _⟩ fun d h => .pure (((enclosingOk z n).parts.2 d h).result)

def lowerRetains (z n : Nat) :
    Free.Verified (Retain.keeps (some z, none, none) increment.framed)
      (result z n) (lowered z n) :=
  Free.Verified.subst (Retain.lower _ lowerOk) (enclosingRetains z n)

/-- The stronger precondition leaves both increments' receipts intact. -/
theorem retainedReceipts (z n : Nat) (record : Nat → Nat → Nat) :
    receipt ((lowerRetains z n).run (p := provider) (fun s h => providerOk record s h.1)) =
      record (record 0 n) (n + 1) :=
  receiptSubst z n (Retain.lower _ lowerOk)
    (fun s h => providerOk record s h.1) (enclosingRetains z n)

end Reuse

namespace FrameAccess

def retainsIdentity :
    Free.Verified (Retain.keeps (some false) (contract flip).framed)
      (fun u _ => PLift (some false = u)) (caller.subst untouched.extend) :=
  .pure ⟨rfl⟩

theorem noToggle (h : Free.Verified (Retain.keeps (some false) (contract flip).framed)
    (fun u _ => PLift (some false = u)) (caller.subst restore)) : False :=
  nomatch (Join.empty h.parts.1.2.2).2

/-- The response reports exactly the sent cell and returns the same resource. -/
abbrev peek : Poly Cell where
  Pre _ := Unit
  Post a _ b := (seen : Cell) × PLift (seen = a) × PLift (a = b)

def peekSpec : Contract peek := fun _ =>
  { Pre := fun _ => Unit, Post := fun _ _ _ => Unit }

/-- Observe the caller's cell, discard its value, and reconstruct the original split. -/
def inspect : Impl (op id).expanded peek := fun t s =>
  .impure (a := t) (f := none) () (idRight t) fun j y =>
    .pure { received := s.sent, value := ⟨rfl⟩
            split := Eq.rec (motive := fun r _ => Join s.frame s.sent r) (comm s.split)
              (y.2.2.down.trans j.down.down) }

def inspectOk : inspect.Verified (contract id).framed peekSpec.framed :=
  fun _ _ => .request () fun _ _ => .pure ()

def unchanged : Free.Verified peekSpec.framed
    (fun u _ => PLift (some false = u)) (caller.subst inspect) :=
  Free.Verified.subst inspectOk preservesFrame

def peekProvider : Container.Section (Container.sigma peek.signature) := fun s =>
  ⟨s.1, { received := s.2.sent, split := comm s.2.split, value := ⟨s.2.sent, ⟨rfl⟩, ⟨rfl⟩⟩ }⟩

theorem peekFinal : some false = ((caller.subst inspect).run peekProvider).1 :=
  (unchanged.run (p := peekProvider) (fun _ _ => ())).down

theorem rejectRead (h : Free.Verified (Retain.keeps (some false) peekSpec.framed)
    (fun u _ => PLift (some false = u)) (caller.subst inspect)) : False :=
  nomatch (Join.empty h.parts.1.2.2).2

end FrameAccess

namespace ReplyLocality
open Cells

universe r c b

/-- The returned resource and answer can be computed from the sent part alone. -/
structure LocalReply {R : Type r} [PRSA R] {P : Poly.{r,c,b} R}
    (p : Container.Section (Container.sigma P.signature)) where
  answer : Container.Section (Container.sigma P.atIndex)
  eq : ∀ (t : R) (s : P.Issue t),
    let d := p ⟨t, s⟩
    (⟨d.2.received, d.2.value⟩ : (u : R) × P.Resp s.cmd u) = answer ⟨s.sent, s.cmd⟩

def increments : LocalReply (P := Reuse.request) Reuse.provider :=
  ⟨fun a => ⟨second (a.2.1 + 1), a.2.1 + 1, rfl⟩, fun _ _ => rfl⟩

private def permissive : Contract (call vacant) := fun _ =>
  { Pre _ := Unit, Post _ _ _ := Unit }

/-- Nothing is sent, yet the answer gives the first retained word. -/
def peek : Container.Section (Container.sigma (call vacant).signature) := fun a =>
  ⟨_, comm a.2.split, a.2.frame.1.getD 0, a.2.cmd.2⟩

def accepted : Container.Evidence (Container.DepPoly.sigma permissive.framed) peek :=
  fun _ _ => ()

private def ask (z : Nat) : (call vacant).Issue (some z, none, none) :=
  { sent := vacant, frame := (some z, none, none), cmd := ⟨0, rfl⟩,
    split := (⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩) }

def retained (z : Nat) :
    Free.Verified (Retain.keeps (some z, none, none) permissive.framed)
      (fun _ _ => Unit) (Free.call (ask z)) :=
  .request ⟨(), vacant, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩ fun _ _ => .pure ()

theorem reveals (z : Nat) : ((Free.call (ask z)).run peek).2.value.1 = z := rfl

theorem notLocal (h : LocalReply (P := call vacant) peek) : False :=
  let same := (h.eq _ (ask 0)).trans (h.eq _ (ask 1)).symm
  let bad : 0 = (1 : Nat) := congrArg (fun d => d.2.1) same
  nomatch bad

end ReplyLocality

namespace Tagged

/-- The target admits the flipped issue. Its reply determines the source
split, while extraction and substitution preserve the provider's receipt. -/
theorem recoverFlip (b : Bool) (receipt : Nat) :
    let s : one.Issue .here := { sent := .here, frame := .here, cmd := (), split := (true, true) }
    let f := Impl.ofMap change
    let t : one.Spec := fun _ =>
      { Pre := fun i => PLift (i.split.2 = false)
        Post := fun _ _ d => PLift (d.2.split = (true, b)) × Nat }
    let p : Container.Section (Container.sigma one.signature) := fun _ =>
      ⟨.here, { received := .here, split := (true, b), value := () }⟩
    let good : Container.Evidence (Container.DepPoly.sigma t) p := fun _ _ => ⟨⟨rfl⟩, receipt⟩
    let D := fun u (d : one.Reply s u) => PLift (d.split.2 = !b) × Nat
    let m := Free.call s
    let h : Free.Verified t D (m.subst f) := .request ⟨rfl⟩ fun _ post =>
      .pure ⟨⟨congrArg (fun e => (flip e).2) post.1.down⟩, post.2⟩
    let w := Free.Verified.toSpec f (m := m) (D := D) h
    let restored := Free.Verified.subst (f.specDep t) w
    (restored.run good).2 = receipt := by
  intro s f t p good D m h w restored
  exact congrArg Prod.snd (Free.Verified.recoverSubst f (m := m) (D := D) h good)

end Tagged

end PreludeTests.ResourceLens
