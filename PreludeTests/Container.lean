import Prelude

set_option autoImplicit false

open Prelude
open scoped Prelude

namespace PreludeTests.Containers

universe s p u

def extensionUniverse (C : Container.{s, p}) (α : Type u) : Type (max s p u) := C.Ext α

abbrev pair : Container where
  Shape := Unit
  Pos _ := Bool

def values : pair.Ext Nat := ⟨(), fun b => if b then 11 else 7⟩

-- Morphisms may select or repeat a position.
def first : Container.Hom pair Container.identity where
  shape _ := ()
  position _ _ := false

def duplicate : Container.Hom Container.identity pair where
  shape _ := ()
  position _ _ := ()

#guard ((first.trans duplicate).apply values).2 false == 7
#guard ((first.trans duplicate).apply values).2 true == 7
#guard ((fun n => n + 1) <$> values).2 true == 12

-- Mapping also crosses universe levels.
def mapAcrossUniverses : (pair.map (fun n => Fin n) values).2 true ≡ Fin 11 := .refl

abbrev sequence : Container where
  Shape := Nat
  Pos := Fin

def nested : sequence.Ext (sequence.Ext Nat) :=
  ⟨2, fun i => if i.val = 0 then ⟨0, Fin.elim0⟩ else ⟨3, fun j => j.val + 10⟩⟩

def flattened := Container.flatten nested

#guard flattened.2 ⟨⟨1, by decide⟩, ⟨2, by decide⟩⟩ == 12
#guard ((Container.unflatten flattened).2 ⟨0, by decide⟩).1 == 0
#guard ((Container.unflatten flattened).2 ⟨1, by decide⟩).1 == 3

-- Sum and product preserve their component values, including empty positions.
def tagged : (sequence.sum pair).Ext Nat := Container.sumIn (.inr values)

#guard match Container.sumOut tagged with
  | .inl _ => false
  | .inr x => x.2 true == 11

def paired : (sequence.product pair).Ext Nat :=
  Container.productIn (⟨0, Fin.elim0⟩, values)

#guard (Container.productOut paired).1.1 == 0
#guard paired.2 (.inr true) == 11

-- Position universes can differ across a sum.
abbrev typePorts : Container.{0, 1} where
  Shape := Unit
  Pos _ := Type

def mixed : (pair.sum typePorts).Ext Nat :=
  Container.sumIn (.inr ⟨(), fun _ => 23⟩)

def mixedSumRoundTrip : Container.sumOut mixed ≡ .inr ⟨(), fun _ => 23⟩ := .refl

-- The round trips of the sum and of the composite are `.refl` at arbitrary extensions.
def sumRoundTrip (x : pair.Ext Nat) :
    (Container.sumIso (C := sequence) (D := pair)).invTo (.inr x) ≡ .refl := .refl

def sumRoundTripBack (n : Nat) (f : Fin n → Nat) :
    (Container.sumIso (C := sequence) (D := pair)).toInv ⟨.inl n, fun i => f i.down⟩ ≡ .refl :=
  .refl

def compRoundTrip (x : sequence.Ext (sequence.Ext Nat)) :
    (Container.compIso (C := sequence) (D := sequence)).invTo x ≡ .refl := .refl

def compRoundTripBack (x : (sequence.comp sequence).Ext Nat) :
    (Container.compIso (C := sequence) (D := sequence)).toInv x ≡ .refl := .refl

/-- An agreement between two extensions that are not syntactically equal. -/
def addZero (f : Bool → Nat) :
    Container.Ext.Agreement pair (⟨(), f⟩ : pair.Ext Nat) ⟨(), fun b => f b + 0⟩ :=
  ⟨.refl, fun _ => .refl⟩

-- Symmetry and composition of agreements give value witnesses that reduce to `.refl`.
def symmValue (f : Bool → Nat) (b : Bool) : (addZero f).symm.values b ≡ .refl := .refl

def transValue (f : Bool → Nat) (b : Bool) :
    ((addZero f).trans (addZero _)).values b ≡ .refl := .refl

def transSymmValue (f : Bool → Nat) (b : Bool) :
    (((addZero f).trans (addZero _)).trans ((addZero f).trans (addZero _)).symm).values b ≡
      .refl := .refl

-- Evidence at each position moves along a composed agreement into a dependent payload.
def allValue (f : Bool → Nat) (b : Bool) :
    (((addZero f).trans (addZero _)).all (fun n => Fin (n + 1))
      (fun i => ⟨0, Nat.zero_lt_succ (f i)⟩) b).val ≡ 0 := .refl

namespace FreeChecks

/-- A family with its index in `Type 1`: each type is an interface with one shape for each
value, and the response is a value of that type. -/
def each : Type → Container.{0, 0} := fun A => ⟨A, fun _ => A⟩

def all : Container.{1, 0} := Container.sigma each

def echo : Container.Section all := fun a => a.2

/-- Shapes in `Type 1`, positions in `Type`, and a returned value in `Type 1`. -/
def pick : Container.Free all Type :=
  .request ⟨Bool, true⟩ fun (b : Bool) =>
    match b with
    | true => .pure Nat
    | false => .pure Unit

def pickRun : Identity (pick.run echo) Nat := .refl

def twice : (A : Type) → Container.Impl (each A) all :=
  fun A a => .request ⟨A, a⟩ fun b => .request ⟨A, b⟩ .pure

def joined : Container.Impl all all := Container.Impl.copair twice

def joinedRun (A : Type) (a : A) : Identity (joined.run echo ⟨A, a⟩) a := .refl

def substituted (A : Type) (a : A) :
    Identity ((joined.trans joined).run echo ⟨A, a⟩) (joined.run (joined.run echo) ⟨A, a⟩) :=
  Container.Impl.runTrans joined joined echo ⟨A, a⟩

def inclusion (A : Type) :
    Identity ((Container.Hom.inj each A).trans (Container.Hom.copair (Container.Hom.inj each)))
      (Container.Hom.inj each A) := .refl

/-- A specification with its admissions in `Type 1`. An admission is a type, and the response
of a call is identical to the value of its shape. -/
def echoSpec : Container.DepPoly all where
  Pre _ := Type
  Post a _ response := Identity response a.2

def echoEvidence : Container.Evidence echoSpec echo := fun _ _ => .refl

/-- Each response is the shape of the next call, and the evidence composes the two
identities. -/
def twiceDep (A : Type) (a : A) :
    Container.FreeDep echoSpec (fun b => Identity b a) (twice A a) :=
  .request Nat fun _ first => .request Unit fun _ second => .pure (second.trans first)

def twiceDepRun (A : Type) (a : A) : Identity ((twiceDep A a).run echoEvidence) .refl := .refl

/-- A bind passes the evidence of the first computation to the second computation. -/
def boundDep (A : Type) (a : A) :
    Container.FreeDep echoSpec (fun b => Identity b a) ((twice A a).bind (twice A)) :=
  (twiceDep A a).bind fun b same =>
    Identity.transport (fun c => Container.FreeDep echoSpec (fun d => Identity d c) (twice A b))
      same (twiceDep A b)

def boundDepRun (A : Type) (a : A) : Identity ((boundDep A a).run echoEvidence) .refl := .refl

def movedDepRun (A : Type) (a : A) :
    Identity
      (((boundDep A a).bind (fun _ same => .pure same)).reindex
        (Container.Free.bindPure ((twice A a).bind (twice A)))
        |>.run echoEvidence) .refl := .refl

/-- info: 'Prelude.Container.FreeDep.bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.FreeDep.bind

/-- info: 'Prelude.Container.FreeDep.runBind' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.FreeDep.runBind

/-- info: 'Prelude.Container.FreeDep.runReindex' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.FreeDep.runReindex

/-- The specification of each interface of the family. Their family sum is `echoSpec`. -/
def eachSpec (A : Type) : Container.DepPoly (each A) :=
  ⟨fun _ => Type, fun a _ response => Identity response a⟩

def twiceLift (A : Type) : Container.ImplDep (eachSpec A) echoSpec (twice A) :=
  fun _ _ => .request Nat fun _ first => .request Unit fun _ second =>
    .pure (second.trans first)

/-- The lift of the copairing, and the lift of its composite with itself. -/
def joinedLift : Container.ImplDep (Container.DepPoly.sigma eachSpec) echoSpec joined :=
  Container.ImplDep.copair twiceLift

def composedRun (A : Type) (a : A) :
    Identity ((joinedLift.trans (t := echoSpec) joinedLift).run echoEvidence ⟨A, a⟩ Nat)
      .refl := .refl

/-- info: 'Prelude.Container.FreeDep.runSubst' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.FreeDep.runSubst

/-- info: 'Prelude.Container.ImplDep.runTrans' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.ImplDep.runTrans

/-- An implementation without a call, over the polynomial with no shape in `Type 1`. Its lift
needs no evidence of a provider. -/
def still (A : Type) : Container.Impl (each A) Container.zero.{1, 0} := fun a => .pure a

def stillRun (A : Type) (a : A) : Identity ((still A).run Container.Section.zero a) a := .refl

def stillLift (A : Type) :
    Container.ImplDep (eachSpec A) Container.DepPoly.zero.{1, 0, 0, 0} (still A) :=
  fun _ _ => .pure .refl

def stillLiftRun (A : Type) (a : A) :
    Identity ((stillLift A).run (Container.Evidence.zero _) a Nat) .refl := .refl

/-- The implementation has evidence for the specification that admits no call. -/
def stillReturns (A : Type) (a : A) :
    Container.FreeDep (Container.DepPoly.noCall.{1, 0, 0, 0} Container.zero)
      (fun i => Identity a i) ((still A) a) := .pure .refl

/-- The returned value has the condition of the evidence. -/
def stillReturned (A : Type) (a : A) : Identity a (stillReturns A a).returned.1 :=
  (stillReturns A a).returned.2.2

/-- A computation that makes no call gives its value to the continuation. -/
def stillBind (A : Type) (a : A) (k : A → Container.Free Container.zero.{1, 0} Nat) :
    Container.Free.Agreement (((still A) a).bind k) (k a) := (stillReturns A a).returnedBind k

def stillBindRun (A : Type) (a : A) (n : Nat) :
    (Identity.transport (fun k => Fin (k + 1))
      (((stillBind A a fun _ => .pure n).trans (.pure .refl)).run
        (f := Container.Section.zero) (fun _ => .refl))
      ⟨n, Nat.lt_succ_self _⟩).val ≡ n := .refl

/-- The run of the two calls along the evidence: each response is the value of its shape. -/
def twiceRuns (A : Type) (a : A) : Container.FreeDep.Runs (twice A a) (twiceDep A a) a :=
  ⟨a, .refl, a, .refl, ⟨.refl⟩⟩

-- The condition at the result of that run is the composite of its two identities.
def twiceAtRun (A : Type) (a : A) :
    Identity (Container.FreeDep.atRun (twice A a) (twiceDep A a) (twiceRuns A a)) .refl := .refl

-- The evidence of the runs, with the provider, gives that run.
def twiceOwnRun (A : Type) (a : A) :
    Identity ((Container.FreeDep.own (twice A a) (twiceDep A a)).run echoEvidence)
      (twiceRuns A a) := .refl

/-- The specification of the implementation, from the specification of its calls. Its
precondition is one level above its postcondition. -/
def twiceSpec (A : Type) : Container.DepPoly.{0, 0, 1, 0} (each A) := (twice A).spec echoSpec

-- The implementation is verified for its specification. The run of that lift with the
-- provider is the run along the witness, for an arbitrary witness.
def twiceSpecRun (A : Type) (a : A) (pre : (twiceSpec A).Pre a) :
    Identity (((twice A).specDep echoSpec).run echoEvidence a pre)
      ⟨a, .refl, a, .refl, ⟨.refl⟩⟩ := .refl

-- A specification with a lift of the implementation maps to it: the run along the witness
-- of the lift has the postcondition of that specification.
def twiceSpecPost (A : Type) (a : A) :
    Identity
      ((Container.Impl.specMap (twiceLift A) a Nat).2 a ⟨a, .refl, a, .refl, ⟨.refl⟩⟩) .refl :=
  .refl

/-- info: 'PreludeTests.Containers.FreeChecks.twiceAtRun' does not depend on any axioms -/
#guard_msgs in
#print axioms twiceAtRun

/-- info: 'PreludeTests.Containers.FreeChecks.twiceOwnRun' does not depend on any axioms -/
#guard_msgs in
#print axioms twiceOwnRun

/-- info: 'PreludeTests.Containers.FreeChecks.twiceSpecRun' does not depend on any axioms -/
#guard_msgs in
#print axioms twiceSpecRun

/-- info: 'PreludeTests.Containers.FreeChecks.twiceSpecPost' does not depend on any axioms -/
#guard_msgs in
#print axioms twiceSpecPost

/-- info: 'Prelude.Container.Free.substTrans' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.Free.substTrans

/-- info: 'Prelude.Container.Free.Agreement.trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.Free.Agreement.trans

/-- info: 'Prelude.Container.Free.Agreement.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.Free.Agreement.run

end FreeChecks

section SpecificationMaps

open Container
universe w z w' z' w'' z''
variable {C : Container.{s, p}} {P : DepPoly.{s, p, w, z} C}
  {Q : DepPoly.{s, p, w', z'} C} {T : DepPoly.{s, p, w'', z''} C}

def mapRoundPost (f : P.Map Q) (g : Q.Cartesian T) (a : C.Shape) (pre : P.Pre a)
    (o : C.Pos a) (post : T.Post a (g a (f a pre).1).1 o) :
    (((f.trans g.toMap).toImplDep.toMap a pre).2 o post) ≡
      (f a pre).2 o (((g a (f a pre).1).2 o).to post) := .refl

def liftRoundPost (h : ImplDep P Q (Impl.id C)) (a : C.Shape) (pre : P.Pre a)
    (o : C.Pos a) (post : Q.Post a (h a pre).parts.1 o) :
    ((h.toMap.toImplDep a pre).parts.2 o post).result ≡ ((h a pre).parts.2 o post).result := .refl

def mapTransLift (f : P.Map Q) (g : Q.Map T) (a : C.Shape) (pre : P.Pre a)
    (o : C.Pos a) (post : T.Post a (g a (f a pre).1).1 o) :
    ((f.toImplDep.trans g.toImplDep a pre).parts.2 o post).result ≡
      ((f.trans g).toImplDep.toMap a pre).2 o post := .refl

end SpecificationMaps

section OneCall

open Container
universe a b c d i j k n
variable {C : Container.{s,p}} {D : Container.{a,b}} {E : Container.{c,d}}
  {A : DepPoly.{s,p,i,j} C} {B : DepPoly.{a,b,k,n} D} (l : Hom C D)

/-- Both presentations retain the admission and the whole decoder. -/
def recoverAction (act : l.Lift A B) :
    (l.ofDemandMap (l.demandMap act) ≡ act) × ((l.toImplDep act).action ≡ act) :=
  ⟨.refl, .refl⟩

def recoverMap (m : (l.demand A).Map B) (t : D.Shape) (h : (l.demand A).Pre t) :
    l.demandMap (l.ofDemandMap m) t h ≡ m t h := by
  obtain ⟨_, _, e⟩ := h
  cases e
  exact .refl

/-- Demanding through the composite or through its factors gives the
same witness at the caller, in either direction of the comparison. -/
def nestedDemand (m : Hom D E) {g : Section E}
    (direct : Evidence ((l.trans m).demand A) g)
    (staged : Evidence (m.demand (l.demand A)) g) :
    ((l.trans m).ofDemand (Evidence.map (l.demandTrans m A) staged) ≡
      l.ofDemand (m.ofDemand staged)) ×
    (l.ofDemand (m.ofDemand (Evidence.map (l.demandTransInv m A) direct)) ≡
      (l.trans m).ofDemand direct) :=
  ⟨.refl, .refl⟩

end OneCall

namespace Permission
open Container

private def forbidden : DepPoly identity := DepPoly.noCall identity
private def ask := Free.call (C := identity) ()

/-- The provider has no obligations, even at the issue the caller wants to send. -/
def conforms (p : Section identity) : Evidence forbidden p := fun _ a => nomatch a

def witness : (p : Section identity) × Evidence forbidden p :=
  ⟨fun _ => (), conforms _⟩

def everyRunOK (p : Section identity) : ask.run p ≡ () := .refl

def byGraph (p : Section identity) : FreeDep p.graph (fun x => x ≡ ()) ask :=
  .request .unit fun _ same => .pure same.symm

/-- Observing the expected result supplies no permission to issue the call. -/
def noAdmission (h : FreeDep forbidden (fun x => x ≡ ()) ask) : Empty :=
  nomatch h.parts.1

end Permission

/-! How much of a request proof is needed for one fixed provider? -/
namespace FixedProvider
open Container

universe w z v v' s' p' w' z' s'' p'' w'' z''
variable {C : Container.{s,p}} {D : Container.{s',p'}}
  {S : DepPoly.{s,p,w,z} C} {T : DepPoly.{s',p',w',z'} D}
  {α : Type u} {Q : α → Type v} {R : α → Type v'} {x : Free C α} {f : Impl C D}

/-- Keep the original admission and restrict replies to the graph of this section. -/
def along (S : DepPoly.{s,p,w,z} C) (p : Section C) : DepPoly C :=
  ⟨S.Pre, fun a _ b => p a ≡ b⟩

def actual (S : DepPoly.{s,p,w,z} C) (p : Section C) : Evidence (along S p) p :=
  fun _ _ => .refl

/-- A conforming provider supplies the original postcondition at the chosen admission. -/
def specialize {p : Section C} (e : Evidence S p) : S.Map (along S p) :=
  fun a h => ⟨h, fun _ same => Identity.transport (S.Post a h) same (e a h)⟩

private def runMapSpec {U : DepPoly.{s,p,w',z'} C} {f : Section C} (m : S.Map U)
    (e : Evidence U f) : (x : Free C α) → (h : FreeDep S Q x) →
    (FreeDep.mapSpec m x h).run e ≡ h.run (Evidence.map m e)
  | .pure _, _ => .refl
  | .request a k, h =>
    runMapSpec m e (k (f a)) (h.parts.2 (f a) (Evidence.map m e a h.parts.1))

def runSpecialize {p : Section C} (e : Evidence S p) (x : Free C α) (h : FreeDep S Q x) :
    (FreeDep.mapSpec (specialize e) x h).run (actual S p) ≡ h.run e :=
  runMapSpec (specialize e) (actual S p) x h

/-- Reuse the admissions on the actual path with a new dependent result. -/
def withResult (p : Section C) :
    (x : Free C α) → FreeDep (along S p) R x → Q (x.run p) → FreeDep (along S p) Q x
  | .pure _, _, q => .pure q
  | .request a k, h, q =>
    .request h.parts.1 fun _ same =>
      Identity.transport (fun i => FreeDep (along S p) Q (k i)) same
        (withResult p (k (p a)) (h.parts.2 _ .refl) q)

def runWithResult (p : Section C) :
    (x : Free C α) → (h : FreeDep (along S p) R x) → (q : Q (x.run p)) →
    (withResult p x h q).run (actual S p) ≡ q
  | .pure _, _, _ => .refl
  | .request a k, h, q => runWithResult p (k (p a)) (h.parts.2 _ .refl) q

/-- The ordinary graph supplies every admission. The reverse map is FreeDep.run. -/
def ofRun (p : Section C) (x : Free C α) (q : Q (x.run p)) : FreeDep p.graph Q x :=
  withResult (S := p.graph) p x (FreeDep.graph p x) q

def runOfRun (p : Section C) (x : Free C α) (q : Q (x.run p)) :
    (ofRun p x q).run p.graphEvidence ≡ q :=
  runWithResult (S := p.graph) p x (FreeDep.graph p x) q

/-- Fix the target provider for the whole implementation, including repeated calls. -/
abbrev implements (S : DepPoly.{s,p,w,z} C) (T : DepPoly.{s',p',w',z'} D) (f : Impl C D) :=
  (p : Section D) → Evidence T p → ImplDep S (along T p) f

def specializeImpl (ok : ImplDep S T f) : implements S T f :=
  fun _ e => ok.postMap (specialize e)

def induced (ok : implements S T f) (p : Section D) (e : Evidence T p) :
    Evidence S (f.run p) := (ok p e).run (actual T p)

/-- At every admitted call the implementation computes the induced section's reply. -/
def link (ok : implements S T f) (p : Section D) (e : Evidence T p) :
    ImplDep (along S (f.run p)) (along T p) f :=
  fun a h => withResult p (f a) (ok p e a h) .refl

def lower (ok : implements S T f)
    (h : (p : Section C) → Evidence S p → FreeDep (along S p) Q x)
    (p : Section D) (e : Evidence T p) : FreeDep (along T p) Q (x.subst f) :=
  (h (f.run p) (induced ok p e)).subst (link ok p e)

def compose {E : Container.{s'',p''}} {U : DepPoly.{s'',p'',w'',z''} E} {g : Impl D E}
    (ok : implements S T f) (next : implements T U g) : implements S U (f.trans g) :=
  fun p e a h => lower next (fun q d => ok q d a h) p e

private def runCongr {p : Section C} (e e' : Evidence S p)
    (same : (a : C.Shape) → (h : S.Pre a) → e a h ≡ e' a h) :
    {x : Free C α} → (h : FreeDep S Q x) → h.run e ≡ h.run e'
  | .pure _, _ => .refl
  | .request a _, h =>
    let k := h.parts.2 (p a)
    (runCongr e e' same (k (e a h.parts.1))).trans
      (Identity.cong (fun post => (k post).run e') (same a h.parts.1))

/-- Transport the computed witness back to the caller's actual result. -/
def runLower (ok : implements S T f)
    (h : (p : Section C) → Evidence S p → FreeDep (along S p) Q x)
    (p : Section D) (e : Evidence T p) :
    Identity.transport Q (Free.runSubst f p x) ((lower ok h p e).run (actual T p)) ≡
      (h (f.run p) (induced ok p e)).run (actual S (f.run p)) :=
  let source := h (f.run p) (induced ok p e)
  let step := link ok p e
  (FreeDep.runSubst step (actual T p) source).trans
    (runCongr (step.run (actual T p)) (actual S (f.run p))
      (fun a pre => runWithResult (Q := fun b => (f.run p) a ≡ b) p (f a) (ok p e a pre) .refl)
      source)

end FixedProvider

namespace GuardedCall
open Container FixedProvider

/-- Only the query false is permitted. Its abstract answer must be false. -/
private abbrev bits : Container := ⟨Bool, fun _ => Bool⟩
private def allowed (b : Bool) : Type := if b then Empty else Unit
private def source : DepPoly bits := ⟨allowed, fun _ _ b => b ≡ false⟩
private def target : DepPoly bits := ⟨allowed, fun _ _ _ => Unit⟩

def conforms (p : Section bits) : Evidence target p := fun _ _ => ()

def inhabited : (p : Section bits) × Evidence target p := ⟨fun _ => true, conforms _⟩

/-- Both paths return false. Only one makes the forbidden request. -/
def caller (guard : Bool) : Free bits Bool :=
  .request false fun b =>
    if b == guard then .request true fun _ => .pure false else .pure false

def verified : FreeDep source (fun b => b ≡ false) (caller true) :=
  .request () fun b h => by
    change b ≡ false at h
    cases h
    exact .pure .refl

/-- Two identical queries implement the constant false by taking their XOR. -/
def twice : Impl bits bits
  | false => .request false fun a => .request false fun b => .pure (a ^^ b)
  | true => .request true .pure

/-- Each operation separately passes both the permission and fixed-result checks. -/
def separate : (a : bits.Shape) → (h : source.Pre a) →
    FreeDep target (fun _ => Unit) (twice a) ×
    ((p : Section bits) → Evidence target p → source.Post a h ((twice a).run p))
  | false, _ => ⟨.request () fun _ _ => .request () fun _ _ => .pure (), fun p _ => by
    change (p false ^^ p false) ≡ false
    cases p false <;> exact .refl⟩
  | true, h => nomatch h

/-- The independent choices false then true reach a request with no admission. -/
def noAdmissionTree (h : FreeDep target (fun _ => Unit) ((caller true).subst twice)) :
    Empty :=
  ((h.parts.2 false ()).parts.2 true ()).parts.1

/-- The implementation becomes compositional when the target provider stays fixed. -/
def implementation : implements source target twice :=
  fun p e a h => withResult p (twice a)
    (FreeDep.mapSpec (specialize e) _ (separate a h).1) ((separate a h).2 p e)

def linked (p : Section bits) (e : Evidence target p) :
    FreeDep (along target p) (fun b => b ≡ false) ((caller true).subst twice) :=
  lower implementation (fun _ good => FreeDep.mapSpec (specialize good) _ verified) p e

/-- Reversing the guard preserves the answer and always reaches the forbidden request. -/
def sameResult (p : Section bits) : ((caller false).subst twice).run p ≡ false := by
  refine (Free.runSubst twice p (caller false)).trans ?_
  unfold caller
  rw [Free.run]
  split <;> exact .refl

def rejected (p : Section bits) (h : FreeDep (along target p) (fun b => b ≡ false)
    ((caller false).subst twice)) : Empty := by
  have bad := (h.parts.2 (p false) .refl).parts.2 (p false) .refl
  cases hp : p false <;> rw [hp] at bad <;> exact bad.parts.1

end GuardedCall

namespace Permission
open Container

/-- Restricting replies to a provider never creates the missing admission. -/
def stillForbidden (p : Section identity)
    (h : FreeDep (FixedProvider.along forbidden p) (fun x => x ≡ ()) ask) : Empty :=
  nomatch h.parts.1

end Permission

namespace AdmissionChoice
open Container FixedProvider

private def alternatives : DepPoly GuardedCall.bits := ⟨fun _ => Bool, fun _ _ _ => Unit⟩
private def queries : Free GuardedCall.bits Bool := .request false fun _ => Free.call true

/-- The first admission names the reply to the second query. -/
def anticipates (p : Section GuardedCall.bits) :
    FreeDep (along alternatives p) (fun _ => Unit) queries :=
  .request (p true) fun _ _ => .request false fun _ _ => .pure ()

private def zero : Section GuardedCall.bits := fun _ => false
private def echo : Section GuardedCall.bits := fun b => b

/-- These providers even agree on the first reply, yet the admission already differs. -/
def dependsOnLater :
    Evidence alternatives zero × Evidence alternatives echo × (zero false ≡ echo false) ×
    ((anticipates zero).parts.1 ≡ (anticipates echo).parts.1 → Empty) :=
  ⟨fun _ _ => (), fun _ _ => (), .refl, fun h => nomatch (show false ≡ true from h).toEq⟩

/-- The same computation also has a proof with provider-independent admissions. -/
def uniform : FreeDep alternatives (fun _ => Unit) queries :=
  .request false fun _ _ => .request false fun _ _ => .pure ()

end AdmissionChoice

/-! Choosing an admission at a visible request. -/
namespace FixedProvider
open Container

universe w z v v' z'
variable {C : Container.{s,p}} {S : DepPoly.{s,p,w,z} C} {α : Type u} {Q : α → Type v}

/-- If a request is reached, its existing admission rules out a negative decision. -/
private def choose {A : Type w} : (d : Dec A) → A → (h : A) × (d ≡ .yes h)
  | .yes h, _ => ⟨h, .refl⟩
  | .no refute, h => (refute h).elim

/-- The specialized reply only identifies the answer. Changing the admission preserves it. -/
def useDecision (d : (a : C.Shape) → Dec (S.Pre a)) (f : Section C) :
    (along S f).Map (along S f) :=
  fun a h => ⟨(choose (d a) h).1, fun _ same => same⟩

/-- The executable choice is d a alone. The continuation uses the same decision procedure. -/
def atRequest (d : (a : C.Shape) → Dec (S.Pre a)) {f : Section C}
    {a : C.Shape} {k : C.Pos a → Free C α}
    (h : FreeDep (along S f) Q (.request a k)) :
    let m := useDecision d f
    let step := (FreeDep.mapSpec m _ h).parts
    (d a ≡ .yes step.1) × ((i : C.Pos a) → (e : f a ≡ i) →
      step.2 i e ≡ FreeDep.mapSpec m (k i) (h.parts.2 i e)) :=
  ⟨(choose (d a) h.parts.1).2, fun _ _ => .refl⟩

/-- Equal issues give equal choices even if the providers, proofs and continuations differ. -/
def sameChoice {β : Type v'} {P : β → Type z'} (d : (a : C.Shape) → Dec (S.Pre a))
    {f g : Section C} {a : C.Shape} {k : C.Pos a → Free C α} {l : C.Pos a → Free C β}
    (h : FreeDep (along S f) Q (.request a k)) (h' : FreeDep (along S g) P (.request a l)) :
    (FreeDep.mapSpec (useDecision d f) _ h).parts.1 ≡
      (FreeDep.mapSpec (useDecision d g) _ h').parts.1 :=
  let read : Dec (S.Pre a) → S.Pre a
    | .yes x => x
    | .no refute => (refute h.parts.1).elim
  Identity.cong read ((atRequest d h).1.symm.trans (atRequest d h').1)

/-- Replacing admissions preserves the computed dependent result, including witness data. -/
def runDecision (d : (a : C.Shape) → Dec (S.Pre a)) {f : Section C}
    {x : Free C α} (h : FreeDep (along S f) Q x) :
    (FreeDep.mapSpec (useDecision d f) x h).run (actual S f) ≡ h.run (actual S f) :=
  runMapSpec (useDecision d f) (actual S f) _ h

universe obs act

/-- Only the projected action of a positive decision is executable. -/
def action {B : Type act} (emit : (a : C.Shape) → S.Pre a → B) (a : C.Shape) :
    Dec (S.Pre a) → Option B
  | .yes h => some (emit a h)
  | .no _ => none

/-- Distinct internal requests can have the same visible inputs. A policy that
agrees with the projected decision on every input gives them the same action. -/
def sameVisible {V : Type obs} {B : Type act} (view : C.Shape → V)
    (emit : (a : C.Shape) → S.Pre a → B) (policy : V → Option B)
    (d : (a : C.Shape) → Dec (S.Pre a))
    (agrees : (a : C.Shape) → policy (view a) ≡ action (S := S) emit a (d a))
    {f g : Section C} {a b : C.Shape} {k : C.Pos a → Free C α} {l : C.Pos b → Free C α}
    (h : FreeDep (along S f) Q (.request a k)) (j : FreeDep (along S g) Q (.request b l))
    (same : view a ≡ view b) :
    emit a (FreeDep.mapSpec (useDecision d f) _ h).parts.1 ≡
      emit b (FreeDep.mapSpec (useDecision d g) _ j).parts.1 :=
  let left := (agrees a).trans (Identity.cong (action (S := S) emit a) (atRequest d h).1)
  let right := (agrees b).trans (Identity.cong (action (S := S) emit b) (atRequest d j).1)
  Identity.someInject (left.symm.trans ((Identity.cong policy same).trans right))

end FixedProvider

namespace AdmissionChoice
open Container FixedProvider

/-- Each provider sees its own replies, but the first choice can be made before either. -/
def beforeLink (p : Section GuardedCall.bits) :
    (FreeDep.mapSpec (useDecision (S := alternatives) (fun _ => .yes false) p)
      _ (anticipates p)).parts.1 ≡ false := .refl

/-- Replacing the admission can change data that reads the old proof. -/
def changed (h : (anticipates echo).parts.1 ≡ false) : Empty := nomatch h.toEq

/-- If the tag is hidden, selecting it as the emitted bit cannot factor through
the unit view. The decision is still independent of the provider. -/
def noVisiblePolicy (policy : Unit → Option Bool)
    (ok : (a : GuardedCall.bits.Shape) → policy () ≡
      action (S := alternatives) (fun _ bit => bit) a (.yes a)) : Empty :=
  let bad : false ≡ true := Identity.someInject ((ok false).symm.trans (ok true))
  nomatch bad.toEq

/-- The constant policy works for both tags, even under different providers. -/
def ignoreTag (p q : Section GuardedCall.bits) :
    let m := useDecision (S := alternatives) (fun _ => .yes false)
    let second := (anticipates q).parts.2 (q false) .refl
    (FreeDep.mapSpec (m p) _ (anticipates p)).parts.1 ≡
      (FreeDep.mapSpec (m q) _ second).parts.1 :=
  sameVisible (S := alternatives) (Q := fun _ => Unit)
    (fun _ => ()) (fun _ bit => bit) (fun _ => some false)
    (fun _ => .yes false) (fun _ => .refl)
    (anticipates p) ((anticipates q).parts.2 (q false) .refl) .refl

end AdmissionChoice

namespace GuardedCall
open Container FixedProvider

private def authorize : (a : bits.Shape) → Dec (target.Pre a)
  | false => .yes ()
  | true => .no fun h => h

/-- This decision can be executed uniformly even though noAdmissionTree refutes
the structural permission premise for the lowered caller. -/
def decided (p : Section bits) :
    FreeDep (along target p) (fun b => b ≡ false) ((caller true).subst twice) :=
  FreeDep.mapSpec (useDecision (S := target) authorize p) _ (linked p (conforms p))

def forbiddenRejected : authorize true ≡ .no (fun h => h) := .refl

end GuardedCall

/-- info: 'PreludeTests.Containers.mapRoundPost' does not depend on any axioms -/
#guard_msgs in
#print axioms mapRoundPost

/-- info: 'PreludeTests.Containers.liftRoundPost' does not depend on any axioms -/
#guard_msgs in
#print axioms liftRoundPost

/-- info: 'PreludeTests.Containers.mapTransLift' does not depend on any axioms -/
#guard_msgs in
#print axioms mapTransLift

/-- info: 'Prelude.Container.Hom.natural' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.Hom.natural

end PreludeTests.Containers
