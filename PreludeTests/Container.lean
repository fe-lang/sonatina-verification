import Prelude

set_option autoImplicit false
set_option genInjectivity false

open Prelude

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
theorem mapAcrossUniverses : (pair.map (fun n => Fin n) values).2 true = Fin 11 := rfl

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

theorem mixedSumRoundTrip : Container.sumOut mixed = .inr ⟨(), fun _ => 23⟩ := rfl

-- The round trips of the sum and of the composite hold definitionally at arbitrary extensions.
theorem sumRoundTrip (x : pair.Ext Nat) :
    (Container.sumIso (C := sequence) (D := pair)).inv
      ((Container.sumIso (C := sequence) (D := pair)).to (.inr x)) = .inr x := rfl

theorem sumRoundTripBack (n : Nat) (f : Fin n → Nat) :
    (Container.sumIso (C := sequence) (D := pair)).to
      ((Container.sumIso (C := sequence) (D := pair)).inv ⟨.inl n, fun i => f i.down⟩) =
      ⟨.inl n, fun i => f i.down⟩ := rfl

theorem compRoundTrip (x : sequence.Ext (sequence.Ext Nat)) :
    (Container.compIso (C := sequence) (D := sequence)).inv
      ((Container.compIso (C := sequence) (D := sequence)).to x) = x := rfl

theorem compRoundTripBack (x : (sequence.comp sequence).Ext Nat) :
    (Container.compIso (C := sequence) (D := sequence)).to
      ((Container.compIso (C := sequence) (D := sequence)).inv x) = x := rfl

/-- An agreement between two extensions that are not syntactically equal. -/
theorem addZero (f : Bool → Nat) :
    Container.Ext.Agreement pair (⟨(), f⟩ : pair.Ext Nat) ⟨(), fun b => f b + 0⟩ :=
  ⟨rfl, fun _ => rfl⟩

-- Evidence at each position moves along a composed agreement into a dependent payload.
theorem allValue (f : Bool → Nat) (b : Bool) :
    (((addZero f).trans (addZero _)).all (fun n => Fin (n + 1))
      (fun i => ⟨0, Nat.zero_lt_succ (f i)⟩) b).val = 0 := rfl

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

theorem pickRun : pick.run echo = Nat := rfl

def twice : (A : Type) → Container.Impl (each A) all :=
  fun A a => .request ⟨A, a⟩ fun b => .request ⟨A, b⟩ .pure

def joined : Container.Impl all all := Container.Impl.copair twice

theorem joinedRun (A : Type) (a : A) : joined.run echo ⟨A, a⟩ = a := rfl

theorem substituted (A : Type) (a : A) :
    (joined.trans joined).run echo ⟨A, a⟩ = joined.run (joined.run echo) ⟨A, a⟩ :=
  Container.Impl.runTrans joined joined echo ⟨A, a⟩

theorem inclusion (A : Type) :
    (Container.Hom.inj each A).trans (Container.Hom.copair (Container.Hom.inj each)) =
      Container.Hom.inj each A := rfl

/-- A specification with its admissions in `Type 1`. An admission is a type, and the response
of a call is equal to the value of its shape. -/
def echoSpec : Container.DepPoly all where
  Pre _ := Type
  Post a _ response := PLift (response = a.2)

def echoEvidence : Container.Evidence echoSpec echo := fun _ _ => ⟨rfl⟩

/-- Each response is the shape of the next call, and the evidence composes the two
equalities. -/
def twiceDep (A : Type) (a : A) :
    Container.FreeDep echoSpec (fun b => PLift (b = a)) (twice A a) :=
  .request Nat fun _ first => .request Unit fun _ second => .pure ⟨second.down.trans first.down⟩

theorem twiceDepRun (A : Type) (a : A) : (twiceDep A a).run echoEvidence = ⟨rfl⟩ := rfl

/-- A bind passes the evidence of the first computation to the second computation. -/
def boundDep (A : Type) (a : A) :
    Container.FreeDep echoSpec (fun b => PLift (b = a)) ((twice A a).bind (twice A)) :=
  (twiceDep A a).bind fun b same =>
    Eq.rec (motive := fun c _ => Container.FreeDep echoSpec (fun d => PLift (d = c)) (twice A b))
      (twiceDep A b) same.down

theorem boundDepRun (A : Type) (a : A) : (boundDep A a).run echoEvidence = ⟨rfl⟩ := rfl

theorem movedDepRun (A : Type) (a : A) :
    (((boundDep A a).bind (f := Container.Free.pure) (fun _ same => .pure same)).reindex
        (Container.Free.bindPure ((twice A a).bind (twice A)))
        |>.run echoEvidence) = ⟨rfl⟩ := rfl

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
  ⟨fun _ => Type, fun a _ response => PLift (response = a)⟩

def twiceLift (A : Type) : Container.ImplDep (eachSpec A) echoSpec (twice A) :=
  fun _ _ => .request Nat fun _ first => .request Unit fun _ second =>
    .pure ⟨second.down.trans first.down⟩

/-- The lift of the copairing, and the lift of its composite with itself. -/
def joinedLift : Container.ImplDep (Container.DepPoly.sigma eachSpec) echoSpec joined :=
  Container.ImplDep.copair twiceLift

theorem composedRun (A : Type) (a : A) :
    (joinedLift.trans (t := echoSpec) joinedLift).run echoEvidence ⟨A, a⟩ Nat = ⟨rfl⟩ := rfl

/-- info: 'Prelude.Container.FreeDep.runSubst' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.FreeDep.runSubst

/-- info: 'Prelude.Container.ImplDep.runTrans' does not depend on any axioms -/
#guard_msgs in
#print axioms Container.ImplDep.runTrans

/-- An implementation without a call, over the polynomial with no shape in `Type 1`. Its lift
needs no evidence of a provider. -/
def still (A : Type) : Container.Impl (each A) Container.zero.{1, 0} := fun a => .pure a

theorem stillRun (A : Type) (a : A) : (still A).run Container.Section.zero a = a := rfl

def stillLift (A : Type) :
    Container.ImplDep (eachSpec A) Container.DepPoly.zero.{1, 0, 0, 0} (still A) :=
  fun _ _ => .pure ⟨rfl⟩

theorem stillLiftRun (A : Type) (a : A) :
    (stillLift A).run (Container.Evidence.zero _) a Nat = ⟨rfl⟩ := rfl

/-- The implementation has evidence for the specification that admits no call. -/
def stillReturns (A : Type) (a : A) :
    Container.FreeDep (Container.DepPoly.noCall.{1, 0, 0, 0} Container.zero)
      (fun i => PLift (a = i)) ((still A) a) := .pure ⟨rfl⟩

/-- The returned value has the condition of the evidence. -/
theorem stillReturned (A : Type) (a : A) : a = (stillReturns A a).returned.value :=
  (stillReturns A a).returned.result.down

/-- A computation that makes no call gives its value to the continuation. -/
theorem stillBind (A : Type) (a : A) (k : A → Container.Free Container.zero.{1, 0} Nat) :
    Container.Free.Agreement (((still A) a).bind k) (k a) := (stillReturns A a).returnedBind k

theorem stillBindRun (A : Type) (a : A) (n : Nat) :
    (Eq.rec (motive := fun k _ => Fin (k + 1)) ⟨n, Nat.lt_succ_self _⟩
      (((stillBind A a fun _ => .pure n).trans (.pure rfl)).run
        (f := Container.Section.zero) (fun _ => rfl))).val = n := rfl

/-- The run of the two calls along the evidence: each response is the value of its shape. -/
def twiceRuns (A : Type) (a : A) : Container.FreeDep.Runs (twice A a) (twiceDep A a) a :=
  ⟨a, ⟨rfl⟩, a, ⟨rfl⟩, ⟨⟨rfl⟩⟩⟩

-- The condition at the result of that run is the composite of its two equalities.
theorem twiceAtRun (A : Type) (a : A) :
    Container.FreeDep.atRun (twice A a) (twiceDep A a) (twiceRuns A a) = ⟨rfl⟩ := rfl

-- The evidence of the runs, with the provider, gives that run.
theorem twiceOwnRun (A : Type) (a : A) :
    (Container.FreeDep.own (twice A a) (twiceDep A a)).run echoEvidence = twiceRuns A a := rfl

/-- The specification of the implementation, from the specification of its calls. Its
precondition is one level above its postcondition. -/
def twiceSpec (A : Type) : Container.DepPoly.{0, 0, 1, 0} (each A) := (twice A).spec echoSpec

-- The implementation is verified for its specification. The run of that lift with the
-- provider is the run along the witness, for an arbitrary witness.
theorem twiceSpecRun (A : Type) (a : A) (pre : (twiceSpec A).Pre a) :
    ((twice A).specDep echoSpec).run echoEvidence a pre = ⟨a, ⟨rfl⟩, a, ⟨rfl⟩, ⟨⟨rfl⟩⟩⟩ := rfl

-- A specification with a lift of the implementation maps to it: the run along the witness
-- of the lift has the postcondition of that specification.
theorem twiceSpecPost (A : Type) (a : A) :
    (Container.Impl.specMap (twiceLift A) a Nat).2 a ⟨a, ⟨rfl⟩, a, ⟨rfl⟩, ⟨⟨rfl⟩⟩⟩ = ⟨rfl⟩ := rfl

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

theorem mapRoundPost (f : P.Map Q) (g : Q.Cartesian T) (a : C.Shape) (pre : P.Pre a)
    (o : C.Pos a) (post : T.Post a (g a (f a pre).1).1 o) :
    ((f.trans g.toMap).toImplDep.toMap a pre).2 o post =
      (f a pre).2 o (((g a (f a pre).1).2 o).to post) := rfl

theorem liftRoundPost (h : ImplDep P Q (Impl.id C)) (a : C.Shape) (pre : P.Pre a)
    (o : C.Pos a) (post : Q.Post a (h a pre).parts.1 o) :
    ((h.toMap.toImplDep a pre).parts.2 o post).result = ((h a pre).parts.2 o post).result := rfl

theorem mapTransLift (f : P.Map Q) (g : Q.Map T) (a : C.Shape) (pre : P.Pre a)
    (o : C.Pos a) (post : T.Post a (g a (f a pre).1).1 o) :
    ((f.toImplDep.trans g.toImplDep a pre).parts.2 o post).result =
      ((f.trans g).toImplDep.toMap a pre).2 o post := rfl

end SpecificationMaps

section OneCall

open Container
universe a b c d i j k n
variable {C : Container.{s,p}} {D : Container.{a,b}} {E : Container.{c,d}}
  {A : DepPoly.{s,p,i,j} C} {B : DepPoly.{a,b,k,n} D} (l : Hom C D)

/-- Both presentations retain the admission and the whole decoder. -/
theorem recoverAction (act : l.Lift A B) :
    (l.ofDemandMap (l.demandMap act) = act) ∧ ((l.toImplDep act).action = act) :=
  ⟨rfl, rfl⟩

theorem recoverMap (m : (l.demand A).Map B) (t : D.Shape) (h : (l.demand A).Pre t) :
    l.demandMap (l.ofDemandMap m) t h = m t h := by
  obtain ⟨_, _, e⟩ := h
  cases e
  rfl

/-- Demanding through the composite or through its factors gives the
same witness at the caller, in either direction of the comparison. -/
theorem nestedDemand (m : Hom D E) {g : Section E}
    (direct : Evidence ((l.trans m).demand A) g)
    (staged : Evidence (m.demand (l.demand A)) g) :
    ((l.trans m).ofDemand (Evidence.map (l.demandTrans m A) staged) =
      l.ofDemand (m.ofDemand staged)) ∧
    (l.ofDemand (m.ofDemand (Evidence.map (l.demandTransInv m A) direct)) =
      (l.trans m).ofDemand direct) :=
  ⟨rfl, rfl⟩

end OneCall

namespace Permission
open Container

private def forbidden : DepPoly identity := DepPoly.noCall identity
private def ask := Free.call (C := identity) ()

/-- The provider has no obligations, even at the issue the caller wants to send. -/
def conforms (p : Section identity) : Evidence forbidden p := fun _ a => nomatch a

def witness : (p : Section identity) × Evidence forbidden p :=
  ⟨fun _ => (), conforms _⟩

theorem everyRunOK (p : Section identity) : ask.run p = () := rfl

def byGraph (p : Section identity) : FreeDep p.graph (fun x => PLift (x = ())) ask :=
  FixedProvider.ofRun p ask ⟨everyRunOK p⟩

/-- Observing the expected result supplies no permission to issue the call. -/
def noAdmission (h : FreeDep forbidden (fun x => PLift (x = ())) ask) : Empty :=
  nomatch h.parts.1

end Permission

namespace GuardedCall
open Container Container.FixedProvider

/-- Only the query false is permitted. Its abstract answer must be false. -/
private abbrev bits : Container := ⟨Bool, fun _ => Bool⟩
private def allowed (b : Bool) : Type := if b then Empty else Unit
private def source : DepPoly bits := ⟨allowed, fun _ _ b => PLift (b = false)⟩
private def target : DepPoly bits := ⟨allowed, fun _ _ _ => Unit⟩

def conforms (p : Section bits) : Evidence target p := fun _ _ => ()

def inhabited : (p : Section bits) × Evidence target p := ⟨fun _ => true, conforms _⟩

/-- Both paths return false. Only one makes the forbidden request. -/
def caller (guard : Bool) : Free bits Bool :=
  .request false fun b =>
    if b == guard then .request true fun _ => .pure false else .pure false

def verified : FreeDep source (fun b => PLift (b = false)) (caller true) :=
  .request () fun b h => by
    cases h.down
    exact .pure ⟨rfl⟩

/-- Two identical queries implement the constant false by taking their XOR. -/
def twice : Impl bits bits
  | false => .request false fun a => .request false fun b => .pure (a ^^ b)
  | true => .request true .pure

/-- Each operation separately passes both the permission and fixed-result checks. -/
def separate : (a : bits.Shape) → (h : source.Pre a) →
    FreeDep target (fun _ => Unit) (twice a) ×
    ((p : Section bits) → Evidence target p → source.Post a h ((twice a).run p))
  | false, _ => ⟨.request () fun _ _ => .request () fun _ _ => .pure (), fun p _ => by
    change PLift ((p false ^^ p false) = false)
    cases p false <;> exact ⟨rfl⟩⟩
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
    FreeDep (along target p) (fun b => PLift (b = false)) ((caller true).subst twice) :=
  lower implementation (fun _ good => FreeDep.mapSpec (specialize good) _ verified) p e

/-- Reversing the guard preserves the answer and always reaches the forbidden request. -/
theorem sameResult (p : Section bits) : ((caller false).subst twice).run p = false := by
  refine (Free.runSubst twice p (caller false)).trans ?_
  unfold caller
  rw [Free.run]
  split <;> rfl

def rejected (p : Section bits) (h : FreeDep (along target p) (fun b => PLift (b = false))
    ((caller false).subst twice)) : Empty := by
  have bad := (h.parts.2 (p false) ⟨rfl⟩).parts.2 (p false) ⟨rfl⟩
  cases hp : p false <;> rw [hp] at bad <;> exact bad.parts.1

end GuardedCall

namespace Permission
open Container

/-- Restricting replies to a provider never creates the missing admission. -/
def stillForbidden (p : Section identity)
    (h : FreeDep (FixedProvider.along forbidden p) (fun x => PLift (x = ())) ask) : Empty :=
  nomatch h.parts.1

end Permission

namespace AdmissionChoice
open Container Container.FixedProvider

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
    Evidence alternatives zero × Evidence alternatives echo × PLift (zero false = echo false) ×
    PLift ((anticipates zero).parts.1 ≠ (anticipates echo).parts.1) :=
  ⟨fun _ _ => (), fun _ _ => (), ⟨rfl⟩, ⟨fun h => nomatch (show false = true from h)⟩⟩

/-- The same computation also has a proof with provider-independent admissions. -/
def uniform : FreeDep alternatives (fun _ => Unit) queries :=
  .request false fun _ _ => .request false fun _ _ => .pure ()

/-! Choosing an admission at a visible request. -/

universe w z v v' z'
variable {C : Container.{s,p}} {S : DepPoly.{s,p,w,z} C} {α : Type u} {Q : α → Type v}

/-- If a request is reached, its existing admission rules out a negative decision. -/
private structure Chosen {A : Type w} (d : Dec A) where
  val : A
  eq : d = .yes val

private def choose {A : Type w} : (d : Dec A) → A → Chosen d
  | .yes h, _ => ⟨h, rfl⟩
  | .no refute, h => (refute h).elim

/-- The specialized reply only identifies the answer. Changing the admission preserves it. -/
private def useDecision (d : (a : C.Shape) → Dec (S.Pre a)) (f : Section C) :
    (along S f).Map (along S f) :=
  fun a h => ⟨(choose (d a) h).val, fun _ same => same⟩

/-- The executable choice is d a alone. The continuation uses the same decision procedure. -/
theorem atRequest (d : (a : C.Shape) → Dec (S.Pre a)) {f : Section C}
    {a : C.Shape} {k : C.Pos a → Free C α}
    (h : FreeDep (along S f) Q (.request a k)) :
    let m := useDecision d f
    let step := (FreeDep.mapSpec m _ h).parts
    (d a = .yes step.1) ∧ (∀ (i : C.Pos a) (e : PLift (f a = i)),
      step.2 i e = FreeDep.mapSpec m (k i) (h.parts.2 i e)) :=
  ⟨(choose (d a) h.parts.1).eq, fun _ _ => rfl⟩

/-- Equal issues give equal choices even if the providers, proofs and continuations differ. -/
theorem sameChoice {β : Type v'} {P : β → Type z'} (d : (a : C.Shape) → Dec (S.Pre a))
    {f g : Section C} {a : C.Shape} {k : C.Pos a → Free C α} {l : C.Pos a → Free C β}
    (h : FreeDep (along S f) Q (.request a k)) (h' : FreeDep (along S g) P (.request a l)) :
    (FreeDep.mapSpec (useDecision d f) _ h).parts.1 =
      (FreeDep.mapSpec (useDecision d g) _ h').parts.1 :=
  let read : Dec (S.Pre a) → S.Pre a
    | .yes x => x
    | .no refute => (refute h.parts.1).elim
  congrArg read ((atRequest d h).1.symm.trans (atRequest d h').1)

/-- Replacing admissions preserves the computed dependent result, including witness data. -/
theorem runDecision (d : (a : C.Shape) → Dec (S.Pre a)) {f : Section C}
    {x : Free C α} (h : FreeDep (along S f) Q x) :
    (FreeDep.mapSpec (useDecision d f) x h).run (actual S f) = h.run (actual S f) :=
  FreeDep.runMapSpec (useDecision d f) (actual S f) _ h

universe obs act

/-- Only the projected action of a positive decision is executable. -/
private def action {B : Type act} (emit : (a : C.Shape) → S.Pre a → B) (a : C.Shape) :
    Dec (S.Pre a) → Option B
  | .yes h => some (emit a h)
  | .no _ => none

/-- Distinct internal requests can have the same visible inputs. A policy that
agrees with the projected decision on every input gives them the same action. -/
theorem sameVisible {V : Type obs} {B : Type act} (view : C.Shape → V)
    (emit : (a : C.Shape) → S.Pre a → B) (policy : V → Option B)
    (d : (a : C.Shape) → Dec (S.Pre a))
    (agrees : ∀ a : C.Shape, policy (view a) = action (S := S) emit a (d a))
    {f g : Section C} {a b : C.Shape} {k : C.Pos a → Free C α} {l : C.Pos b → Free C α}
    (h : FreeDep (along S f) Q (.request a k)) (j : FreeDep (along S g) Q (.request b l))
    (same : view a = view b) :
    emit a (FreeDep.mapSpec (useDecision d f) _ h).parts.1 =
      emit b (FreeDep.mapSpec (useDecision d g) _ j).parts.1 :=
  let left := (agrees a).trans (congrArg (action (S := S) emit a) (atRequest d h).1)
  let right := (agrees b).trans (congrArg (action (S := S) emit b) (atRequest d j).1)
  Option.some.inj (left.symm.trans ((congrArg policy same).trans right))

/-- Each provider sees its own replies, but the first choice can be made before either. -/
theorem beforeLink (p : Section GuardedCall.bits) :
    (FreeDep.mapSpec (useDecision (S := alternatives) (fun _ => .yes false) p)
      _ (anticipates p)).parts.1 = false := rfl

/-- Replacing the admission can change data that reads the old proof. -/
theorem changed (h : (anticipates echo).parts.1 = false) : False := nomatch h

/-- If the tag is hidden, selecting it as the emitted bit cannot factor through
the unit view. The decision is still independent of the provider. -/
theorem noVisiblePolicy (policy : Unit → Option Bool)
    (ok : ∀ a : GuardedCall.bits.Shape, policy () =
      action (S := alternatives) (fun _ bit => bit) a (.yes a)) : False :=
  let bad : false = true := Option.some.inj ((ok false).symm.trans (ok true))
  nomatch bad

/-- The constant policy works for both tags, even under different providers. -/
theorem ignoreTag (p q : Section GuardedCall.bits) :
    let m := useDecision (S := alternatives) (fun _ => .yes false)
    let second := (anticipates q).parts.2 (q false) ⟨rfl⟩
    (FreeDep.mapSpec (m p) _ (anticipates p)).parts.1 =
      (FreeDep.mapSpec (m q) _ second).parts.1 :=
  sameVisible (S := alternatives) (Q := fun _ => Unit)
    (fun _ => ()) (fun _ bit => bit) (fun _ => some false)
    (fun _ => .yes false) (fun _ => rfl)
    (anticipates p) ((anticipates q).parts.2 (q false) ⟨rfl⟩) rfl

end AdmissionChoice

namespace GuardedCall
open Container Container.FixedProvider

private def authorize : (a : bits.Shape) → Dec (target.Pre a)
  | false => .yes ()
  | true => .no fun h => h

/-- This decision can be executed uniformly even though noAdmissionTree refutes
the structural permission premise for the lowered caller. -/
def decided (p : Section bits) :
    FreeDep (along target p) (fun b => PLift (b = false)) ((caller true).subst twice) :=
  FreeDep.mapSpec (AdmissionChoice.useDecision (S := target) authorize p) _ (linked p (conforms p))

theorem forbiddenRejected : authorize true = .no (fun h => h) := rfl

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
