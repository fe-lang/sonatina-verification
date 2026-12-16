import Prelude.Container.Free
import Prelude.Container.Action

/-!
# Verified computations and implementations

Evidence that a computation satisfies a specification of its interface, and verified
implementations. This is Aberlé's `FreeDep` with `>>=Dep`, `FreeDep⇒`, `∘Dep`, and `compDep`.
The evidence has a witness of the precondition at each call. Its continuation receives the
evidence of the postcondition of the response, for that witness. A run with a provider that
satisfies the specification gives the evidence at the returned value.

The evidence of a composite is indexed by the composite of the implementations, so the
composition of evidence follows the constructors of the composition of implementations.

A computation has runs along its evidence: a run has a response of each call with its
postcondition, and the result. An implementation has a specification from a specification of
its calls. A witness of its precondition has a witness of the precondition of each call that a
run can make, and its postcondition has the runs along that witness. The implementation is
verified for it, and each specification with a lift of the implementation maps to it. -/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' s'' p'' u v w z w' z' w'' z'' u' v' i

namespace Prelude.Container

/-- Evidence of `Q` at each value that a computation returns, with the specification `r` as
the assumption on each call. Its constructors follow the constructors of the computation. The
universe levels of the specification and of `Q` are independent. -/
inductive FreeDep {C : Container.{s, p}} (r : DepPoly.{s, p, w, z} C) {α : Type u}
    (Q : α → Type v) : Free C α → Type (max s p u v w z) where
  /-- The evidence at a returned value. -/
  | pure {value : α} (result : Q value) : FreeDep r Q (.pure value)
  /-- A witness of the precondition of a call, and the evidence of the continuation at each
  response, which receives the evidence of the postcondition for that witness. -/
  | request {shape : C.Shape} {next : C.Pos shape → Free C α} (pre : r.Pre shape)
      (verified : (i : C.Pos shape) → r.Post shape pre i → FreeDep r Q (next i)) :
      FreeDep r Q (.request shape next)

namespace FreeDep

variable {C : Container.{s, p}} {r : DepPoly.{s, p, w, z} C} {α : Type u} {β : Type u'}
  {Q : α → Type v} {R : β → Type v'}

/-- One call with a witness of its precondition. The response has the evidence of its
postcondition. -/
def call (a : C.Shape) (pre : r.Pre a) : FreeDep r (r.Post a pre) (Free.call a) :=
  .request pre (fun _ post => .pure post)

/-- The type of the evidence at a returned value. -/
def ResultAt (Q : α → Type v) : Free C α → Type v
  | .pure a => Q a
  | .request _ _ => PUnit

/-- The evidence at a returned value. -/
def result {x : Free C α} (h : FreeDep r Q x) : ResultAt Q x :=
  FreeDep.casesOn (motive := fun x _ => ResultAt Q x) h (fun q => q) (fun _ _ => ⟨⟩)

/-- The type of the two parts of the evidence at a call. -/
def PartsAt (r : DepPoly.{s, p, w, z} C) (Q : α → Type v) :
    Free C α → Type (max s p u v w z)
  | .pure _ => PUnit
  | .request a k => r.act a (fun i => FreeDep r Q (k i))

/-- The witness of the precondition of a call, and the evidence of its continuation. -/
def parts {x : Free C α} (h : FreeDep r Q x) : PartsAt r Q x :=
  FreeDep.casesOn (motive := fun x _ => PartsAt r Q x) h (fun _ => ⟨⟩)
    (fun pre verified => ⟨pre, verified⟩)

/-- Continue each returned value with a verified computation that receives the evidence at
that value. -/
def bind {f : α → Free C β} : {x : Free C α} → FreeDep r Q x →
    ((a : α) → Q a → FreeDep r R (f a)) → FreeDep r R (x.bind f)
  | .pure a, h, k => k a h.result
  | .request _ _, h, k =>
      let p := h.parts
      .request p.1 (fun i post => (p.2 i post).bind k)

/-- The evidence at the value that a run returns. The provider gives the evidence of each
postcondition. -/
def run {provider : Section C} (e : Evidence r provider) :
    {x : Free C α} → FreeDep r Q x → Q (x.run provider)
  | .pure _, h => h.result
  | .request a k, h =>
      let p := h.parts
      run e (x := k (provider a)) (p.2 (provider a) (e a p.1))

/-- The run of a bind gives the evidence of the run of the continuation, across the identity
of the two returned values. -/
def runBind {provider : Section C} (e : Evidence r provider) {f : α → Free C β}
    (k : (a : α) → Q a → FreeDep r R (f a)) : {x : Free C α} → (h : FreeDep r Q x) →
    Identity.transport R (Free.runBind provider f x) ((h.bind k).run e) ≡
      (k (x.run provider) (h.run e)).run e
  | .pure _, _ => .refl
  | .request a next, h =>
      let p := h.parts
      runBind e k (x := next (provider a)) (p.2 (provider a) (e a p.1))

/-- A computation has evidence for the graph of a provider: it returns the value of its run
with that provider. -/
def graph (f : Section C) : (x : Free C α) → FreeDep f.graph (fun b => x.run f ≡ b) x
  | .pure _ => .pure .refl
  | .request a k =>
      .request ⟨⟩ fun _ same =>
        Identity.ind (fun j _ => FreeDep f.graph (fun b => (k (f a)).run f ≡ b) (k j))
          (graph f (k (f a))) same

/-- Evidence for the specification that admits no call gives the value that the computation
returns. The computation agrees with the computation that returns that value, and the value
has the condition. -/
def returned {x : Free C α} (h : FreeDep (DepPoly.noCall.{s, p, w, z} C) Q x) :
    (value : α) × (Free.Agreement x (.pure value) × Q value) :=
  FreeDep.casesOn
    (motive := fun x _ => (value : α) × (Free.Agreement x (.pure value) × Q value)) h
    (fun {value} q => ⟨value, .pure .refl, q⟩)
    (fun pre _ => nomatch pre)

/-- A computation that makes no call gives its value to the continuation. -/
def returnedBind {x : Free C α} (h : FreeDep (DepPoly.noCall.{s, p, w, z} C) Q x)
    (k : α → Free C β) : Free.Agreement (x.bind k) (k h.returned.1) :=
  h.returned.2.1.bind (fun i => .refl (k i))

/-- Evidence moves along an agreement of computations. An identity of two returned values
moves the evidence at the first value to the second value. -/
def reindex {x y : Free C α} (agree : Free.Agreement x y) : FreeDep r Q x → FreeDep r Q y :=
  Free.Agreement.casesOn (motive := fun x y _ => FreeDep r Q x → FreeDep r Q y) agree
    (fun {_ _} same h => .pure (Identity.transport Q same h.result))
    (fun _ {_ _} next h =>
      let p := h.parts
      .request p.1 (fun i post => reindex (next i) (p.2 i post)))

/-- The run of moved evidence is the evidence of the first run, across the identity of the
two returned values. -/
def runReindex {provider : Section C} (e : Evidence r provider) {x y : Free C α}
    (agree : Free.Agreement x y) : (h : FreeDep r Q x) →
      Identity.transport Q (agree.run (Homotopy.refl provider)) (h.run e) ≡
        (h.reindex agree).run e :=
  Free.Agreement.casesOn
    (motive := fun x _ agree => (h : FreeDep r Q x) →
      Identity.transport Q (agree.run (Homotopy.refl provider)) (h.run e) ≡
        (h.reindex agree).run e)
    agree
    (fun {_ _} _ _ => .refl)
    (fun a {_ _} next h =>
      let p := h.parts
      (Identity.cong
        (fun path => Identity.transport Q path ((p.2 (provider a) (e a p.1)).run e))
        (Identity.transRefl ((next (provider a)).run (Homotopy.refl provider)))).trans
        (runReindex e (next (provider a)) (p.2 (provider a) (e a p.1))))

/-- Read the witness of a reindexed proof back at its original result. -/
def runReindexBack {provider : Section C} (e : Evidence r provider) {x y : Free C α}
    (agree : Free.Agreement x y) (h : FreeDep r Q x) :
    Identity.transport Q (agree.symm.run (Homotopy.refl provider))
      ((h.reindex agree).run e) ≡ h.run e :=
  (Identity.cong₂ (Identity.transport Q) (agree.runSymm provider)
    (runReindex e agree h).symm).trans (Identity.transportSymm Q _ _)

/-- The runs of a computation along its evidence. A run of a returned value is the identity of
that value and the result. A run of a call has a response with its postcondition, and a run of
the continuation at that response. -/
def Runs : (x : Free C α) → FreeDep r Q x → α → Type (max p z u)
  | .pure a, _, o => ULift.{max p z} (a ≡ o)
  | .request s k, h, o =>
      (i : C.Pos s) × (post : r.Post s h.parts.1 i) × Runs (k i) (h.parts.2 i post) o

/-- A run under the graph of a provider ends at the value of running the computation on it. -/
def graphResult (f : Section C) : (x : Free C α) → (h : FreeDep f.graph Q x) →
    {o : α} → Runs x h o → x.run f ≡ o
  | .pure _, _, _, run => run.down
  | .request _ k, h, _, ⟨i, same, tail⟩ =>
      (Identity.cong (fun v => (k v).run f) same).trans
        (graphResult f (k i) (h.parts.2 i same) tail)

/-- The condition at the result of a run along the evidence. -/
def atRun : (x : Free C α) → (h : FreeDep r Q x) → {o : α} → Runs x h o → Q o
  | .pure _, h, _, e => Identity.transport Q e.down h.result
  | .request _ k, h, _, ⟨i, post, tail⟩ => atRun (k i) (h.parts.2 i post) tail

/-- The evidence of another condition, from a map of the conditions. -/
def mapQ {Q' : α → Type v'} (g : (a : α) → Q a → Q' a) :
    (x : Free C α) → FreeDep r Q x → FreeDep r Q' x
  | .pure a, h => .pure (g a h.result)
  | .request _ k, h =>
      match h.parts with
      | ⟨pre, verified⟩ => .request pre fun i post => mapQ g (k i) (verified i post)

/-- Evidence under a mapped specification on the calls of a computation. -/
def mapSpec {r' : DepPoly.{s, p, w', z'} C} (m : r.Map r') :
    (x : Free C α) → FreeDep r Q x → FreeDep r' Q x
  | .pure _, h => .pure h.result
  | .request a k, h =>
      match h.parts with
      | ⟨pre, verified⟩ =>
          match m a pre with
          | ⟨pre', back⟩ =>
              .request pre' fun i post => mapSpec m (k i) (verified i (back i post))

private def ownAux {T : α → Type (max p z u)} : (x : Free C α) → (h : FreeDep r Q x) →
    ({o : α} → Runs x h o → T o) → FreeDep r T x
  | .pure _, _, f => .pure (f ⟨.refl⟩)
  | .request _ k, h, f =>
      let p := h.parts
      .request p.1 fun i post =>
        ownAux (k i) (p.2 i post) (fun run => f ⟨i, post, run⟩)

/-- A computation with evidence has the evidence of its own runs. -/
def own : (x : Free C α) → (h : FreeDep r Q x) → FreeDep r (fun o => Runs x h o) x :=
  fun x h => ownAux x h _root_.id

/-- The runs do not use the condition at the result. -/
def runsOfMap {Q' : α → Type v'} (g : (a : α) → Q a → Q' a) :
    (x : Free C α) → (h : FreeDep r Q x) → {o : α} → Runs x (mapQ g x h) o → Runs x h o
  | .pure _, _, _, e => e
  | .request _ k, h, _, t => ⟨t.1, t.2.1, runsOfMap g (k t.1) (h.parts.2 t.1 t.2.1) t.2.2⟩

/-- Keep the admissions and discard the result witness. -/
def admit (x : Free C α) (h : FreeDep r Q x) : FreeDep r (fun _ => PUnit.{1}) x :=
  mapQ (fun _ _ => PUnit.unit) x h

/-- Any path through those admissions recovers its original result witness. -/
def resume (x : Free C α) (h : FreeDep r Q x) {o : α} (path : Runs x (admit x h) o) : Q o :=
  atRun x h (runsOfMap (fun _ _ => PUnit.unit) x h path)

private def runResumeAux {provider : Section C} (e : Evidence r provider)
    {T : α → Type (max p z u)} :
    (x : Free C α) → (h : FreeDep r Q x) →
    (pack : {o : α} → Runs x (admit x h) o → T o) →
    (read : {o : α} → T o → Q o) →
    ({o : α} → (path : Runs x (admit x h) o) → read (pack path) ≡ resume x h path) →
    read ((ownAux x (admit x h) pack).run e) ≡ h.run e
  | .pure _, _, _, _, law => law ⟨.refl⟩
  | .request a k, h, pack, read, law =>
    let i := provider a
    let post := e a h.parts.1
    runResumeAux e (k i) (h.parts.2 i post)
      (fun rest => pack ⟨i, post, rest⟩) read (fun rest => law ⟨i, post, rest⟩)

/-- Following the provider's actual path recovers exactly the evidence it computed. -/
def runResume {provider : Section C} (e : Evidence r provider) (x : Free C α) (h : FreeDep r Q x) :
    resume x h ((own x (admit x h)).run e) ≡ h.run e :=
  runResumeAux e x h _root_.id (fun path => resume x h path) (fun _ => .refl)

end FreeDep

/-- The dependent lift of an implementation. For each shape and each witness of its
precondition in `r`, the computation gives the postcondition of its response, with `t` as the
assumption on the calls. An implementation with its lift is a verified implementation. -/
def ImplDep {C : Container.{s, p}} {D : Container.{s', p'}} (r : DepPoly.{s, p, w, z} C)
    (t : DepPoly.{s', p', w', z'} D) (f : Impl C D) : Type (max s p s' p' w z w' z') :=
  (a : C.Shape) → (pre : r.Pre a) → FreeDep t (r.Post a pre) (f a)

section OneCall

variable {C : Container.{s, p}} {D : Container.{s', p'}}
  {A : DepPoly.{s, p, w, z} C} {B : DepPoly.{s', p', w', z'} D}

/-- A verified one-call implementation issues the selected request and
returns the decoded reply with its proof. -/
def Hom.toImplDep (l : Hom C D) (act : l.Lift A B) : ImplDep A B l.toImpl :=
  fun a h =>
    let step := act a h
    .request step.admit fun i post => .pure (step.decode i post)

def ImplDep.action {l : Hom C D} (ok : ImplDep A B l.toImpl) : l.Lift A B :=
  fun a h =>
    let step := (ok a h).parts
    ⟨step.1, fun i post => (step.2 i post).result⟩

end OneCall

/-- A specification map verifies the identity implementation, which makes one call. The call
has the mapped witness, and the response has the evidence that the map takes back. -/
def DepPoly.Map.toImplDep {C : Container.{s, p}} {P : DepPoly.{s, p, w, z} C}
    {Q : DepPoly.{s, p, w', z'} C} (f : P.Map Q) : ImplDep P Q (Impl.id C) :=
  (Hom.id C).toImplDep f

/-- The admission and response map of a verified identity implementation. -/
def ImplDep.toMap {C : Container.{s, p}} {P : DepPoly.{s, p, w, z} C}
    {Q : DepPoly.{s, p, w', z'} C} (f : ImplDep P Q (Impl.id C)) : P.Map Q :=
  ImplDep.action (l := Hom.id C) f

namespace FreeDep

variable {C : Container.{s, p}} {D : Container.{s', p'}} {r : DepPoly.{s, p, w, z} C}
  {t : DepPoly.{s', p', w', z'} D} {α : Type u} {Q : α → Type v} {g : Impl C D}

/-- Replace each call with its verified implementation. -/
def subst (gg : ImplDep r t g) : {x : Free C α} → FreeDep r Q x → FreeDep t Q (x.subst g)
  | .pure _, h => .pure h.result
  | .request a _, h =>
      let p := h.parts
      (gg a p.1).bind (fun i post => (p.2 i post).subst gg)

end FreeDep

namespace ImplDep

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}
  {r : DepPoly.{s, p, w, z} C} {t : DepPoly.{s', p', w', z'} D}
  {v : DepPoly.{s'', p'', w'', z''} E}

/-- The lift of the implementation with one call. -/
def id (r : DepPoly.{s, p, w, z} C) : ImplDep r r (Impl.id C) := FreeDep.call

/-- Composition in traversal order: the calls of the first lift are replaced by the second
lift. -/
def trans {f : Impl C D} {g : Impl D E} (ff : ImplDep r t f) (gg : ImplDep t v g) :
    ImplDep r v (f.trans g) := fun a pre => (ff a pre).subst gg

/-- The lift of a copairing that has a given lift at each index. With `trans`, this is
Aberlé's `compDep`. -/
def copair {ι : Type i} {F : ι → Container.{s, p}} {r : (i : ι) → DepPoly.{s, p, w, z} (F i)}
    {f : (i : ι) → Impl (F i) D} (ff : (i : ι) → ImplDep (r i) t (f i)) :
    ImplDep (DepPoly.sigma r) t (Impl.copair f) := fun a pre => ff a.1 a.2 pre

/-- Lift an implementation backward across a specification map on its caller interface,
preserving the underlying implementation `f` definitionally. -/
def preMap {r' : DepPoly.{s, p, w'', z''} C} (m : r'.Map r) {f : Impl C D}
    (ff : ImplDep r t f) : ImplDep r' t f :=
  fun a pre' =>
    match m a pre' with
    | ⟨pre, back⟩ => FreeDep.mapQ back (f a) (ff a pre)

/-- Lift an implementation forward across a specification map on its callee interface,
preserving the underlying implementation `f` definitionally. -/
def postMap {t' : DepPoly.{s', p', w'', z''} D} (m : t.Map t') {f : Impl C D}
    (ff : ImplDep r t f) : ImplDep r t' f :=
  fun a pre => FreeDep.mapSpec m (f a) (ff a pre)

/-- The evidence of the closed provider that a verified implementation gives. -/
def run {f : Impl C D} (ff : ImplDep r t f) {provider : Section D} (e : Evidence t provider) :
    Evidence r (f.run provider) := fun a pre => (ff a pre).run e

/-- A lift moves along an agreement of implementations. -/
def reindex {f g : Impl C D} (agree : Impl.Agreement f g) (ff : ImplDep r t f) :
    ImplDep r t g := fun a pre => (ff a pre).reindex (agree a)

/-- A provider with evidence is a verified implementation without a call. -/
def ofEvidence {f : Section C} (e : Evidence r f) : ImplDep r t (Impl.ofSection f) :=
  fun a pre => .pure (e a pre)

/-- An implementation is a verified implementation of the graph of the provider that it
gives, with the graph of the provider of its calls as the assumption. -/
def graph (g : Impl C D) (f : Section D) : ImplDep (g.run f).graph f.graph g :=
  fun a _ => FreeDep.graph f (g a)

end ImplDep


namespace FreeDep

variable {C : Container.{s, p}} {D : Container.{s', p'}} {r : DepPoly.{s, p, w, z} C}
  {t : DepPoly.{s', p', w', z'} D} {α : Type u} {Q : α → Type v} {g : Impl C D}

/-- The run of substituted evidence is the run of the evidence with the provider of the
implementation, across the identity of the two returned values. -/
def runSubst (gg : ImplDep r t g) {provider : Section D} (e : Evidence t provider) :
    {x : Free C α} → (h : FreeDep r Q x) →
    Identity.transport Q (Free.runSubst g provider x) ((h.subst gg).run e) ≡ h.run (gg.run e)
  | .pure _, _ => .refl
  | .request a k, h =>
      let p := h.parts
      let first := Free.runBind provider (fun i => (k i).subst g) (g a)
      let second := Free.runSubst g provider (k ((g a).run provider))
      Identity.transportChain Q first second
        (runBind e (fun i post => (p.2 i post).subst gg) (gg a p.1))
        (runSubst gg e (x := k ((g a).run provider))
          (p.2 ((g a).run provider) ((gg a p.1).run e)))

end FreeDep

namespace ImplDep

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}
  {r : DepPoly.{s, p, w, z} C} {t : DepPoly.{s', p', w', z'} D}
  {v : DepPoly.{s'', p'', w'', z''} E}

/-- The evidence of a composite is the evidence of its two stages, across the identity of
the two responses. -/
def runTrans {f : Impl C D} {g : Impl D E} (ff : ImplDep r t f) (gg : ImplDep t v g)
    {provider : Section E} (e : Evidence v provider) (a : C.Shape) (pre : r.Pre a) :
    Evidence.reindex (Impl.runTrans f g provider) ((ff.trans gg).run e) a pre ≡
      ff.run (gg.run e) a pre :=
  FreeDep.runSubst gg e (ff a pre)

end ImplDep

section Specification

variable {C : Container.{s, p}} {D : Container.{s', p'}}

/-- The specification of an implementation, from a specification of its calls. A witness of
the precondition has a witness of the precondition of each call that a run can make. The
postcondition has the runs along that witness. -/
def Impl.spec (f : Impl C D) (t : DepPoly.{s', p', w', z'} D) :
    DepPoly.{s, p, max s' p' p w' z', max p' z' p} C where
  Pre a := FreeDep t (fun _ => PUnit.{1}) (f a)
  Post a pre b := FreeDep.Runs (f a) pre b

/-- An implementation is verified for its own specification. -/
def Impl.specDep (f : Impl C D) (t : DepPoly.{s', p', w', z'} D) : ImplDep (f.spec t) t f :=
  fun a pre => FreeDep.own (f a) pre

/-- Each specification with a lift of the implementation gives a witness of the precondition
of the specification of the implementation. -/
def Impl.specPre {f : Impl C D} {t : DepPoly.{s', p', w', z'} D} {q : DepPoly.{s, p, w, z} C}
    (ff : ImplDep q t f) (a : C.Shape) (pre : q.Pre a) : (f.spec t).Pre a :=
  FreeDep.admit (f a) (ff a pre)

/-- Each run along that witness has the postcondition of the specification with the lift. -/
def Impl.specPost {f : Impl C D} {t : DepPoly.{s', p', w', z'} D} {q : DepPoly.{s, p, w, z} C}
    (ff : ImplDep q t f) (a : C.Shape) (pre : q.Pre a) (b : C.Pos a)
    (run : (f.spec t).Post a (Impl.specPre ff a pre) b) : q.Post a pre b :=
  FreeDep.resume (f a) (ff a pre) run

/-- A verified implementation maps its interface specification to the specification of its calls
composed according to the implementation. -/
def Impl.specMap {f : Impl C D} {t : DepPoly.{s', p', w', z'} D} {q : DepPoly.{s, p, w, z} C}
    (ff : ImplDep q t f) : q.Map (f.spec t) :=
  fun a pre => ⟨Impl.specPre ff a pre, Impl.specPost ff a pre⟩

end Specification

namespace FreeDep

variable {C : Container.{s, p}} {D : Container.{s', p'}} {α : Type u} {β : Type u'}
  {r : DepPoly.{s, p, w, z} C} {t : DepPoly.{s', p', w', z'} D}
  {Q : α → Type v} {R : β → Type v'}

/-- Cut a proof at the returns of the prefix. Each leaf holds the verification
of the continuation for that result. Bind with the identity reassembles it. -/
def toDemand (k : α → Free C β) :
    {x : Free C α} → FreeDep r R (x.bind k) → FreeDep r (fun a => FreeDep r R (k a)) x
  | .pure _, h => .pure h
  | .request _ f, h =>
    .request h.parts.1 fun d post => toDemand k (x := f d) (h.parts.2 d post)

def runToDemand {provider : Section C} (good : Evidence r provider) (k : α → Free C β) :
    {x : Free C α} → (h : FreeDep r R (x.bind k)) →
    Identity.transport R (Free.runBind provider k x) (h.run good) ≡
      ((toDemand k (x := x) h).run good).run good
  | .pure _, _ => .refl
  | .request a f, h =>
    runToDemand good k (x := f (provider a)) (h.parts.2 (provider a) (good a h.parts.1))

/-- Recover the caller's proof. Keep each implementation's admissions and
resume the appropriate continuation on every path through them. -/
def toSpec (f : Impl C D) :
    {x : Free C α} → FreeDep t Q (x.subst f) → FreeDep (f.spec t) Q x
  | .pure _, h => .pure h.result
  | .request a k, h =>
    let w := toDemand (fun d => (k d).subst f) (x := f a) h
    .request (admit (f a) w) fun d path =>
      toSpec f (x := k d) (resume (f a) w path)

def runToSpec (f : Impl C D) {provider : Section D} (good : Evidence t provider) :
    {x : Free C α} → (h : FreeDep t Q (x.subst f)) →
    Identity.transport Q (Free.runSubst f provider x) (h.run good) ≡
      (toSpec f (x := x) h).run (ImplDep.run (f.specDep t) good)
  | .pure _, _ => .refl
  | .request a k, h =>
    let next := fun d => (k d).subst f
    let w := toDemand next (x := f a) h
    let rest := k ((f a).run provider)
    let path := (own (f a) (admit (f a) w)).run good
    Identity.transportChain Q (Free.runBind provider next (f a)) (Free.runSubst f provider rest)
      ((runToDemand good next (x := f a) h).trans
        (Identity.cong (fun e : FreeDep t Q (rest.subst f) => e.run good)
          (runResume good (f a) w).symm))
      (runToSpec f good (x := rest) (resume (f a) w path))

/-- Mapping a specification preserves the computed witness when provider
evidence is mapped in the opposite direction. -/
def runMapSpec {U : DepPoly.{s, p, w', z'} C} {f : Section C} (m : r.Map U)
    (e : Evidence U f) : (x : Free C α) → (h : FreeDep r Q x) →
    (FreeDep.mapSpec m x h).run e ≡ h.run (Evidence.map m e)
  | .pure _, _ => .refl
  | .request a k, h =>
    runMapSpec m e (k (f a)) (h.parts.2 (f a) (Evidence.map m e a h.parts.1))

end FreeDep

/-! ## Verification at a fixed provider

The same total section answers every query, including repeated ones.
Each call still requires its admission. A proof parameterized by the section
may choose an admission using that section's answers to other queries. -/

namespace FixedProvider

variable {C : Container.{s, p}} {D : Container.{s', p'}}
  {S : DepPoly.{s, p, w, z} C} {T : DepPoly.{s', p', w', z'} D}
  {α : Type u} {Q : α → Type v} {R : α → Type v'} {x : Free C α} {f : Impl C D}

/-- Keep the original admission and restrict replies to the graph of this section. -/
def along (S : DepPoly.{s, p, w, z} C) (p : Section C) : DepPoly C :=
  ⟨S.Pre, fun a _ b => p a ≡ b⟩

/-- The section answers according to its own graph. -/
def actual (S : DepPoly.{s, p, w, z} C) (p : Section C) : Evidence (along S p) p :=
  fun _ _ => .refl

/-- A conforming provider supplies the original postcondition at the chosen admission. -/
def specialize {p : Section C} (e : Evidence S p) : S.Map (along S p) :=
  fun a h => ⟨h, fun _ same => Identity.transport (S.Post a h) same (e a h)⟩

def runSpecialize {p : Section C} (e : Evidence S p) (x : Free C α) (h : FreeDep S Q x) :
    (FreeDep.mapSpec (specialize e) x h).run (actual S p) ≡ h.run e :=
  FreeDep.runMapSpec (specialize e) (actual S p) x h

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
abbrev implements (S : DepPoly.{s, p, w, z} C) (T : DepPoly.{s', p', w', z'} D) (f : Impl C D) :=
  (p : Section D) → Evidence T p → ImplDep S (along T p) f

def specializeImpl (ok : ImplDep S T f) : implements S T f :=
  fun _ e => ok.postMap (specialize e)

def induced (ok : implements S T f) (p : Section D) (e : Evidence T p) :
    Evidence S (f.run p) := (ok p e).run (actual T p)

/-- At every admitted call the implementation computes the induced section's reply. -/
def link (ok : implements S T f) (p : Section D) (e : Evidence T p) :
    ImplDep (along S (f.run p)) (along T p) f :=
  fun a h => withResult p (f a) (ok p e a h) .refl

/-- Lower a verified caller with the source section induced by the target provider. -/
def lower (ok : implements S T f)
    (h : (p : Section C) → Evidence S p → FreeDep (along S p) Q x)
    (p : Section D) (e : Evidence T p) : FreeDep (along T p) Q (x.subst f) :=
  (h (f.run p) (induced ok p e)).subst (link ok p e)

/-- Both stages use the same target provider and its induced intermediate section. -/
def compose {E : Container.{s'', p''}} {U : DepPoly.{s'', p'', w'', z''} E} {g : Impl D E}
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

end Prelude.Container
