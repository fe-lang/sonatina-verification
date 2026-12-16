import Prelude.Container.Free
import Prelude.Container.Action

/-!
# Verified computations and implementations

Evidence that a computation satisfies a specification of its interface, and verified
implementations. This is Aberlé's `FreeDep` with `>>=Dep`, `FreeDep⇒`, `∘Dep`, and `compDep`.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' s'' p'' u v w z w' z' w'' z'' u' v' i

namespace Prelude.Container

/-- Evidence of `Q` at each value that a computation returns, with the specification `r` as
the assumption on each call. -/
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

/-- One call with a witness of its precondition. -/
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

/-- The evidence at the value that a run returns. -/
def run {provider : Section C} (e : Evidence r provider) :
    {x : Free C α} → FreeDep r Q x → Q (x.run provider)
  | .pure _, h => h.result
  | .request a k, h =>
      let p := h.parts
      run e (x := k (provider a)) (p.2 (provider a) (e a p.1))

/-- The run of a bind gives the evidence of the run of the continuation. -/
theorem runBind {provider : Section C} (e : Evidence r provider) {f : α → Free C β}
    (k : (a : α) → Q a → FreeDep r R (f a)) : {x : Free C α} → (h : FreeDep r Q x) →
    Eq.rec (motive := fun b _ => R b) ((h.bind k).run e) (Free.runBind provider f x) =
      (k (x.run provider) (h.run e)).run e
  | .pure _, _ => rfl
  | .request a next, h =>
      let p := h.parts
      runBind e k (x := next (provider a)) (p.2 (provider a) (e a p.1))

/-- A computation has evidence for the graph of a provider. -/
def graph (f : Section C) : (x : Free C α) → FreeDep f.graph (fun b => PLift (x.run f = b)) x
  | .pure _ => .pure ⟨rfl⟩
  | .request a k =>
      .request ⟨⟩ fun _ same =>
        Eq.rec (motive := fun j _ => FreeDep f.graph (fun b => PLift ((k (f a)).run f = b)) (k j))
          (graph f (k (f a))) same.down

/-- Returned value of a computation that makes no call, carrying an erased agreement witness. -/
structure Returned (Q : α → Type v) (x : Free C α) where
  value : α
  agree : Free.Agreement x (.pure value)
  result : Q value

/-- Evidence for `noCall` gives the returned value, agreement, and condition. -/
def returned {x : Free C α} (h : FreeDep (DepPoly.noCall.{s, p, w, z} C) Q x) : Returned Q x :=
  FreeDep.casesOn (motive := fun x _ => Returned Q x) h
    (fun {value} q => ⟨value, .pure rfl, q⟩)
    (fun pre _ => nomatch pre)

/-- A computation that makes no call gives its value to the continuation. -/
theorem returnedBind {x : Free C α} (h : FreeDep (DepPoly.noCall.{s, p, w, z} C) Q x)
    (k : α → Free C β) : Free.Agreement (x.bind k) (k h.returned.value) :=
  h.returned.agree.bind (fun i => .refl (k i))

/-- Evidence moves along an erased `Prop` agreement of computations. Matching on
the proof `h` and target tree `y` keeps the source tree `x` erased at runtime
and lets Perceus reuse `h`'s nodes in place. -/
def reindex {x y : Free C α} (agree : Free.Agreement x y) (h : FreeDep r Q x) : FreeDep r Q y :=
  match h, y, agree with
  | .pure q, .pure _, agree =>
      .pure (Eq.rec (motive := fun b _ => Q b) q agree.pureEq)
  | .request pre next, .request s₂ k₂, agree =>
      match s₂, k₂, agree.reqShape, agree with
      | _, _, rfl, agree =>
          .request pre fun i post => reindex (agree.reqNext i) (next i post)
  | .pure _, .request _ _, agree => nomatch agree
  | .request _ _, .pure _, agree => nomatch agree

/-- The run of moved evidence is the evidence of the first run. -/
theorem runReindex {provider : Section C} (e : Evidence r provider) {x y : Free C α}
    (agree : Free.Agreement x y) (h : FreeDep r Q x) :
    Eq.rec (motive := fun b _ => Q b) (h.run e) (agree.run (Homotopy.refl provider)) =
      (h.reindex agree).run e := by
  match h, y, agree with
  | .pure _, .pure _, _ => rfl
  | @FreeDep.request _ _ _ _ s₁ _ pre next, .request s₂ k₂, agree =>
      have hs : s₁ = s₂ := agree.reqShape
      cases hs
      exact runReindex e (agree.reqNext (provider s₁)) (next (provider s₁) (e s₁ pre))
  | .pure _, .request _ _, agree => nomatch agree
  | .request _ _, .pure _, agree => nomatch agree

private theorem recSymmRec {α : Type u} (P : α → Type v) {a b : α}
    (p : a = b) {x : P a} {y : P b} (h : Eq.rec (motive := fun z _ => P z) x p = y) :
    Eq.rec (motive := fun z _ => P z) y p.symm = x := by
  cases p; exact h.symm

/-- Read the witness of a reindexed proof back at its original result. -/
theorem runReindexBack {provider : Section C} (e : Evidence r provider) {x y : Free C α}
    (agree : Free.Agreement x y) (h : FreeDep r Q x) :
    Eq.rec (motive := fun b _ => Q b) ((h.reindex agree).run e)
      (agree.symm.run (Homotopy.refl provider)) = h.run e :=
  recSymmRec Q (agree.run (Homotopy.refl provider)) (runReindex e agree h)

/-- The runs of a computation along its evidence. -/
def Runs : (x : Free C α) → FreeDep r Q x → α → Type (max p z)
  | .pure a, _, o => ULift.{max p z} (PLift (a = o))
  | .request s k, h, o =>
      (i : C.Pos s) × (post : r.Post s h.parts.1 i) × Runs (k i) (h.parts.2 i post) o

/-- A run under the graph of a provider ends at the value of running the computation on it. -/
theorem graphResult (f : Section C) : (x : Free C α) → (h : FreeDep f.graph Q x) →
    {o : α} → Runs x h o → x.run f = o
  | .pure _, _, _, run => run.down.down
  | .request _ k, h, _, ⟨i, same, tail⟩ =>
      (congrArg (fun v => (k v).run f) same.down).trans
        (graphResult f (k i) (h.parts.2 i same) tail)

/-- The condition at the result of a run along the evidence. -/
def atRun : (x : Free C α) → (h : FreeDep r Q x) → {o : α} → Runs x h o → Q o
  | .pure _, h, _, e => Eq.rec (motive := fun b _ => Q b) h.result e.down.down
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

private def ownAux {T : α → Type (max p z)} : (x : Free C α) → (h : FreeDep r Q x) →
    ({o : α} → Runs x h o → T o) → FreeDep r T x
  | .pure _, _, f => .pure (f ⟨⟨rfl⟩⟩)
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

private theorem runResumeAux {provider : Section C} (e : Evidence r provider)
    {T : α → Type (max p z)} :
    (x : Free C α) → (h : FreeDep r Q x) →
    (pack : {o : α} → Runs x (admit x h) o → T o) →
    (read : {o : α} → T o → Q o) →
    (∀ {o : α} (path : Runs x (admit x h) o), read (pack path) = resume x h path) →
    read ((ownAux x (admit x h) pack).run e) = h.run e
  | .pure _, _, _, _, law => law ⟨⟨rfl⟩⟩
  | .request a k, h, pack, read, law =>
    let i := provider a
    let post := e a h.parts.1
    runResumeAux e (k i) (h.parts.2 i post)
      (fun rest => pack ⟨i, post, rest⟩) read (fun rest => law ⟨i, post, rest⟩)

/-- Following the provider's actual path recovers exactly the evidence it computed. -/
theorem runResume {provider : Section C} (e : Evidence r provider) (x : Free C α)
    (h : FreeDep r Q x) :
    resume x h ((own x (admit x h)).run e) = h.run e :=
  runResumeAux e x h _root_.id (fun path => resume x h path) (fun _ => rfl)

end FreeDep

/-- The dependent lift of an implementation. -/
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

/-- A specification map verifies the identity implementation, which makes one call. -/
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

/-- Composition in traversal order. -/
def trans {f : Impl C D} {g : Impl D E} (ff : ImplDep r t f) (gg : ImplDep t v g) :
    ImplDep r v (f.trans g) := fun a pre => (ff a pre).subst gg

/-- The lift of a copairing that has a given lift at each index. -/
def copair {ι : Type i} {F : ι → Container.{s, p}} {r : (i : ι) → DepPoly.{s, p, w, z} (F i)}
    {f : (i : ι) → Impl (F i) D} (ff : (i : ι) → ImplDep (r i) t (f i)) :
    ImplDep (DepPoly.sigma r) t (Impl.copair f) := fun a pre => ff a.1 a.2 pre

/-- Lift an implementation backward across a specification map on its caller interface. -/
def preMap {r' : DepPoly.{s, p, w'', z''} C} (m : r'.Map r) {f : Impl C D}
    (ff : ImplDep r t f) : ImplDep r' t f :=
  fun a pre' =>
    match m a pre' with
    | ⟨pre, back⟩ => FreeDep.mapQ back (f a) (ff a pre)

/-- Lift an implementation forward across a specification map on its callee interface. -/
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

/-- An implementation is verified for the graph of the provider it gives. -/
def graph (g : Impl C D) (f : Section D) : ImplDep (g.run f).graph f.graph g :=
  fun a _ => FreeDep.graph f (g a)

end ImplDep

namespace FreeDep

variable {C : Container.{s, p}} {D : Container.{s', p'}} {r : DepPoly.{s, p, w, z} C}
  {t : DepPoly.{s', p', w', z'} D} {α : Type u} {Q : α → Type v} {g : Impl C D}

private theorem recChain {α : Type u} (P : α → Type v) {a b c : α} (p : a = b) (q : b = c)
    {x : P a} {y : P b} {z : P c}
    (first : Eq.rec (motive := fun t _ => P t) x p = y)
    (second : Eq.rec (motive := fun t _ => P t) y q = z) :
    Eq.rec (motive := fun t _ => P t) x (p.trans q) = z := by
  cases p; cases q; exact first.trans second

/-- The run of substituted evidence is the run of the evidence with the provider of the
implementation. -/
theorem runSubst (gg : ImplDep r t g) {provider : Section D} (e : Evidence t provider) :
    {x : Free C α} → (h : FreeDep r Q x) →
    Eq.rec (motive := fun b _ => Q b) ((h.subst gg).run e) (Free.runSubst g provider x) =
      h.run (gg.run e)
  | .pure _, _ => rfl
  | .request a k, h =>
      let p := h.parts
      let first := Free.runBind provider (fun i => (k i).subst g) (g a)
      let second := Free.runSubst g provider (k ((g a).run provider))
      recChain Q first second
        (runBind e (fun i post => (p.2 i post).subst gg) (gg a p.1))
        (runSubst gg e (x := k ((g a).run provider))
          (p.2 ((g a).run provider) ((gg a p.1).run e)))

end FreeDep

namespace ImplDep

variable {C : Container.{s, p}} {D : Container.{s', p'}} {E : Container.{s'', p''}}
  {r : DepPoly.{s, p, w, z} C} {t : DepPoly.{s', p', w', z'} D}
  {v : DepPoly.{s'', p'', w'', z''} E}

/-- The evidence of a composite is the evidence of its two stages. -/
theorem runTrans {f : Impl C D} {g : Impl D E} (ff : ImplDep r t f) (gg : ImplDep t v g)
    {provider : Section E} (e : Evidence v provider) (a : C.Shape) (pre : r.Pre a) :
    Evidence.reindex (Impl.runTrans f g provider) ((ff.trans gg).run e) a pre =
      ff.run (gg.run e) a pre :=
  FreeDep.runSubst gg e (ff a pre)

end ImplDep

section Specification

variable {C : Container.{s, p}} {D : Container.{s', p'}}

/-- The specification of an implementation, from a specification of its calls. -/
def Impl.spec (f : Impl C D) (t : DepPoly.{s', p', w', z'} D) :
    DepPoly.{s, p, max s' p' p w' z', max p' z'} C where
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
of the continuation for that result. -/
def toDemand (k : α → Free C β) :
    {x : Free C α} → FreeDep r R (x.bind k) → FreeDep r (fun a => FreeDep r R (k a)) x
  | .pure _, h => .pure h
  | .request _ f, h =>
    .request h.parts.1 fun d post => toDemand k (x := f d) (h.parts.2 d post)

theorem runToDemand {provider : Section C} (good : Evidence r provider) (k : α → Free C β) :
    {x : Free C α} → (h : FreeDep r R (x.bind k)) →
    Eq.rec (motive := fun b _ => R b) (h.run good) (Free.runBind provider k x) =
      ((toDemand k (x := x) h).run good).run good
  | .pure _, _ => rfl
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

theorem runToSpec (f : Impl C D) {provider : Section D} (good : Evidence t provider) :
    {x : Free C α} → (h : FreeDep t Q (x.subst f)) →
    Eq.rec (motive := fun b _ => Q b) (h.run good) (Free.runSubst f provider x) =
      (toSpec f (x := x) h).run (ImplDep.run (f.specDep t) good)
  | .pure _, _ => rfl
  | .request a k, h =>
    let next := fun d => (k d).subst f
    let w := toDemand next (x := f a) h
    let rest := k ((f a).run provider)
    let path := (own (f a) (admit (f a) w)).run good
    recChain Q (Free.runBind provider next (f a)) (Free.runSubst f provider rest)
      ((runToDemand good next (x := f a) h).trans
        (congrArg (fun e : FreeDep t Q (rest.subst f) => e.run good)
          (runResume good (f a) w).symm))
      (runToSpec f good (x := rest) (resume (f a) w path))

/-- Mapping a specification preserves the computed witness when provider
evidence is mapped in the opposite direction. -/
theorem runMapSpec {U : DepPoly.{s, p, w', z'} C} {f : Section C} (m : r.Map U)
    (e : Evidence U f) : (x : Free C α) → (h : FreeDep r Q x) →
    (FreeDep.mapSpec m x h).run e = h.run (Evidence.map m e)
  | .pure _, _ => rfl
  | .request a k, h =>
    runMapSpec m e (k (f a)) (h.parts.2 (f a) (Evidence.map m e a h.parts.1))

end FreeDep

/-! ## Verification at a fixed provider -/

namespace FixedProvider

variable {C : Container.{s, p}} {D : Container.{s', p'}}
  {S : DepPoly.{s, p, w, z} C} {T : DepPoly.{s', p', w', z'} D}
  {α : Type u} {Q : α → Type v} {R : α → Type v'} {x : Free C α} {f : Impl C D}

/-- Keep the original admission and restrict replies to the graph of this section. -/
def along (S : DepPoly.{s, p, w, z} C) (p : Section C) : DepPoly.{s, p, w, 0} C :=
  ⟨S.Pre, fun a _ b => PLift (p a = b)⟩

/-- The section answers according to its own graph. -/
def actual (S : DepPoly.{s, p, w, z} C) (p : Section C) : Evidence (along S p) p :=
  fun _ _ => ⟨rfl⟩

/-- A conforming provider supplies the original postcondition at the chosen admission. -/
def specialize {p : Section C} (e : Evidence S p) : S.Map (along S p) :=
  fun a h => ⟨h, fun _ same => same.down ▸ e a h⟩

theorem runSpecialize {p : Section C} (e : Evidence S p) (x : Free C α) (h : FreeDep S Q x) :
    (FreeDep.mapSpec (specialize e) x h).run (actual S p) = h.run e :=
  FreeDep.runMapSpec (specialize e) (actual S p) x h

/-- Reuse the admissions on the actual path with a new dependent result. -/
def withResult (p : Section C) :
    (x : Free C α) → FreeDep (along S p) R x → Q (x.run p) → FreeDep (along S p) Q x
  | .pure _, _, q => .pure q
  | .request a k, h, q =>
    .request h.parts.1 fun _ same =>
      Eq.rec (motive := fun i _ => FreeDep (along S p) Q (k i))
        (withResult p (k (p a)) (h.parts.2 _ ⟨rfl⟩) q) same.down

theorem runWithResult (p : Section C) :
    (x : Free C α) → (h : FreeDep (along S p) R x) → (q : Q (x.run p)) →
    (withResult p x h q).run (actual S p) = q
  | .pure _, _, _ => rfl
  | .request a k, h, q => runWithResult p (k (p a)) (h.parts.2 _ ⟨rfl⟩) q

/-- The ordinary graph supplies every admission. The reverse map is `FreeDep.run`. -/
def ofRun (p : Section C) (x : Free C α) (q : Q (x.run p)) : FreeDep p.graph Q x :=
  withResult (S := p.graph) p x (FreeDep.graph p x) q

theorem runOfRun (p : Section C) (x : Free C α) (q : Q (x.run p)) :
    (ofRun p x q).run p.graphEvidence = q :=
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
  fun a h => withResult p (f a) (ok p e a h) ⟨rfl⟩

/-- Lower a verified caller with the source section induced by the target provider. -/
def lower (ok : implements S T f)
    (h : (p : Section C) → Evidence S p → FreeDep (along S p) Q x)
    (p : Section D) (e : Evidence T p) : FreeDep (along T p) Q (x.subst f) :=
  (h (f.run p) (induced ok p e)).subst (link ok p e)

/-- Both stages use the same target provider and its induced intermediate section. -/
def compose {E : Container.{s'', p''}} {U : DepPoly.{s'', p'', w'', z''} E} {g : Impl D E}
    (ok : implements S T f) (next : implements T U g) : implements S U (f.trans g) :=
  fun p e a h => lower next (fun q d => ok q d a h) p e

private theorem runCongr {p : Section C} (e e' : Evidence S p)
    (same : ∀ (a : C.Shape) (h : S.Pre a), e a h = e' a h) :
    {x : Free C α} → (h : FreeDep S Q x) → h.run e = h.run e'
  | .pure _, _ => rfl
  | .request a _, h =>
    let k := h.parts.2 (p a)
    (runCongr e e' same (k (e a h.parts.1))).trans
      (congrArg (fun post => (k post).run e') (same a h.parts.1))

/-- Transport the computed witness back to the caller's actual result. -/
theorem runLower (ok : implements S T f)
    (h : (p : Section C) → Evidence S p → FreeDep (along S p) Q x)
    (p : Section D) (e : Evidence T p) :
    Eq.rec (motive := fun b _ => Q b) ((lower ok h p e).run (actual T p)) (Free.runSubst f p x) =
      (h (f.run p) (induced ok p e)).run (actual S (f.run p)) :=
  let source := h (f.run p) (induced ok p e)
  let step := link ok p e
  (FreeDep.runSubst step (actual T p) source).trans
    (runCongr (step.run (actual T p)) (actual S (f.run p))
      (fun a pre => runWithResult (Q := fun b => PLift ((f.run p) a = b)) p (f a) (ok p e a pre) ⟨rfl⟩)
      source)

end FixedProvider

end Prelude.Container
