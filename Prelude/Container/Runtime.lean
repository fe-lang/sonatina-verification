import Prelude.Container.Verified
import Prelude.Container.Comonoid

/-!
# Interfaces with a runtime, and machines

The interface with a runtime has a runtime in each call. A response has the next runtime, or
the call stops with a value. A machine is a closed provider of that interface: Aberlé's
`def:mealy` with an explicit carrier, and with a stop.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p s' p' s'' p'' u v r e w z w' z' w'' z'' v' v''

namespace Prelude.Container

/-- The interface with a runtime. -/
def runtime (C : Container.{s, p}) (R : Type r) (E : Type e) : Container.{max s r, max p r e} where
  Shape := C.Shape × R
  Pos a := E ⊕ (C.Pos a.1 × R)

/-- A machine with the runtime `R`: a closed provider of the interface with the runtime. -/
abbrev Machine (C : Container.{s, p}) (R : Type r) (E : Type e) : Type (max s p r e) :=
  Section (C.runtime R E)

variable {C : Container.{s, p}} {D : Container.{s', p'}} {G : Container.{s'', p''}}
  {R : Type r} {E : Type e} {α : Type u} {β : Type v}

/-- The computation with the runtime at each call. -/
def Free.thread : Free C α → R → Free (C.runtime R E) (E ⊕ (α × R))
  | .pure a, s => .pure (.inr (a, s))
  | .request a k, s =>
      .request (a, s)
        (Sum.elim (fun stopped => .pure (.inl stopped)) (fun next => thread (k next.1) next.2))

/-- The implementation with the runtime at each call. -/
def Impl.thread (f : Impl C D) : Impl (C.runtime R E) (D.runtime R E) :=
  fun a => (f a.1).thread a.2

namespace Free

/-- The rest of a computation with a runtime, from an earlier result. -/
def resume (f : α → Free C β) : E ⊕ (α × R) → Free (C.runtime R E) (E ⊕ (β × R)) :=
  Sum.elim (fun stopped => .pure (.inl stopped)) (fun result => (f result.1).thread result.2)

/-- The computation with a runtime of a call has the rest at each response. -/
theorem threadRequest (a : C.Shape) (k : C.Pos a → Free C α) (s : R) :
    (Free.request a k).thread (E := E) s = .request (a, s) (resume k) :=
  rfl

/-- The computation with a runtime respects agreement. -/
theorem Agreement.thread {x y : Free C α} (h : Agreement x y) :
    (s : R) → Agreement (x.thread (E := E) s) (y.thread s) := by
  induction h with
  | pure same => exact fun s => .pure (congrArg (fun a => Sum.inr (a, s)) same)
  | request a _ ih =>
      intro s
      refine Agreement.request (C := C.runtime R E) (a, s) fun b => ?_
      cases b with
      | inl _ => exact .pure rfl
      | inr result => exact ih result.1 result.2

/-- The computation with a runtime of a bind. -/
theorem threadBind (f : α → Free C β) : (x : Free C α) → (s : R) →
    Agreement ((x.bind f).thread (E := E) s) ((x.thread s).bind (resume f))
  | .pure a, s => .refl ((f a).thread s)
  | .request a k, s =>
      Agreement.request (C := C.runtime R E) (a, s) fun b =>
        match b with
        | .inl _ => .pure rfl
        | .inr result => threadBind f (k result.1) result.2

/-- The computation with a runtime of a substitution. -/
theorem threadSubst (g : Impl C D) : (x : Free C α) → (s : R) →
    Agreement ((x.subst g).thread (E := E) s) ((x.thread s).subst g.thread)
  | .pure _, _ => .pure rfl
  | .request a k, s =>
      (threadBind (fun i => (k i).subst g) (g a) s).trans
        (Agreement.bind (.refl ((g a).thread s)) fun b =>
          match b with
          | .inl _ => .pure rfl
          | .inr result => threadSubst g (k result.1) result.2)

end Free

namespace Impl

/-- The implementation with a runtime respects agreement. -/
theorem Agreement.thread {f g : Impl C D} (h : Agreement f g) :
    Agreement (f.thread (R := R) (E := E)) g.thread :=
  fun a => (h a.1).thread a.2

/-- The implementation with one call, with a runtime, is the implementation with one call. -/
theorem threadId (C : Container.{s, p}) :
    Agreement ((Impl.id C).thread (R := R) (E := E)) (Impl.id (C.runtime R E)) :=
  fun a =>
    Free.Agreement.request a fun b =>
      match b with
      | .inl _ => .pure rfl
      | .inr _ => .pure rfl

/-- A composite with a runtime is the composite of the two implementations with a runtime. -/
theorem threadTrans (f : Impl C D) (g : Impl D G) :
    Agreement ((f.trans g).thread (R := R) (E := E)) (f.thread.trans g.thread) :=
  fun a => Free.threadSubst g (f a.1) a.2

end Impl

namespace Machine

/-- The run of a computation on a machine, from a runtime. -/
def run (m : Machine C R E) (x : Free C α) (s : R) : E ⊕ (α × R) := (x.thread s).run m

/-- Direct tail-recursive execution of a computation on a machine without intermediate
`Free.thread` allocation. Equivalent to `m.run`. -/
def exec (m : Machine C R E) : Free C α → R → E ⊕ (α × R)
  | .pure a, s => .inr (a, s)
  | .request a k, s =>
      Sum.casesOn (motive := fun _ => E ⊕ (α × R)) (m (a, s))
        .inl (fun next => exec m (k next.1) next.2)

/-- Direct execution agrees identically with running the threaded computation. -/
theorem execEqRun (m : Machine C R E) : (x : Free C α) → (s : R) → m.exec x s = m.run x s
  | .pure _, _ => rfl
  | .request a k, s => by
      unfold exec run Free.thread Free.run
      cases h : m (a, s) with
      | inl _ => rfl
      | inr next => exact execEqRun m (k next.1) next.2

/-- An implementation and a machine for its calls give a machine. -/
def impl (f : Impl C D) (m : Machine D R E) : Machine C R E := f.thread.run m

/-- The result of a run, from an earlier result. -/
def resume (m : Machine C R E) (f : α → Free C β) : E ⊕ (α × R) → E ⊕ (β × R) :=
  Sum.elim .inl (fun result => m.run (f result.1) result.2)

/-- Computations that agree have one run on machines that agree. -/
theorem runCongr {m m' : Machine C R E} {x y : Free C α} (h : Free.Agreement x y)
    (same : Homotopy m m') (s : R) : m.run x s = m'.run y s :=
  (h.thread s).run same

/-- The run of a bind. -/
theorem runBind (m : Machine C R E) (f : α → Free C β) (x : Free C α) (s : R) :
    m.run (x.bind f) s = m.resume f (m.run x s) := by
  refine ((Free.threadBind f x s).run (Homotopy.refl m)).trans
    ((Free.runBind m (Free.resume f) (x.thread s)).trans ?_)
  unfold run
  cases (x.thread s).run m with
  | inl _ => rfl
  | inr _ => rfl

/-- The run of a substitution on a machine is the run on the machine of the implementation. -/
theorem runSubst (g : Impl C D) (m : Machine D R E) (x : Free C α) (s : R) :
    m.run (x.subst g) s = (m.impl g).run x s :=
  ((Free.threadSubst g x s).run (Homotopy.refl m)).trans (Free.runSubst g.thread m (x.thread s))

/-- The congruence of a machine: two computations have one run from each runtime. -/
def congruence (m : Machine C R E) : Free.Congruence.{s, p, u} C α where
  Rel x y := ∀ s : R, m.run x s = m.run y s
  agree h s := runCongr h (Homotopy.refl m) s
  symm h s := (h s).symm
  trans h k s := (h s).trans (k s)
  request a _ _ next s := by
    unfold run Free.thread Free.run
    cases m (a, s) with
    | inl _ => rfl
    | inr result => exact next result.1 result.2

/-- A runtime invariant preserved by every non-stopping step of a machine. -/
abbrev PreservesInv (m : Machine C R E) (Inv : R → Type v') : Type (max s r v') :=
  (a : C.Shape) → {s : R} → Inv s →
    Sum.casesOn (motive := fun _ => Type v') (m (a, s)) (fun _ => PUnit.{v' + 1})
      (fun next => Inv next.2)

/-- Preserving an invariant per machine step preserves it across a full computation run. -/
def PreservesInv.run {m : Machine C R E} {Inv : R → Type v'} (preserves : m.PreservesInv Inv) :
    (x : Free C α) → {s : R} → Inv s →
      Sum.casesOn (motive := fun _ => Type v') (m.run x s) (fun _ => PUnit.{v' + 1})
        (fun next => Inv next.2)
  | .pure _, _, inv => inv
  | .request a k, s, inv =>
      Sum.casesOn
        (motive := fun out =>
          Sum.casesOn (motive := fun _ => Type v') out (fun _ => PUnit.{v' + 1})
            (fun next => Inv next.2) →
          Sum.casesOn (motive := fun _ => Type v') ((Free.resume (E := E) k out).run m)
            (fun _ => PUnit.{v' + 1}) (fun next => Inv next.2))
        (m (a, s)) (fun _ _ => ⟨⟩) (fun next inv' => PreservesInv.run preserves (k next.1) inv')
        (preserves a inv)

/-- An invariant-guarded congruence on a machine up to a caller-supplied outcome equivalence
`Sim` (for example `PRSA.Eqv` on final runtimes). -/
def congruenceOn (m : Machine C R E) (Inv : R → Type v') (preserves : m.PreservesInv Inv)
    (Sim : E ⊕ (α × R) → E ⊕ (α × R) → Prop)
    (simRefl : ∀ out, Sim out out)
    (simSymm : ∀ {o₁ o₂}, Sim o₁ o₂ → Sim o₂ o₁)
    (simTrans : ∀ {o₁ o₂ o₃}, Sim o₁ o₂ → Sim o₂ o₃ → Sim o₁ o₃) :
    Free.Congruence.{s, p, u} C α where
  Rel x y := ∀ (s : R), Inv s → Sim (m.run x s) (m.run y s)
  agree h s _ := runCongr h (Homotopy.refl m) s ▸ simRefl _
  symm h s inv := simSymm (h s inv)
  trans h k s inv := simTrans (h s inv) (k s inv)
  request a k k' next s inv :=
    Sum.casesOn
      (motive := fun out =>
        Sum.casesOn (motive := fun _ => Type v') out (fun _ => PUnit.{v' + 1})
          (fun next => Inv next.2) →
        Sim ((Free.resume (E := E) k out).run m) ((Free.resume k' out).run m))
      (m (a, s))
      (fun _ _ => simRefl _)
      (fun result inv' => next result.1 result.2 inv')
      (preserves a inv)

/-- Unpack an invariant-guarded machine congruence witness into an outcome relation on runs. -/
theorem congruenceOn_rel (m : Machine C R E) (Inv : R → Type v') (preserves : m.PreservesInv Inv)
    (Sim : E ⊕ (α × R) → E ⊕ (α × R) → Prop)
    (simRefl : ∀ out, Sim out out)
    (simSymm : ∀ {o₁ o₂}, Sim o₁ o₂ → Sim o₂ o₁)
    (simTrans : ∀ {o₁ o₂ o₃}, Sim o₁ o₂ → Sim o₂ o₃ → Sim o₁ o₃)
    {x y : Free C α}
    (h : (m.congruenceOn Inv preserves Sim simRefl simSymm simTrans).Rel x y)
    (s : R) (inv : Inv s) : Sim (m.run x s) (m.run y s) :=
  h s inv

/-- Computations that agree after substitution have one run on the implementation machine. -/
theorem runOfSubst (g : Impl C D) (m : Machine D R E) {x y : Free C α}
    (h : (Free.Congruence.subst g).Rel x y) : (m.impl g).congruence.Rel x y :=
  fun s => (runSubst g m x s).symm.trans ((runCongr h (Homotopy.refl m) s).trans (runSubst g m y s))

/-- Implementations that agree give one machine from machines that agree. -/
theorem implCongr {f g : Impl C D} {m m' : Machine D R E} (h : Impl.Agreement f g)
    (same : Homotopy m m') : Homotopy (m.impl f) (m'.impl g) :=
  fun a => runCongr (h a.1) same a.2

/-- The machine of the implementation with one call is the machine. -/
theorem implId (m : Machine C R E) : Homotopy (m.impl (Impl.id C)) m :=
  fun a => (Impl.threadId C a).run (Homotopy.refl m)

/-- The machine of a composite is the machine of the first on the machine of the second. -/
theorem implTrans (f : Impl C D) (g : Impl D G) (m : Machine G R E) :
    Homotopy (m.impl (f.trans g)) ((m.impl g).impl f) :=
  fun a => runSubst g m (f a.1) a.2

end Machine

namespace FreeDep

variable {t : DepPoly.{max s r, max p r e, w, z} (C.runtime R E)}

/-- The evidence of a bind with a runtime. -/
def threadBind {F : E ⊕ (α × R) → Type v'} {F' : E ⊕ (β × R) → Type v''} {f : α → Free C β} :
    {x : Free C α} → {s : R} → FreeDep t F (x.thread s) →
    ((b : E ⊕ (α × R)) → F b → FreeDep t F' (Free.resume f b)) →
    FreeDep t F' ((x.bind f).thread s)
  | .pure a, s, h, k => k (.inr (a, s)) h.result
  | .request a next, s, h, k =>
      match h.parts with
      | ⟨pre, verified⟩ =>
          FreeDep.request (r := t) (shape := (a, s))
            (next := Free.resume fun i => (next i).bind f) pre fun b =>
            Sum.casesOn
              (motive := fun b =>
                t.Post (a, s) pre b →
                  FreeDep t F' (Free.resume (fun i => (next i).bind f) b))
              b
              (fun stopped post => k (.inl stopped) (verified (.inl stopped) post).result)
              (fun res post =>
                threadBind (x := next res.1) (s := res.2) (verified (.inr res) post) k)

/-- The evidence of a substitution with a runtime. -/
def threadSubst {t' : DepPoly.{max s' r, max p' r e, w', z'} (D.runtime R E)} {g : Impl C D}
    (gg : ImplDep t t' g.thread) {F : E ⊕ (α × R) → Type v'} :
    {x : Free C α} → {s : R} → FreeDep t F (x.thread s) →
    FreeDep t' F ((x.subst g).thread s)
  | .pure _, _, h => .pure h.result
  | .request a next, s, h =>
      match h.parts with
      | ⟨pre, verified⟩ =>
          threadBind (x := g a) (s := s) (gg (a, s) pre) fun b =>
            Sum.casesOn
              (motive := fun b =>
                t.Post (a, s) pre b →
                  FreeDep t' F (Free.resume (fun i => (next i).subst g) b))
              b
              (fun stopped post => .pure (verified (.inl stopped) post).result)
              (fun res post =>
                threadSubst gg (x := next res.1) (s := res.2) (verified (.inr res) post))

end FreeDep

/-- Composition of two runtime-verified implementations over `(f.trans g).thread`. -/
def ImplDep.threadTrans {f : Impl C D} {g : Impl D G}
    {r : DepPoly.{max s r, max p r e, w, z} (C.runtime R E)}
    {t : DepPoly.{max s' r, max p' r e, w', z'} (D.runtime R E)}
    {v : DepPoly.{max s'' r, max p'' r e, w'', z''} (G.runtime R E)}
    (ff : ImplDep r t f.thread) (gg : ImplDep t v g.thread) :
    ImplDep r v (f.trans g).thread :=
  fun a pre => (ff a pre).threadSubst gg

/-- The condition at the result of a computation with a runtime. -/
def Outcome (Q : α → Type w) (T : R → Type v') (Z : E → Type v'') :
    E ⊕ (α × R) → Type (max w v' v'')
  | .inl stopped => ULift.{max w v'} (Z stopped)
  | .inr result => ULift.{v''} (Q result.1 × T result.2)

/-- The specification of the interface with a runtime, with an invariant and stop condition. -/
def DepPoly.invariant (t : DepPoly.{s, p, w, z} C) (T : R → Type v') (Z : E → Type v'') :
    DepPoly.{max s r, max p r e, max w v', max z v' v''} (C.runtime R E) where
  Pre a := T a.2 × t.Pre a.1
  Post a pre := Outcome (t.Post a.1 pre.2) T Z

/-- The evidence of a computation moves to the computation with a runtime. -/
def FreeDep.thread {t : DepPoly.{s, p, w, z} C} {T : R → Type v'} {Z : E → Type v''}
    {Q : α → Type w'} : {x : Free C α} → FreeDep t Q x →
    (s : R) → T s → FreeDep (t.invariant T Z) (Outcome Q T Z) (x.thread s)
  | .pure _, h, _, inv => .pure ⟨(h.result, inv)⟩
  | .request a k, h, s, inv =>
      match h.parts with
      | ⟨pre, verified⟩ =>
          FreeDep.request (r := t.invariant T Z) (shape := (a, s))
            (next := Free.resume k) (inv, pre) fun b =>
            Sum.casesOn
              (motive := fun b =>
                (t.invariant T Z).Post (a, s) (inv, pre) b →
                  FreeDep (t.invariant T Z) (Outcome Q T Z) (Free.resume k b))
              b
              (fun _ post => .pure ⟨post.down⟩)
              (fun next post =>
                thread (x := k next.1) (verified next.1 post.down.1) next.2 post.down.2)

/-- A verified implementation gives a verified implementation with a runtime. -/
def ImplDep.thread {r : DepPoly.{s, p, w, z} C} {t : DepPoly.{s', p', w', z'} D}
    {T : R → Type v'} {Z : E → Type v''} {f : Impl C D} (ff : ImplDep r t f) :
    ImplDep (r.invariant T Z) (t.invariant T Z) f.thread :=
  fun a pre => (ff a.1 pre.2).thread a.2 pre.1

/-- The condition at a result with the unit runtime and no stop. -/
def Still (Q : α → Type v) : Empty ⊕ (α × PUnit.{1}) → Type v
  | .inl e => nomatch e
  | .inr y => Q y.1

/-- The specification with the unit runtime and no stop. -/
def DepPoly.still (t : DepPoly.{s, p, w, z} C) :
    DepPoly.{s, p, w, z} (C.runtime PUnit.{1} Empty) where
  Pre a := t.Pre a.1
  Post a pre := Still (t.Post a.1 pre)

/-- The evidence of a computation with the unit runtime gives the evidence of the computation. -/
def FreeDep.ofStill {t : DepPoly.{s, p, w, z} C} {Q : α → Type v} : (x : Free C α) →
    FreeDep (DepPoly.still t) (Still Q) (x.thread PUnit.unit) → FreeDep t Q x
  | .pure _, h => .pure h.result
  | .request _ k, h =>
      match h.parts with
      | ⟨pre, verified⟩ =>
          .request pre fun i post => ofStill (k i) (verified (.inr (i, .unit)) post)

/-- The evidence of a computation gives the evidence of the computation with the unit runtime. -/
def FreeDep.toStill {t : DepPoly.{s, p, w, z} C} {Q : α → Type v} : (x : Free C α) →
    FreeDep t Q x → FreeDep (DepPoly.still t) (Still Q) (x.thread PUnit.unit)
  | .pure _, h => .pure h.result
  | .request a k, h =>
      match h.parts with
      | ⟨pre, verified⟩ =>
          FreeDep.request (r := DepPoly.still t) (shape := (a, PUnit.unit))
            (next := Sum.elim (fun stopped => .pure (.inl stopped))
              (fun next => (k next.1).thread next.2))
            pre
            fun b =>
              Sum.casesOn
                (motive := fun b =>
                  (DepPoly.still t).Post (a, PUnit.unit) pre b →
                    FreeDep (DepPoly.still t) (Still Q)
                      (Sum.elim (fun stopped => (Free.pure (.inl stopped) : Free (C.runtime PUnit Empty) (Empty ⊕ (α × PUnit))))
                        (fun next => (k next.1).thread next.2) b))
                b
                (fun e _ => nomatch e)
                (fun y post => toStill (k y.1) (verified y.1 post))

section Lens

variable {A : Type w}

/-- The result on the whole runtime, from a result on a part. -/
def Hom.updateResult (ℓ : Hom (state R) (state A)) (s : R) : E ⊕ (α × A) → E ⊕ (α × R) :=
  Sum.map _root_.id fun b => (b.1, ℓ.position s b.2)

/-- Two runtimes with one update at each value give one result. -/
theorem Hom.updateResultCongr (ℓ : Hom (state R) (state A)) {s s' : R}
    (same : ∀ a : A, ℓ.position s a = ℓ.position s' a) :
    (out : E ⊕ (α × A)) → ℓ.updateResult s out = ℓ.updateResult s' out
  | .inl _ => rfl
  | .inr b => congrArg (fun t => Sum.inr (b.1, t)) (same b.2)

namespace Machine

/-- A machine on a part of the runtime gives a machine on the whole runtime, along a lens. -/
def along (ℓ : Hom (state R) (state A)) (μ : Machine C A E) : Machine C R E :=
  fun a => ℓ.updateResult a.2 (μ (a.1, ℓ.shape a.2))

/-- The run on the whole runtime is the run on the part from the view, with the update. -/
theorem runAlong {ℓ : Hom (state R) (state A)} (law : ℓ.Lawful) (μ : Machine C A E) :
    (x : Free C α) → (s : R) →
      (μ.along ℓ).run x s = ℓ.updateResult s (μ.run x (ℓ.shape s))
  | .pure v, s => congrArg (fun t => Sum.inr (v, t)) (law.updateView s).symm
  | .request d k, s => by
      unfold run Free.thread Free.run
      change (Free.resume k (ℓ.updateResult s (μ (d, ℓ.shape s)))).run (μ.along ℓ) =
        ℓ.updateResult s ((Free.resume k (μ (d, ℓ.shape s))).run μ)
      cases h : μ (d, ℓ.shape s) with
      | inl _ => rfl
      | inr b =>
          exact (runAlong law μ (k b.1) (ℓ.position s b.2)).trans
            ((congrArg
                (fun a => ℓ.updateResult (ℓ.position s b.2) (μ.run (k b.1) a))
                (law.viewUpdate s b.2)).trans
              (ℓ.updateResultCongr (fun c => law.updateUpdate s b.2 c) (μ.run (k b.1) b.2)))

/-- Two computations with one run on the machine of a part have one run on a machine of the
whole runtime, after an implementation and in each continuation. -/
theorem alongCongr {ℓ : Hom (state R) (state A)} (law : ℓ.Lawful) (μ : Machine C A E)
    (c : Impl C D) (m : Machine D R E) (same : Homotopy (m.impl c) (μ.along ℓ))
    {x y : Free C β} (h : ∀ a : A, μ.run x a = μ.run y a) (k : β → Free D α) (s : R) :
    m.run ((x.subst c).bind k) s = m.run ((y.subst c).bind k) s :=
  let part (z : Free C β) :
      m.run (z.subst c) s = ℓ.updateResult s (μ.run z (ℓ.shape s)) :=
    (runSubst c m z s).trans
      ((runCongr (Free.Agreement.refl z) same s).trans (runAlong law μ z s))
  let whole : m.run (x.subst c) s = m.run (y.subst c) s :=
    (part x).trans ((congrArg (ℓ.updateResult s) (h (ℓ.shape s))).trans (part y).symm)
  (runBind m k (x.subst c) s).trans
    ((congrArg (m.resume k) whole).trans (runBind m k (y.subst c) s).symm)

end Machine

end Lens

/-- The calls of a cell: a read, and a write of a value. -/
inductive CellOp (A : Type u) : Type u where
  | get
  | put (a : A)

/-- The interface of a cell. -/
def cell (A : Type u) : Container.{u, u} where
  Shape := CellOp A
  Pos
    | .get => A
    | .put _ => PUnit

/-- The machine of a cell, with the value as the runtime. -/
def Machine.cell (A : Type u) (E : Type e) : Machine (cell A) A E
  | (.get, a) => .inr (a, a)
  | (.put b, _) => .inr (⟨⟩, b)

namespace cell

variable (A : Type u) (E : Type e)

theorem getGet (k : A → A → Free (cell A) β) (a : A) :
    (Machine.cell A E).run (.request .get fun x => .request .get fun y => k x y) a =
      (Machine.cell A E).run (.request .get fun x => k x x) a :=
  rfl

theorem getDiscard (x : Free (cell A) β) (a : A) :
    (Machine.cell A E).run (.request .get fun _ => x) a = (Machine.cell A E).run x a :=
  rfl

theorem putPut (v w : A) (x : Free (cell A) β) (a : A) :
    (Machine.cell A E).run (.request (.put v) fun _ => .request (.put w) fun _ => x) a =
      (Machine.cell A E).run (.request (.put w) fun _ => x) a :=
  rfl

theorem getPut (x : Free (cell A) β) (a : A) :
    (Machine.cell A E).run (.request .get fun v => .request (.put v) fun _ => x) a =
      (Machine.cell A E).run x a :=
  rfl

theorem putGet (v : A) (k : A → Free (cell A) β) (a : A) :
    (Machine.cell A E).run (.request (.put v) fun _ => .request .get k) a =
      (Machine.cell A E).run (.request (.put v) fun _ => k v) a :=
  rfl

end cell

end Prelude.Container
