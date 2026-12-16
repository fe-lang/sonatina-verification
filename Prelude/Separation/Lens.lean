import Prelude.Container.Action
import Prelude.Separation.Polynomial

/-!
# Translating one resource-sensitive interaction

A local adapter is an operation in the separation logic. Extending it across
the caller's frame gives an indexed polynomial lens. Lens composition is
pointwise. Fusing local adapters uses reassociation and needs a separate
coherence argument to agree with composition under a caller.
-/

set_option autoImplicit false
set_option genInjectivity false

universe r c b c' b' c'' b'' c''' b''' x y v p q

namespace Prelude.PRSA.Poly

variable {R : Type r} [PRSA R] {P : Poly.{r,c,b} R} {Q : Poly.{r,c',b'} R}
  {T : Poly.{r,c'',b''} R} {U : Poly.{r,c''',b'''} R}
  {X : R → Type x} {Y : R → Type y} {t : R}

/-- At each caller index, send an issue forward and route a reply back
at exactly the same resumption index. -/
abbrev Lens (P : Poly.{r,c,b} R) (Q : Poly.{r,c',b'} R) :=
  P.expanded.Map Q.expanded

namespace Lens

abbrev id (P : Poly R) : Lens P P := Container.DepPoly.Map.id P.expanded

abbrev trans (l : Lens P Q) (m : Lens Q T) : Lens P T :=
  Container.DepPoly.Map.trans l m

abbrev send (l : Lens P Q) {t : R} (s : P.Issue t) : Q.Issue t := (l t s).1

theorem idTrans (l : Lens P Q) : (id P).trans l = l := rfl
theorem transId (l : Lens P Q) : l.trans (id Q) = l := rfl
theorem transAssoc (l : Lens P Q) (m : Lens Q T) (n : Lens T U) :
    (l.trans m).trans n = l.trans (m.trans n) := rfl

theorem homTrans (l : Lens P Q) (m : Lens Q T) (t : R) :
    (l.trans m).hom t = (l.hom t).trans (m.hom t) := rfl

/-- Keep the caller's continuation. Supply the reply chosen by the backward map. -/
def apply (l : Lens P Q) (a : P.Step X t) : Q.Step X t :=
  let z := (P.expose X t).to a
  (Q.expose X t).inv (z.comp (fun u => u) (l t z.1))

theorem applyId (a : P.Step X t) : (id P).apply a = a := rfl

theorem applyTrans (l : Lens P Q) (m : Lens Q T) (a : P.Step X t) :
    (l.trans m).apply a = m.apply (l.apply a) := rfl

/-- Translating a caller or wrapping its provider gives the same next index
and result, for every returning provider. -/
theorem runApply (l : Lens P Q) (a : P.Step X t) (p : Container.Section (Q.signature t)) :
    run (l.apply a) p = run a ((l.hom t).run p) := rfl

/-- It suffices to compare the outgoing issue and backward routing at this
call site. No equality of functions or of unrelated issues is needed. -/
theorem runAgreement {l m : Lens P Q} (a : P.Step X t)
    (same : Container.Ext.Agreement (Q.signature t)
      ((l.hom t).component ⟨a.px, a.sep⟩) ((m.hom t).component ⟨a.px, a.sep⟩))
    (p : Container.Section (Q.signature t)) :
    run (l.apply a) p = run (m.apply a) p :=
  congrArg (fun d : (P.signature t).Pos ⟨a.px, a.sep⟩ =>
    Sigma.mk (β := X) d.1 (a.qx d.2.split d.2.value))
    (same.run (f := p) (g := p) (fun _ => rfl))

theorem natural (l : Lens P Q) (g : (u : R) → X u → Y u) (a : P.Step X t) :
    l.apply (P.mapStep g a) = Q.mapStep g (l.apply a) := rfl

/-- A verified morphism at each input index. The underlying lens preserves
the resumption index of each reply. -/
abbrev Lift (l : Lens P Q) (A : P.Spec) (B : Q.Spec) :=
  Container.DepPoly.Map.Lift l A B

namespace Lift

variable {l : Lens P Q} {m : Lens Q T}
  {A : P.Spec} {B : Q.Spec} {C : T.Spec}

abbrev id (A : P.Spec) : (Lens.id P).Lift A A :=
  Container.DepPoly.Map.Lift.id (S := P.expanded) A

abbrev trans (f : l.Lift A B) (g : m.Lift B C) : (l.trans m).Lift A C :=
  Container.DepPoly.Map.Lift.trans f g

/-- Translate the evidence for this caller with the same reply as the term. -/
def check (f : l.Lift A B) {D : (u : R) → X u → Type v} {a : P.Step X t}
    (w : Check A D a) : Check B D (l.apply a) :=
  let s := ((P.expose X t).to a).1
  w.comp ((l.hom t).position s) (f t s w.1)

theorem checkTrans (f : l.Lift A B) (g : m.Lift B C)
    {D : (u : R) → X u → Type v} {a : P.Step X t} (w : Check A D a) :
    (f.trans g).check w = g.check (f.check w) := rfl

/-- A returning provider supplies the actual resumption split. A proof about
all compatible replies alone cannot supply that split. -/
def provider (f : l.Lift A B) {p : Container.Section (Q.signature t)}
    (ok : Container.Evidence (B t) p) :
    Container.Evidence (A t) ((l.hom t).run p) :=
  fun s h => (f t s h).eval ok

theorem runCheck (f : l.Lift A B) {D : (u : R) → X u → Type v} {a : P.Step X t}
    (w : Check A D a) {p : Container.Section (Q.signature t)} (ok : Container.Evidence (B t) p) :
    (f.check w).run ok = w.run (f.provider ok) := rfl

end Lift
end Lens

/-- A local adapter receives the command alone. Its result is one step of
the target interface, with the source response as continuation result. -/
abbrev Local (P : Poly.{r,c,b} R) (Q : Poly.{r,c',b'} R) := P.Map Q.expanded

namespace Local

def mk (issue : {a : R} → (c : P.Cmd a) → Q.Step (P.Resp c) a) : Local P Q :=
  fun a c => (Q.expose (P.Resp c) a).to (issue c)

def issue (f : Local P Q) {a : R} (c : P.Cmd a) : Q.Step (P.Resp c) a :=
  (Q.expose (P.Resp c) a).inv (f a c)

/-- The caller retains its own frame. Package the outer return split
together with the response decoded by the local adapter. -/
def extend (f : Local P Q) : Lens P Q :=
  fun t s => (Q.expose (P.Reply s) t).to
    ((f.issue s.cmd).under s.split (fun j y => ⟨j, y⟩))

/-- The second adapter runs under the first one's continuation. Equating
the result under a caller with staged translation requires coherence. -/
def fuse (f : Local P Q) (g : Local Q T) : Local P T :=
  Container.DepPoly.Map.trans f g.extend

abbrev Verified (f : Local P Q) (A : Contract P) (B : Contract Q) :=
  Container.DepPoly.Map.Lift f A B.framed

namespace Verified

variable {f : Local P Q} {g : Local Q T}
  {A : Contract P} {B : Contract Q} {C : Contract T}

/-- Lift the local proof along the same extension as its implementation. -/
def extend (ok : f.Verified A B) : f.extend.Lift A.framed B.framed :=
  fun t s h =>
    let D := fun u y => (A s.sent).Post s.cmd h ⟨u, y⟩
    let E := fun u d => (A.framed t).Post s h ⟨u, d⟩
    let k : Wand (P.Resp s.cmd) (P.Reply s) s.frame := fun j y => ⟨j, y⟩
    let w := (verifyIso B.framed D (f.issue s.cmd)).inv (ok s.sent s.cmd h)
    (verifyIso B.framed E _).to
      (Verify.under (A := B) (D := D) (E := E) (k := k) w s.split (fun _ _ post => post))

def fuse (ok : f.Verified A B) (ok' : g.Verified B C) :
    (f.fuse g).Verified A C :=
  Container.DepPoly.Map.Lift.trans ok ok'.extend

end Verified
end Local
end Prelude.PRSA.Poly
