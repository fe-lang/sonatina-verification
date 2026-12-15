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

/-- A map of issues at each input index with a contravariant map of replies
at each resumption index. Both indices are preserved by construction. -/
structure Lens (P : Poly.{r,c,b} R) (Q : Poly.{r,c',b'} R) where
  send : {t : R} → P.Issue t → Q.Issue t
  back : {t u : R} → (s : P.Issue t) → Q.Reply (send s) u → P.Reply s u

namespace Lens

def id (P : Poly R) : Lens P P where
  send s := s
  back _ d := d

def trans (l : Lens P Q) (m : Lens Q T) : Lens P T where
  send s := m.send (l.send s)
  back s d := l.back s (m.back (l.send s) d)

def idTrans (l : Lens P Q) : (id P).trans l ≡ l := .refl
def transId (l : Lens P Q) : l.trans (id Q) ≡ l := .refl
def transAssoc (l : Lens P Q) (m : Lens Q T) (n : Lens T U) :
    (l.trans m).trans n ≡ l.trans (m.trans n) := .refl

/-- Forget the indexing constraint on the backward map. -/
def hom (l : Lens P Q) (t : R) : Container.Hom (P.signature t) (Q.signature t) where
  shape := l.send
  position s d := ⟨d.1, l.back s d.2⟩

def homTrans (l : Lens P Q) (m : Lens Q T) (t : R) :
    (l.trans m).hom t ≡ (l.hom t).trans (m.hom t) := .refl

/-- Keep the caller's continuation. Supply the reply chosen by the backward map. -/
def apply (l : Lens P Q) (a : P.Step X t) : Q.Step X t :=
  let z := (P.expose X t).to a
  (Q.expose X t).inv ⟨l.send z.1, fun d => z.2 ((l.hom t).position z.1 d)⟩

def applyId (a : P.Step X t) : (id P).apply a ≡ a := .refl

def applyTrans (l : Lens P Q) (m : Lens Q T) (a : P.Step X t) :
    (l.trans m).apply a ≡ m.apply (l.apply a) := .refl

/-- Translating a caller or wrapping its provider gives the same next index
and result, for every returning provider. -/
def runApply (l : Lens P Q) (a : P.Step X t) (p : Container.Section (Q.signature t)) :
    run (l.apply a) p ≡ run a ((l.hom t).run p) := .refl

/-- It suffices to compare the outgoing issue and backward routing at this
call site. No equality of functions or of unrelated issues is needed. -/
def runAgreement {l m : Lens P Q} (a : P.Step X t)
    (same : Container.Ext.Agreement (Q.signature t)
      ((l.hom t).component ⟨a.px, a.sep⟩) ((m.hom t).component ⟨a.px, a.sep⟩))
    (p : Container.Section (Q.signature t)) :
    run (l.apply a) p ≡ run (m.apply a) p :=
  Identity.cong (fun d : (P.signature t).Pos ⟨a.px, a.sep⟩ =>
    Sigma.mk (β := X) d.1 (a.qx d.2.split d.2.value))
    (same.run (f := p) (g := p) (fun _ => .refl))

def natural (l : Lens P Q) (g : (u : R) → X u → Y u) (a : P.Step X t) :
    l.apply (P.mapStep g a) ≡ Q.mapStep g (l.apply a) := .refl

/-- Dependent evidence over this particular lens. The target admission depends
on the source admission. Its postcondition must imply the source obligation
at the reply actually returned by the lens. -/
structure Lift (l : Lens P Q) (A : P.Spec) (B : Q.Spec) where
  pre : {t : R} → (s : P.Issue t) → (A t).Pre s → (B t).Pre (l.send s)
  post : {t : R} → (s : P.Issue t) → (h : (A t).Pre s) →
    (d : (Q.signature t).Pos (l.send s)) → (B t).Post (l.send s) (pre s h) d →
      (A t).Post s h ((l.hom t).position s d)

namespace Lift

variable {l : Lens P Q} {m : Lens Q T}
  {A : P.Spec} {B : Q.Spec} {C : T.Spec}

def id (A : P.Spec) : (Lens.id P).Lift A A where
  pre _ h := h
  post _ _ _ u := u

def trans (f : l.Lift A B) (g : m.Lift B C) : (l.trans m).Lift A C where
  pre s h := g.pre (l.send s) (f.pre s h)
  post s h d w := f.post s h _ (g.post (l.send s) (f.pre s h) d w)

/-- Translate the evidence for this caller with the same reply as the term. -/
def check (f : l.Lift A B) {D : (u : R) → X u → Type v} {a : P.Step X t}
    (w : Check A D a) : Check B D (l.apply a) :=
  let s := ((P.expose X t).to a).1
  ⟨f.pre s w.1, fun d post => w.2 _ (f.post s w.1 d post)⟩

def checkTrans (f : l.Lift A B) (g : m.Lift B C)
    {D : (u : R) → X u → Type v} {a : P.Step X t} (w : Check A D a) :
    (f.trans g).check w ≡ g.check (f.check w) := .refl

/-- A returning provider supplies the actual resumption split. A proof about
all compatible replies alone cannot supply that split. -/
def provider (f : l.Lift A B) {p : Container.Section (Q.signature t)}
    (ok : Container.Evidence (B t) p) :
    Container.Evidence (A t) ((l.hom t).run p) :=
  fun s h => f.post s h _ (ok _ (f.pre s h))

def runCheck (f : l.Lift A B) {D : (u : R) → X u → Type v} {a : P.Step X t}
    (w : Check A D a) {p : Container.Section (Q.signature t)} (ok : Container.Evidence (B t) p) :
    (f.check w).run ok ≡ w.run (f.provider ok) := .refl

end Lift
end Lens

/-- A local contract can mention the command and the resources of its reply.
The caller's split is outside its scope. -/
structure Contract (P : Poly.{r,c,b} R) where
  Pre : {a : R} → P.Cmd a → Type p
  Post : {a : R} → (c : P.Cmd a) → Pre c → (u : R) → P.Resp c u → Type q

/-- Use the same local contract in any compatible frame. A direction still
has to provide its resumption split. -/
def Contract.framed (A : Contract P) : P.Spec := fun _ =>
  { Pre := fun s => A.Pre s.cmd
    Post := fun s h d => A.Post s.cmd h _ d.2.value }

/-- A translation that only sees the source command and its resource. Each
result consists of a target command separated from a response decoder. -/
structure Local (P : Poly.{r,c,b} R) (Q : Poly.{r,c',b'} R) where
  issue : {a : R} → (c : P.Cmd a) → Q.Step (P.Resp c) a

namespace Local

/-- Reassociate a local split with the caller's split. On return, give the
decoder its retained part and the reply before resuming the original caller. -/
def extend (f : Local P Q) : Lens P Q where
  send s :=
    let z := f.issue s.cmd
    ⟨z.px, (assoc z.sep s.split).2.1⟩
  back s d :=
    let z := f.issue s.cmd
    let held := (assoc z.sep s.split).2.2
    let w := assoc (comm held) d.split
    ⟨w.2.1, z.qx w.2.2 d.value⟩

/-- Fuse two adapters locally. Comparing its extension with the two staged
extensions requires coherence of the chosen resource compositions. -/
def fuse (f : Local P Q) (g : Local Q T) : Local P T where
  issue c := g.extend.apply (f.issue c)

/-- Verify the decoder once on the resources of the command alone. -/
structure Verified (f : Local P Q) (A : Contract P) (B : Contract Q) where
  check : {a : R} → (c : P.Cmd a) → (h : A.Pre c) →
    Check B.framed (A.Post c h) (f.issue c)

namespace Verified

variable {f : Local P Q} {g : Local Q T}
  {A : Contract P} {B : Contract Q} {C : Contract T}

/-- The outer caller gets its own resumption split. The local proof consumes
only the inner one, exactly as the decoder does. -/
def extend (ok : f.Verified A B) : f.extend.Lift A.framed B.framed where
  pre s h := (ok.check s.cmd h).1
  post s h d w :=
    let held := (assoc (f.issue s.cmd).sep s.split).2.2
    let inner := (assoc (comm held) d.2.split).2.2
    (ok.check s.cmd h).2 ⟨_, inner, d.2.value⟩ w

/-- A fused adapter satisfies the local contract. This alone does not give
agreement on the witnesses a caller receives. -/
def fuse (ok : f.Verified A B) (ok' : g.Verified B C) :
    (f.fuse g).Verified A C where
  check c h := ok'.extend.check (ok.check c h)

end Verified
end Local
end Prelude.PRSA.Poly
