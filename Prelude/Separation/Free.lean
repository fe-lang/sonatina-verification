import Prelude.Separation.Polynomial
import Prelude.Container.Verified

/-!
# Sequencing returning interactions

Rouvoet, Correct by Construction Language Implementations (TU Delft, 2021),
§4.8, pp. 95–96, places a recursive computation under the response wand.
The index of each subtree is the resource at which its caller resumes.
Interpreting this family in the sum of the indexed interfaces lets Aberlé's
FreeDep verify it (Compositional Program Verification with Polynomial
Functors in Dependent Type Theory, arXiv:2604.01303v1, §5.2 and App. D).

Pointwise bind continues at the returned index. Internal bind also carries
a separate frame through the tree (Rouvoet, §4.5, pp. 84–85).
-/

set_option autoImplicit false
set_option genInjectivity false

universe r c b x y z p q v w

namespace Prelude.PRSA.Poly

variable {R : Type r} [PRSA R]

/-- A well-founded tree. The three fields of impure unpack the dependent
separating conjunction in Step, exposing the recursive call to Lean. -/
inductive Free (P : Poly.{r,c,b} R) (X : R → Type x) : R → Type (max r c b x) where
  | pure {t} : X t → Free P X t
  | impure {a f t} (cmd : P.Cmd a) (e : Sep a f t)
      (k : Wand (P.Resp cmd) (Free P X) f) : Free P X t

namespace Free

variable {P : Poly.{r,c,b} R} {X : R → Type x} {Y : R → Type y} {t a f : R}
  {S : Spec.{r,c,b,p,q} P} {D : (u : R) → X u → Type v} {E : (u : R) → Y u → Type w}

/-- Form a node directly from the separating rule. -/
def step (s : P.Step (P.Free X) t) : P.Free X t := .impure s.px s.sep s.qx

/-- Keep the index on every issue and result. Each reply selects the
subtree at its actual resumption index. -/
def toFree : {t : R} → P.Free X t → Container.Free (Container.sigma P.signature) (Sigma X)
  | t, .pure x => .pure ⟨t, x⟩
  | t, .impure cmd e k => .request ⟨t, cmd, e⟩ fun d => toFree (k d.2.split d.2.value)

/-- Each admission, postcondition and result witness belongs to the
ordinary dependent verification of this interpretation. -/
abbrev Verified (S : P.Spec) (D : (u : R) → X u → Type v) (m : P.Free X t) :=
  Container.FreeDep (Container.DepPoly.sigma S) (fun x : Sigma X => D x.1 x.2) m.toFree

/-- The continuation must establish the goal for every admitted reply. -/
def Verified.step {s : P.Step (P.Free X) t}
    (w : Verify S (fun _ m => Verified S D m) s) : Verified S D (Free.step s) :=
  let h := (verifyIso _ _ s).to w
  .request h.1 h.2

def run (m : P.Free X t) (p : Container.Section (Container.sigma P.signature)) : Sigma X :=
  m.toFree.run p

def Verified.run {m : P.Free X t} {p : Container.Section (Container.sigma P.signature)}
    (h : Verified S D m) (ok : Container.Evidence (Container.DepPoly.sigma S) p) :
    D (m.run p).1 (m.run p).2 :=
  Container.FreeDep.run ok h

/-- A single call returns the reply together with its actual resumption
split. The result can be reissued without a transport along Eqv. -/
def call (s : P.Issue t) : P.Free (P.Reply s) t :=
  .impure s.cmd s.split fun j y => .pure ⟨j, y⟩

def Verified.call (s : P.Issue t) (h : (S t).Pre s) :
    Verified S (fun u d => (S t).Post s h ⟨u, d⟩) (Free.call s) :=
  Container.FreeDep.call (r := Container.DepPoly.sigma S) ⟨t, s⟩ h

/-- Replace leaves without changing the issued commands or their splits. -/
def bind : {t : R} → P.Free X t → ((u : R) → X u → P.Free Y u) → P.Free Y t
  | _, .pure x, k => k _ x
  | _, .impure cmd e next, k => .impure cmd e fun j y => (next j y).bind k

private theorem recChain {α : Type x} (G : α → Type v) {u₁ u₂ u₃ : α} (p : u₁ = u₂) (q : u₂ = u₃)
    {x₁ : G u₁} {x₂ : G u₂} {x₃ : G u₃}
    (first : Eq.rec (motive := fun z _ => G z) x₁ p = x₂)
    (second : Eq.rec (motive := fun z _ => G z) x₂ q = x₃) :
    Eq.rec (motive := fun z _ => G z) x₁ (p.trans q) = x₃ := by
  cases p; cases q; exact first.trans second

/-- Compare each issue of the prefix once. At a return, use the supplied
comparison of the two continuations directly. Substitution supplies the
comparison for the remaining source tree here. -/
private theorem bindAgreement (k : (u : R) → X u → P.Free Y u)
    (other : Sigma X → Container.Free (Container.sigma P.signature) (Sigma Y))
    (agree : ∀ x : Sigma X, Container.Free.Agreement (other x) (k x.1 x.2).toFree) :
    {t : R} → (m : P.Free X t) →
    Container.Free.Agreement (m.toFree.bind other) (m.bind k).toFree
  | t, .pure x => agree ⟨t, x⟩
  | t, .impure cmd e next =>
    .request (C := Container.sigma P.signature) ⟨t, cmd, e⟩ fun d =>
      bindAgreement k other agree (next d.2.split d.2.value)

/-- Sequencing commutes with interpretation at every reply. -/
theorem toFreeBind (k : (u : R) → X u → P.Free Y u) (m : P.Free X t) :
    Container.Free.Agreement (m.toFree.bind fun x => (k x.1 x.2).toFree) (m.bind k).toFree :=
  bindAgreement k _ (fun x => .refl (k x.1 x.2).toFree) m

/-- The ordinary bind passes the actual witness to the indexed continuation. -/
def Verified.bind {k : (u : R) → X u → P.Free Y u} {m : P.Free X t} (h : Verified S D m)
    (ok : (u : R) → (x : X u) → D u x → Verified S E (k u x)) : Verified S E (m.bind k) :=
  Container.FreeDep.reindex (toFreeBind k m)
    (Container.FreeDep.bind h (fun x => ok x.1 x.2))

/-- The unit and associativity laws concern all branches of the indexed
interpretation. Neither operation introduces a frame. -/
theorem pureBind (x : X t) (k : (u : R) → X u → P.Free Y u) :
    (pure x).bind k = k t x := rfl

theorem bindPure (m : P.Free X t) :
    Container.Free.Agreement (m.bind fun _ x => .pure x).toFree m.toFree :=
  (toFreeBind (fun _ x => .pure x) m).symm.trans (Container.Free.bindPure m.toFree)

theorem bindAssoc {Z : R → Type z} (k : (u : R) → X u → P.Free Y u)
    (l : (u : R) → Y u → P.Free Z u) : {t : R} → (m : P.Free X t) →
    Container.Free.Agreement ((m.bind k).bind l).toFree
      (m.bind fun u x => (k u x).bind l).toFree
  | _, .pure x => .refl ((k _ x).bind l).toFree
  | t, .impure cmd e next =>
    .request (C := Container.sigma P.signature) ⟨t, cmd, e⟩ fun d =>
      bindAssoc k l (next d.2.split d.2.value)

/-- Both computations return the same pair of resumption index and value. -/
theorem runBind (p : Container.Section (Container.sigma P.signature))
    (k : (u : R) → X u → P.Free Y u) (m : P.Free X t) :
    (m.bind k).run p = (k (m.run p).1 (m.run p).2).run p :=
  ((toFreeBind k m).symm.run (Homotopy.refl p)).trans
    (Container.Free.runBind p (fun x => (k x.1 x.2).toFree) m.toFree)

/-- Execution recovers the exact evidence computed by the continuation. -/
theorem Verified.runBind {p : Container.Section (Container.sigma P.signature)}
    (e : Container.Evidence (Container.DepPoly.sigma S) p)
    {k : (u : R) → X u → P.Free Y u} (ok : (u : R) → (x : X u) → D u x → Verified S E (k u x))
    {m : P.Free X t} (h : Verified S D m) :
    Eq.rec (motive := fun z _ => E z.1 z.2)
      ((Verified.bind (k := k) h ok).run e) (Free.runBind p k m) =
      (ok _ _ (Verified.run h e)).run e :=
  let j := toFreeBind k m
  let next := fun x : Sigma X => (k x.1 x.2).toFree
  let proof := fun x : Sigma X => ok x.1 x.2
  recChain (fun z : Sigma Y => E z.1 z.2) (j.symm.run (Homotopy.refl p))
    (Container.Free.runBind p next m.toFree)
    (Container.FreeDep.runReindexBack e j (Container.FreeDep.bind h proof))
    (Container.FreeDep.runBind e (f := next) proof h)

-- A new issue supplies the sent resource first. A resumption supplies
-- the frame first. Use the given witness whenever its orientation fits,
-- since PRSA does not require comm (comm σ) to recover σ.
private def withFrame : {a : R} → P.Free X a → {f t : R} →
    Sep a f t ⊕ Sep f a t → Wand X (P.Free Y) f → P.Free Y t
  | _, .pure x, _, _, σ, k => k (Sum.elim comm id σ) x
  | a, .impure cmd e next, f, _, σ, k =>
    let s : P.Step (fun b => {u : R} → Sep f b u → P.Free Y u) a :=
      ⟨cmd, e, fun j y => fun {_} i => Free.withFrame (next j y) (.inr i) k⟩
    step (s.under (Sum.elim id comm σ) (fun j resume => resume j))

/-- A local contract is insensitive to the extra frame. At each reply
the induction hypothesis receives the very split used for resumption. -/
private def Verified.withFrame {A : Contract.{r,c,b,p,q} P} :
    {a : R} → {m : P.Free X a} → Verified A.framed D m →
    {f t : R} → (σ : Sep a f t ⊕ Sep f a t) → {k : Wand X (P.Free Y) f} →
    DWand.At f X (fun j x => D _ x → Verified A.framed E (k j x)) →
    Verified A.framed E (Free.withFrame m σ k)
  | _, .pure x, h, _, _, σ, _, ok => ok (Sum.elim comm id σ) x h.result
  | a, .impure cmd e next, h, f, _, σ, k, ok =>
    let s : P.Step (fun b => {u : R} → Sep f b u → P.Free Y u) a :=
      ⟨cmd, e, fun j y => fun {_} i => Free.withFrame (next j y) (.inr i) k⟩
    let w : Verify A.framed
        (fun b resume => {u : R} → (i : Sep f b u) → Verified A.framed E (resume i)) s :=
      ⟨h.parts.1, fun j y post => fun {_} i =>
        Verified.withFrame (A := A) (m := next j y)
          (h.parts.2 ⟨_, j, y⟩ post) (.inr i) (k := k) ok⟩
    Verified.step (Verify.under (A := A) (k := fun j resume => resume j)
      w (Sum.elim id comm σ) (fun j _ proof => proof j))

/-- Internal bind with the frame in the orientation expected by the wand. -/
def under (m : P.Free X a) (σ : Sep f a t) (k : Wand X (P.Free Y) f) : P.Free Y t :=
  withFrame m (.inr σ) k

def Verified.under {A : Contract.{r,c,b,p,q} P} {m : P.Free X a}
    (h : Verified A.framed D m) (σ : Sep f a t) {k : Wand X (P.Free Y) f}
    (ok : DWand.At f X (fun j x => D _ x → Verified A.framed E (k j x))) :
    Verified A.framed E (m.under σ k) :=
  Verified.withFrame (A := A) (m := m) (k := k) h (.inr σ) ok

end Free

/-! ## Verified implementation substitution

At a local boundary P describes commands. At a caller boundary use
P.expanded, so that each implementation must return the source reply
and its split at the resource index reached by the target computation.
See C. B. Aberlé, Compositional Program Verification with Polynomial
Functors in Dependent Type Theory, arXiv:2604.01303v1 (2026), §5.2,
Definition 5.2 and Appendix D, pp. 26–27. -/

universe c' b' c'' b'' p' q' p'' q''

variable {P : Poly.{r,c,b} R} {Q : Poly.{r,c',b'} R} {U : Poly.{r,c'',b''} R}
  {X : R → Type x} {D : (u : R) → X u → Type v} {t : R}

/-- Implement each command by a target computation starting with its resources. -/
abbrev Impl (P : Poly.{r,c,b} R) (Q : Poly.{r,c',b'} R) :=
  (a : R) → (c : P.Cmd a) → Q.Free (P.Resp c) a

namespace Impl

def toImpl (f : Impl P Q) :
    Container.Impl (Container.sigma P.atIndex) (Container.sigma Q.signature) :=
  fun s => (f s.1 s.2).toFree

/-- The ordinary specification at each issued command and chosen admission. -/
abbrev Verified (f : Impl P Q) (A : P.Contract) (T : Q.Spec) :=
  Container.ImplDep (Container.DepPoly.sigma A) (Container.DepPoly.sigma T) f.toImpl

/-- The caller keeps its frame through the implementation. The final split
and local result jointly constitute the reply to the original issue. -/
def extend (f : Impl P Q) : Impl P.expanded Q :=
  fun _ s => Free.withFrame (f s.sent s.cmd) (.inl s.split) (fun j y => .pure ⟨j, y⟩)

def Verified.extend {f : Impl P Q} {A : P.Contract} {B : Q.Contract}
    (ok : f.Verified A B.framed) : f.extend.Verified A.framed B.framed :=
  fun ⟨t, s⟩ h =>
    let D := fun u y => (A s.sent).Post s.cmd h ⟨u, y⟩
    let E := fun u d => (A.framed t).Post s h ⟨u, d⟩
    let k : Wand (P.Resp s.cmd) (Q.Free (P.Reply s)) s.frame := fun j y => .pure ⟨j, y⟩
    Free.Verified.withFrame (A := B) (D := D) (E := E) (k := k)
      (m := f s.sent s.cmd) (ok ⟨s.sent, s.cmd⟩ h) (.inl s.split) (fun _ _ post => .pure post)

end Impl

namespace Free

variable {f : Impl P.expanded Q} {S : Spec.{r,c,b,p,q} P} {T : Spec.{r,c',b',p',q'} Q}

/-- The implementation returns a source reply at the precise index
where the translated continuation starts. -/
def subst (f : Impl P.expanded Q) : {t : R} → P.Free X t → Q.Free X t
  | _, .pure x => .pure x
  | t, .impure cmd e next =>
    (f t ⟨cmd, e⟩).bind fun _ d => subst f (next d.split d.value)

/-- The ordinary implementation performs the same calls and routes every
reply identically, even along paths a particular provider never takes. -/
theorem toFreeSubst (f : Impl P.expanded Q) : {t : R} → (m : P.Free X t) →
    Container.Free.Agreement (m.toFree.subst f.toImpl) (m.subst f).toFree
  | _, .pure _ => .pure rfl
  | t, .impure cmd e next =>
    let k := fun u (d : P.Reply ⟨cmd, e⟩ u) => subst f (next d.split d.value)
    bindAgreement k (fun d => (next d.2.split d.2.value).toFree.subst f.toImpl)
      (fun d => toFreeSubst f (next d.2.split d.2.value)) (f t ⟨cmd, e⟩)

/-- Feed the implementation's postcondition to the original continuation
at the same reply and the same admission. -/
def Verified.subst (ok : f.Verified S T) {m : P.Free X t} (h : Verified S D m) :
    Verified T D (m.subst f) :=
  Container.FreeDep.reindex (toFreeSubst f m) (Container.FreeDep.subst ok h)

/-- Run the lowered program or supply the abstract program with the
provider implemented by f. Both runs return the same index and value. -/
theorem runSubst (f : Impl P.expanded Q) (p : Container.Section (Container.sigma Q.signature))
    (m : P.Free X t) : (m.subst f).run p = m.run (f.toImpl.run p) :=
  ((toFreeSubst f m).symm.run (Homotopy.refl p)).trans
    (Container.Free.runSubst f.toImpl p m.toFree)

/-- The two executions compute the same witness after transport along
runSubst. The provider proof can carry data. -/
theorem Verified.runSubst (ok : f.Verified S T)
    {p : Container.Section (Container.sigma Q.signature)}
    (good : Container.Evidence (Container.DepPoly.sigma T) p)
    {m : P.Free X t} (h : Verified S D m) :
    Eq.rec (motive := fun z _ => D z.1 z.2)
      ((Verified.subst ok h).run good) (Free.runSubst f p m) =
      Verified.run h (Container.ImplDep.run ok good) :=
  let j := toFreeSubst f m
  recChain (fun z : Sigma X => D z.1 z.2) (j.symm.run (Homotopy.refl p))
    (Container.Free.runSubst f.toImpl p m.toFree)
    (Container.FreeDep.runReindexBack good j (Container.FreeDep.subst ok h))
    (Container.FreeDep.runSubst ok good h)

end Free

namespace Impl

/-- A local adapter or indexed lens is an implementation with one call.
The backward component computes the reply at the target's return index. -/
def ofMap (l : P.Map Q.expanded) : Impl P Q :=
  fun a c => (Free.call (l a c).1).bind fun u d => .pure ((l a c).2 u d)

def Verified.ofLift {l : P.Map Q.expanded} {A : P.Contract} {T : Q.Spec}
    (ok : l.Lift A T) : (ofMap l).Verified A T :=
  fun ⟨a, c⟩ h =>
    let w := ok a c h
    .request w.1 fun d post => .pure (w.2 d post)

/-- Replace the calls of f by g, preserving the original return predicate. -/
def trans (f : Impl P Q) (g : Impl Q.expanded U) : Impl P U :=
  fun a c => (f a c).subst g

def Verified.trans {f : Impl P Q} {g : Impl Q.expanded U}
    {A : Contract.{r,c,b,p,q} P} {T : Spec.{r,c',b',p',q'} Q}
    {V : Spec.{r,c'',b'',p'',q''} U}
    (ff : f.Verified A T) (gg : g.Verified T V) : (f.trans g).Verified A V :=
  fun ⟨a, c⟩ h => Free.Verified.subst gg (m := f a c)
    (D := fun u y => (A a).Post c h ⟨u, y⟩) (ff ⟨a, c⟩ h)

theorem toImplTrans (f : Impl P Q) (g : Impl Q.expanded U) :
    Container.Impl.Agreement (f.toImpl.trans g.toImpl) (f.trans g).toImpl :=
  fun ⟨a, c⟩ => Free.toFreeSubst g (f a c)

end Impl

/-- Performing two passes or substituting their composite agrees on every
branch, by the substitution law of the ordinary free monad. -/
theorem Free.substTrans (f : Impl P.expanded Q) (g : Impl Q.expanded U) (m : P.Free X t) :
    Container.Free.Agreement ((m.subst f).subst g).toFree (m.subst (f.trans g)).toFree :=
  let stage := (Free.toFreeSubst f m).symm.subst (Container.Impl.Agreement.refl g.toImpl)
  let compose := Container.Free.substTrans f.toImpl g.toImpl m.toFree
  let lower := (Container.Free.Agreement.refl m.toFree).subst (Impl.toImplTrans f g)
  (Free.toFreeSubst g (m.subst f)).symm.trans
    (stage.trans (compose.trans (lower.trans (Free.toFreeSubst (f.trans g) m))))

/-! ## What a continuation requires

For a fixed continuation, the required postcondition on a reply is
verification of the remaining computation at that reply. Bind supplies
one direction of this rule. The converse cuts the proof at each return
of the implementation, preserving the admissions of its calls. -/

namespace Free

variable {Y : R → Type y} {S : Spec.{r,c,b,p,q} P}
  {E : (u : R) → Y u → Type w} {k : (u : R) → X u → P.Free Y u}

abbrev demand (S : P.Spec) (E : (u : R) → Y u → Type w)
    (k : (u : R) → X u → P.Free Y u) (u : R) (x : X u) :=
  Verified S E (k u x)

def Verified.toDemand (k : (u : R) → X u → P.Free Y u) {m : P.Free X t}
    (h : Verified S E (m.bind k)) : Verified S (demand S E k) m :=
  Container.FreeDep.toDemand (fun x : Sigma X => (k x.1 x.2).toFree)
    (x := m.toFree) (h.reindex (toFreeBind k m).symm)

def Verified.ofDemand {m : P.Free X t} (h : Verified S (demand S E k) m) :
    Verified S E (m.bind k) :=
  Verified.bind (k := k) h fun _ _ proof => proof

/-- Running the extracted continuation proof gives exactly the witness
of the enclosing computation, including any data it carries. -/
theorem Verified.runToDemand {p : Container.Section (Container.sigma P.signature)}
    (good : Container.Evidence (Container.DepPoly.sigma S) p)
    (k : (u : R) → X u → P.Free Y u) {m : P.Free X t} (h : Verified S E (m.bind k)) :
    Eq.rec (motive := fun z _ => E z.1 z.2) (h.run good) (Free.runBind p k m) =
      ((Verified.toDemand k (m := m) h).run good).run good :=
  let j := (toFreeBind k m).symm
  let next := fun x : Sigma X => (k x.1 x.2).toFree
  recChain (fun z : Sigma Y => E z.1 z.2) (j.run (Homotopy.refl p))
    (Container.Free.runBind p next m.toFree) (Container.FreeDep.runReindex good j h)
    (Container.FreeDep.runToDemand good next (x := m.toFree) (h.reindex j))

end Free

/-! ## A shared implementation

When the same implementation fills several calls, each continuation can
depend on its replies to later calls. The ordinary implementation
specification records the target runs possible at an admission. -/

namespace Impl

/-- The ordinary specification at each input index. -/
def spec (f : Impl P Q) (T : Q.Spec) : P.Contract := fun a =>
  let S := f.toImpl.spec (Container.DepPoly.sigma T)
  { Pre := fun c => S.Pre ⟨a, c⟩, Post := fun c => S.Post ⟨a, c⟩ }

def specDep (f : Impl P Q) (T : Q.Spec) : f.Verified (f.spec T) T :=
  f.toImpl.specDep (Container.DepPoly.sigma T)

end Impl

namespace Free.Verified

variable {T : Spec.{r,c',b',p',q'} Q}

/-- Recover verification of the caller against the implementation's runs.
The converse is substitution with f.specDep. -/
def toSpec (f : Impl P.expanded Q) {m : P.Free X t} (h : Verified T D (m.subst f)) :
    Verified (f.spec T) D m :=
  Container.FreeDep.toSpec f.toImpl (x := m.toFree) (h.reindex (Free.toFreeSubst f m).symm)

/-- Running the recovered proof with the induced provider computes
the same result witness as the original proof of the lowering. -/
theorem runToSpec (f : Impl P.expanded Q)
    {p : Container.Section (Container.sigma Q.signature)}
    (good : Container.Evidence (Container.DepPoly.sigma T) p)
    {m : P.Free X t} (h : Verified T D (m.subst f)) :
    Eq.rec (motive := fun z _ => D z.1 z.2) (h.run good) (Free.runSubst f p m) =
      (toSpec f (m := m) h).run (Container.ImplDep.run (f.specDep T) good) :=
  let j := (Free.toFreeSubst f m).symm
  recChain (fun z : Sigma X => D z.1 z.2) (j.run (Homotopy.refl p))
    (Container.Free.runSubst f.toImpl p m.toFree) (Container.FreeDep.runReindex good j h)
    (Container.FreeDep.runToSpec f.toImpl good (x := m.toFree) (h.reindex j))

private theorem cancelTransport {A : Type x} (G : A → Type v) {a b : A} (e : a = b)
    {x y : G a} (same : Eq.rec (motive := fun z _ => G z) x e =
      Eq.rec (motive := fun z _ => G z) y e) : x = y := by
  cases e
  exact same

/-- Factor the proof through the source and substitute back. The resulting
verification computes exactly the original witness at each total provider. -/
theorem recoverSubst {m : P.Free X t}
    (f : Impl P.expanded Q) (h : Verified T D (m.subst f))
    {p : Container.Section (Container.sigma Q.signature)}
    (good : Container.Evidence (Container.DepPoly.sigma T) p) :
    let recovered := toSpec f (m := m) h
    (subst (f.specDep T) recovered).run good = h.run good :=
  let G := fun z : Sigma X => D z.1 z.2
  let e := Free.runSubst f p m
  let w := toSpec f (m := m) h
  let same := (runSubst (f.specDep T) good w).trans
    (runToSpec f good (m := m) h).symm
  cancelTransport G e same

/-- Extract the continuation obligation and bind it back. Both executions
compute the same dependent witness at the actual return index. -/
theorem recoverBind {Y : R → Type y} {S : Spec.{r,c,b,p,q} P}
    {E : (u : R) → Y u → Type w} {m : P.Free X t}
    (k : (u : R) → X u → P.Free Y u) (h : Verified S E (m.bind k))
    {p : Container.Section (Container.sigma P.signature)}
    (good : Container.Evidence (Container.DepPoly.sigma S) p) :
    let recovered := toDemand k (m := m) h
    (ofDemand (k := k) recovered).run good = h.run good :=
  let G := fun z : Sigma Y => E z.1 z.2
  let e := Free.runBind p k m
  let w := toDemand k (m := m) h
  let same := (runBind good (k := k) (fun _ _ proof => proof) w).trans
    (runToDemand good k (m := m) h).symm
  cancelTransport G e same

end Free.Verified

/-! ## Retaining a resource through lowering

At every issue the admission identifies a protected part of the frame.
The provider still owes the original postcondition at the chosen admission.
This constrains the splits at interaction boundaries. Accesses inside a
provider require a separate argument about its implementation. -/

namespace Retain

variable {Y : R → Type y} {f : R} {E : (u : R) → Y u → Type w}

/-- The protected resource must remain inside the retained side of every issue. -/
def keeps (f : R) (S : Spec.{r,c,b,p,q} P) : P.Spec := fun t =>
  { Pre := fun s => (S t).Pre s × ((localPart : R) × Sep localPart f s.frame)
    Post := fun s h d => (S t).Post s h.1 d }

variable {S : Spec.{r,c,b,p,q} P} {s : P.Issue t}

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

end Prelude.PRSA.Poly
