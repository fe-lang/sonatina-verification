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
open scoped Prelude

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
  .request h fun _ post => .pure post

/-- Replace leaves without changing the issued commands or their splits. -/
def bind : {t : R} → P.Free X t → ((u : R) → X u → P.Free Y u) → P.Free Y t
  | _, .pure x, k => k _ x
  | _, .impure cmd e next, k => .impure cmd e fun j y => (next j y).bind k

/-- Interpreting after sequencing agrees at every reply with sequencing
the interpretations, including replies a particular provider never gives. -/
def toFreeBind (k : (u : R) → X u → P.Free Y u) : {t : R} → (m : P.Free X t) →
    Container.Free.Agreement (m.toFree.bind fun x => (k x.1 x.2).toFree) (m.bind k).toFree
  | _, .pure x => .refl (k _ x).toFree
  | t, .impure cmd e next =>
    .request (C := Container.sigma P.signature) ⟨t, cmd, e⟩ fun d =>
      toFreeBind k (next d.2.split d.2.value)

/-- Sequence the evidence in step with bind. At a leaf the continuation
gets the actual witness. No traversal of its output proof is needed. -/
def Verified.bind {k : (u : R) → X u → P.Free Y u} :
    {t : R} → {m : P.Free X t} → Verified S D m →
    ((u : R) → (x : X u) → D u x → Verified S E (k u x)) → Verified S E (m.bind k)
  | _, .pure x, h, ok => ok _ x h.result
  | _, .impure _ _ next, h, ok =>
    .request h.parts.1 fun d post =>
      Verified.bind (m := next d.2.split d.2.value) (h.parts.2 d post) ok

/-- The unit and associativity laws concern all branches of the indexed
interpretation. Neither operation introduces a frame. -/
def pureBind (x : X t) (k : (u : R) → X u → P.Free Y u) :
    (pure x).bind k ≡ k t x := .refl

def bindPure (m : P.Free X t) :
    Container.Free.Agreement (m.bind fun _ x => .pure x).toFree m.toFree :=
  (toFreeBind (fun _ x => .pure x) m).symm.trans (Container.Free.bindPure m.toFree)

def bindAssoc {Z : R → Type z} (k : (u : R) → X u → P.Free Y u)
    (l : (u : R) → Y u → P.Free Z u) : {t : R} → (m : P.Free X t) →
    Container.Free.Agreement ((m.bind k).bind l).toFree
      (m.bind fun u x => (k u x).bind l).toFree
  | _, .pure x => .refl ((k _ x).bind l).toFree
  | t, .impure cmd e next =>
    .request (C := Container.sigma P.signature) ⟨t, cmd, e⟩ fun d =>
      bindAssoc k l (next d.2.split d.2.value)

/-- Both computations return the same pair of resumption index and value. -/
def runBind (p : Container.Section (Container.sigma P.signature))
    (k : (u : R) → X u → P.Free Y u) : {t : R} → (m : P.Free X t) →
    (m.bind k).run p ≡ (k (m.run p).1 (m.run p).2).run p
  | _, .pure _ => .refl
  | t, .impure cmd e next =>
    let d := p ⟨t, cmd, e⟩
    runBind p k (next d.2.split d.2.value)

/-- Execution recovers the exact evidence computed by the continuation
after transport along the result law. -/
def Verified.runBind {p : Container.Section (Container.sigma P.signature)}
    (e : Container.Evidence (Container.DepPoly.sigma S) p)
    {k : (u : R) → X u → P.Free Y u} (ok : (u : R) → (x : X u) → D u x → Verified S E (k u x)) :
    {t : R} → {m : P.Free X t} → (h : Verified S D m) →
    Identity.transport (fun z : Sigma Y => E z.1 z.2) (Free.runBind p k m)
      ((Verified.bind (k := k) h ok).run e) ≡
      (ok _ _ (Verified.run h e)).run e
  | _, .pure _, _ => .refl
  | t, .impure cmd σ next, h =>
    let d := p ⟨t, cmd, σ⟩
    Verified.runBind e ok (m := next d.2.split d.2.value) (h.parts.2 d (e _ h.parts.1))

/-- The continuation owns f throughout. The split is frame first, just as
in the wand. Only an outgoing issue needs the opposite orientation. -/
def under : {a : R} → P.Free X a → {f t : R} → Sep f a t → Wand X (P.Free Y) f → P.Free Y t
  | _, .pure x, _, _, σ, k => k σ x
  | a, .impure cmd e next, f, _, σ, k =>
    let s : P.Step (fun b => {u : R} → Sep f b u → P.Free Y u) a :=
      ⟨cmd, e, fun j y => fun {_} i => (next j y).under i k⟩
    step (s.under (comm σ) (fun j resume => resume j))

/-- A local contract is insensitive to the extra frame. At each reply
the induction hypothesis receives the very split used for resumption. -/
def Verified.under {A : Contract.{r,c,b,p,q} P} :
    {a : R} → {m : P.Free X a} → Verified A.framed D m →
    {f t : R} → (σ : Sep f a t) → {k : Wand X (P.Free Y) f} →
    DWand.At f X (fun j x => D _ x → Verified A.framed E (k j x)) →
    Verified A.framed E (m.under σ k)
  | _, .pure x, h, _, _, σ, _, ok => ok σ x h.result
  | a, .impure cmd e next, h, f, _, σ, k, ok =>
    let s : P.Step (fun b => {u : R} → Sep f b u → P.Free Y u) a :=
      ⟨cmd, e, fun j y => fun {_} i => (next j y).under i k⟩
    let w : Verify A.framed
        (fun b resume => {u : R} → (i : Sep f b u) → Verified A.framed E (resume i)) s :=
      ⟨h.parts.1, fun j y post => fun {_} i =>
        Verified.under (A := A) (m := next j y)
          (h.parts.2 ⟨_, j, y⟩ post) i (k := k) ok⟩
    Verified.step (Verify.under (A := A) (k := fun j resume => resume j)
      w (comm σ) (fun j _ proof => proof j))

end Free
end Prelude.PRSA.Poly
