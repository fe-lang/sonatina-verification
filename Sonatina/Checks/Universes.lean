import Sonatina.Analysis.Consumer
import Sonatina.Analysis.Exchange
import Sonatina.Core.Choice
import Sonatina.Analysis.Sharing
import Sonatina.Checks.Store
import Sonatina.Checks.Reassociation
import Sonatina.Checks.Sequent

/-!
# Clients with independently sized data and evidence
-/

set_option autoImplicit false

universe y w r a b c u v k

namespace Sonatina.Checks.Universes

open Prelude

/-- Small identity runs can support independently sized admissions and results. -/
def identitySpec (P : Nat → Type u) (Q : (n : Nat) → P n → Nat → Type v) :
    Verification.Spec (Rel.id (A := Nat)) where
  Pre := P
  Post x a y _ := Q x a y

def identityValid (P : Nat → Type u) (Q : (n : Nat) → P n → Nat → Type v)
    (h : (n : Nat) → (a : P n) → Q n a n) : Verification.Valid (identitySpec P Q) :=
  fun x a _ run => Eq.rec (motive := fun y _ => Q x a y) (h x a) run.down

/-- A dependent wand accepts an extension at any witness level. -/
def extend {R : Type r} [PRSA R] (A : R → Type a) (B : {i : R} → A i → R → Type b)
    (C : {i j : R} → (x : A i) → B x j → R → Type c)
    (P : {t : R} → Verification.Left A B C t → Type u)
    (Q : {t : R} → Verification.Right A B C t → Type v)
    (h : {t : R} → (z : Verification.Left A B C t) → P z → Q (Verification.assoc A B C z))
    {t : R} (ab : PRSA.Conj A B t) : Verification.Rule A B C P Q ab :=
  fun split part => h ⟨ab, split, part⟩

def box : Container where
  Shape := Type
  Pos X := X → X

def keep : Container.Section box := fun _ => id

/-- The source labels range over types. The merged destination has a single small label. -/
def merge : Sharing.Arrow (C := box) (fun (i : Type) _ => i)
    (fun _ X f => { a : X // f a = a })
    (Sharing.duplicated (fun _ => keep)) (Sharing.single Type keep) :=
  Sharing.share _ _ (fun _ _ => ⟨rfl⟩)

theorem checkFrame {K : Type k} {V : Type v} [DecidableEq K] {A : Type a}
    (j : K) (old new : V) (F : Heap K V → Type w) (value : A) :
    Contextual.Equivalent (Store.tests (Store.Own j old F) (Store.update j new)
      (Store.finish value)) (.write value) .skip :=
  Store.erase value (Store.framedContract value (Store.updateEvidence new))

section ResourceLenses

open PRSA.Poly
universe cmd resp cmd' resp' pre post pre' post' result proof

/-- The same verified local adapter works for caller predicates and evidence
of independent sizes. The algebra fixes the universe of its split witnesses. -/
def adaptCaller {R : Type r} [PRSA R]
    {P : PRSA.Poly.{r,cmd,resp} R} {Q : PRSA.Poly.{r,cmd',resp'} R}
    {A : Contract.{r,cmd,resp,pre,post} P} {B : Contract.{r,cmd',resp',pre',post'} Q}
    {f : Local P Q} (ok : f.Verified A B)
    {X : R → Type result} {D : (u : R) → X u → Type proof}
    {i : R} {m : P.Step X i} (w : Verify A.framed D m) :
    Verify B.framed D (f.extend.apply m) :=
  (verifyIso B.framed D _).inv (ok.extend.check ((verifyIso A.framed D m).to w))

/-- An existing verified lens can change both boundaries independently.
A second implementation can be certified using the commuting square. -/
def changeBoundary {R : Type r} [PRSA R]
    {P : PRSA.Poly.{r,cmd,resp} R} {Q : PRSA.Poly.{r,cmd',resp'} R}
    {P' Q' : PRSA.Poly R} {l : Lens P Q} {m : Lens P' Q'}
    {left : Lens.Rename P P'} {right : Lens.Rename Q Q'}
    {A : Spec.{r,cmd,resp,pre,post} P} {B : Spec.{r,cmd',resp',pre',post'} Q}
    {A' : P'.Spec} {B' : Q'.Spec}
    (a : left.Verified A A') (b : right.Verified B B')
    (s : Lens.Square l m left.to right.to) (f : l.Lift A B) :
    m.Lift A' B' :=
  a.reindex b s f

/-- Carry the caller through the local call directly. Lifting the map first
must give the same result and the same postcondition witness. -/
theorem adaptCallerDirect {R : Type r} [PRSA R]
    {P : PRSA.Poly.{r,cmd,resp} R} {Q : PRSA.Poly.{r,cmd',resp'} R}
    {A : Contract.{r,cmd,resp,pre,post} P} {B : Contract.{r,cmd',resp',pre',post'} Q}
    {f : Local P Q} (ok : f.Verified A B)
    {X : R → Type result} {D : (u : R) → X u → Type proof}
    {i : R} {m : P.Step X i} (w : Verify A.framed D m) :
    let H := fun u y => (A m.left).Post m.px w.1 ⟨u, y⟩
    let inner := (verifyIso B.framed H (f.issue m.px)).inv (ok m.left m.px w.1)
    let direct := Verify.under (A := B) (E := D) (k := m.qx) inner m.sep w.2
    ((f.issue m.px).under m.sep m.qx = f.extend.apply m) ∧
      (direct = adaptCaller ok w) :=
  ⟨rfl, rfl⟩

end ResourceLenses

section
open Sonatina.Sequent
universe code value op
variable {L : Sig.{code, value, op}}

/-- Substitution crosses both binders of dup. The literal for the retained
input lands between the two copies even when all three types coincide. -/
theorem dupSubst {a : L.Base} (x y : L.ValBase a) :
    let A := Ty.base a
    let k : Consumer L .pure A [.tensor A (.tensor A A)] [A] :=
      .dup (.cut (.pair .var (.left (.right (.right .nil)))
        (.pair .var (.right (.left .nil)) .var)) (.left (.left (.left .nil))) (.covar .here))
    let s : Sub L [A] [] := ⟨.lit y, .nil, Sub.identity []⟩
    (k.subst s).run ⟨⟩ x = (x, y, x) := by
  intro A k s
  exact (k.substSound s ⟨⟩ x).symm

/-- The operation symbol and its base argument live at independent levels.
The result carries the response itself to the chosen exit. -/
theorem issueLiteral {a : L.Base} {B : Ty L.Base} (op : L.Op (.base a) B) (x : L.ValBase a) :
    let d : Command L .eff [B] [] := .perform op (.lit x) .nil (.covar .here)
    d.eval ⟨⟩ = Container.Free.request (C := Eff L) ⟨op, x⟩ (fun y => .pure ⟨.here, y⟩) :=
  rfl

/-- Apply any observer to a command composed with a receiving consumer. -/
theorem observeCut {A R : Ty L.Base} {Γ Δ Θ : Ctx L.Base} {O : Type y}
    (d : Command L .pure [A] Γ) (w : Binding.Split Γ Δ Θ) (k : Consumer L .pure A [R] Δ)
    (ρ : Env L Θ) (observe : Val L R → O) :
    let r := w.partition ρ
    observe ((Command.cut (.mu d) w k).run ρ) = observe (k.run r.2 (d.run r.1)) :=
  rfl

/-- The result of a reduction satisfies the postcondition at the original admission. -/
def reducePost {R : Ty L.Base} {Γ : Ctx L.Base}
    (d : Command L .pure [R] Γ) {S : Container.DepPoly.{_, _, a, b} (interaction L R Γ)}
    (good : Container.Evidence S d.run) (ρ : Env L Γ) (admit : S.Pre ρ) :
    S.Post ρ admit (d.reduce.run ρ) :=
  d.reduceVerified good ρ admit

/-- A refilled path retains the original admission at independent evidence levels. -/
def exchangePost {A : Ty L.Base} {Γ : Ctx L.Base}
    {d : Command L .pure [.tensor A A] Γ} (s : Sequent.Exchange.Site d)
    {S : Container.DepPoly.{_, _, a, b} (interaction L (.tensor A A) Γ)}
    (ok : s.Need (fun ρ => Nonempty (S.Pre ρ)) id) (good : Container.Evidence S d.run)
    (ρ : Env L Γ) (h : S.Pre ρ) : S.Post ρ h ((s.plug (.covar .here)).run ρ) :=
  s.refill S ok good ρ h

/-- Uncurry verification on the formation witness at independent contract levels. -/
def cutPost {A R : Ty L.Base} {Θ : Ctx L.Base}
    (s : PRSA.Star (Producer L A) (Consumer L .pure A [R]) Θ)
    {P : Container.DepPoly.{_, _, u, w} (interaction L A s.left)}
    {S : Container.DepPoly.{_, _, a, b} (interaction L R Θ)}
    (good : Container.Evidence P s.px.run) (accept : s.qx.Accepts s.sep P S)
    (ρ : Env L Θ) (h : S.Pre ρ) :
    S.Post ρ h ((cut s).run ρ) :=
  PRSA.DWand.uncurry (Producer.verifyCut (L := L) (A := A) (R := R)) Θ s good accept ρ h

/-- Sending a consumer proof through the structural obligations recovers
the same dependent postcondition witness for the actual producer. -/
theorem recoverPost {A R : Ty L.Base} {Γ Δ Θ : Ctx L.Base}
    (p : Producer L A Γ) (split : Binding.Split Γ Δ Θ) (k : Consumer L .pure A [R] Δ)
    {P : Container.DepPoly.{_, _, u, w} (interaction L A Γ)}
    {S : Container.DepPoly.{_, _, a, b} (interaction L R Θ)}
    (good : Container.Evidence P p.run) (accept : k.Accepts split P S)
    (ρ : Env L Θ) (h : S.Pre ρ) :
    let recovered := k.toAccepts split P S (k.ofAccepts split P S accept)
    cutPost ⟨p, split, k⟩ (P := P) (S := S) good recovered ρ h =
      cutPost ⟨p, split, k⟩ (P := P) (S := S) good accept ρ h :=
  let r := split.partition ρ
  let step := accept ρ h
  let Q := fun x y => P.Post r.1 step.admit x → S.Post ρ h y
  congrArg (fun f => f (good r.1 step.admit))
    (k.atInput_ofInputs r.2 Q step.decode (p.run r.1))

/-- Linking a verified producer through a specification map or as a
one-call implementation gives exactly the evidence of the separating rule. -/
theorem cutEvidence {A R : Ty L.Base} {Γ Δ Θ : Ctx L.Base}
    (p : Producer L A Γ) (witness : Binding.Split Γ Δ Θ) (k : Consumer L .pure A [R] Δ)
    {P : Container.DepPoly.{_, _, u, w} (interaction L A Γ)}
    {S : Container.DepPoly.{_, _, a, b} (interaction L R Θ)}
    (good : Container.Evidence P p.run) (accept : k.Accepts witness P S) :
    let l := k.lens witness
    let proof := p.verifyCut witness k (P := P) (S := S) good accept
    (l.ofDemand (Container.Evidence.map (l.demandMap accept) good) = proof) ∧
    ((l.toImplDep accept).run good = proof) :=
  ⟨rfl, rfl⟩

/-- The consumer's premise specializes the dependent action at exactly
the producer inputs chosen by the split. -/
theorem cutAction {A R : Ty L.Base} {Γ Δ Θ : Ctx L.Base}
    (k : Consumer L .pure A [R] Δ) (s : Binding.Split Γ Δ Θ)
    (P : Container.DepPoly.{_, _, u, w} (interaction L A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction L R Θ)) :
    k.Accepts s P S = ((ρ : Env L Θ) → (h : S.Pre ρ) →
      P.act (s.partition ρ).1 (fun x => S.Post ρ h (k.run (s.partition ρ).2 x))) :=
  rfl

end

section Iteration
open PRSA PRSA.Poly
universe cmd resp pre post result proof

/-- Internal bind on a single interaction computes the original
one-step operation, including the evidence for the chosen continuation. -/
theorem underOne {R : Type r} [PRSA R] {P : Poly.{r,cmd,resp} R}
    {A : Contract.{r,cmd,resp,pre,post} P} {f a t : R}
    {X : R → Type u} {Y : R → Type result}
    {D : (i : R) → X i → Type v} {E : (i : R) → Y i → Type proof}
    (s : P.Step X a) (w : Verify A.framed D s)
    (σ : Sep f a t) (k : Wand X (P.Free Y) f)
    (h : DWand.At f X (fun j x => D _ x → Free.Verified A.framed E (k j x))) :
    let node := P.mapStep (fun _ x => Free.pure x) s
    let lifted := Free.Verified.step (s := node) (S := A.framed) (D := D)
      ⟨w.1, fun j y post => .pure (w.2 j y post)⟩
    let direct := Verify.under (A := A) (D := D) (E := fun _ n => Free.Verified A.framed E n)
      (k := k) w (comm σ) h
    ((Free.step node).under σ k = Free.step (s.under (comm σ) k)) ∧
      (Free.Verified.under (A := A) (D := D) (E := E) (k := k) lifted σ h =
        Free.Verified.step (S := A.framed) (D := E) direct) :=
  ⟨rfl, rfl⟩

universe cmd' resp' pre' post' cmd'' resp'' pre'' post''

/-- Embedding a one-call adapter before or after extending to a caller
computes the same implementation and verification for every split. -/
theorem extendOne {R : Type r} [PRSA R]
    {P : Poly.{r,cmd,resp} R} {Q : Poly.{r,cmd',resp'} R}
    {A : Contract.{r,cmd,resp,pre,post} P} {B : Contract.{r,cmd',resp',pre',post'} Q}
    {f : Local P Q} (ok : f.Verified A B) :
    ((Impl.ofMap f).extend = Impl.ofMap f.extend) ∧
      ((Impl.Verified.ofLift ok).extend = Impl.Verified.ofLift ok.extend) :=
  ⟨rfl, rfl⟩

/-- Two successive lowerings give the same provider evidence as running
the first implementation against the provider supplied by the second. -/
theorem runComposite {R : Type r} [PRSA R]
    {P : Poly.{r,cmd,resp} R} {Q : Poly.{r,cmd',resp'} R} {U : Poly.{r,cmd'',resp''} R}
    {A : Contract.{r,cmd,resp,pre,post} P} {B : Spec.{r,cmd',resp',pre',post'} Q}
    {C : Spec.{r,cmd'',resp'',pre'',post''} U}
    {f : Impl P Q} {g : Impl Q.expanded U}
    (ff : f.Verified A B) (gg : g.Verified B C)
    {p : Container.Section (Container.sigma U.signature)}
    (e : Container.Evidence (Container.DepPoly.sigma C) p)
    (a : R) (c : P.Cmd a) (h : (A a).Pre c) :
    Eq.rec (motive := fun z _ => (A a).Post c h z)
      (Container.ImplDep.run (Impl.Verified.trans ff gg) e ⟨a, c⟩ h)
      (Free.runSubst g p (f a c)) =
      Container.ImplDep.run ff (Container.ImplDep.run gg e) ⟨a, c⟩ h :=
  Free.Verified.runSubst gg e (m := f a c)
    (D := fun u y => (A a).Post c h ⟨u, y⟩) (ff ⟨a, c⟩ h)

/-- Two indexed lenses embedded as single requests compose exactly
as their dependent polynomial maps, including the decoded evidence. -/
theorem composeOne {R : Type r} [PRSA R]
    {P : Poly.{r,cmd,resp} R} {Q : Poly.{r,cmd',resp'} R} {U : Poly.{r,cmd'',resp''} R}
    {A : Spec.{r,cmd,resp,pre,post} P} {B : Spec.{r,cmd',resp',pre',post'} Q}
    {C : Spec.{r,cmd'',resp'',pre'',post''} U}
    {f : Lens P Q} {g : Lens Q U} (ff : f.Lift A B) (gg : g.Lift B C) :
    ((Impl.ofMap f).trans (Impl.ofMap g) = Impl.ofMap (f.trans g)) ∧
      (Impl.Verified.trans (Impl.Verified.ofLift ff) (Impl.Verified.ofLift gg) =
        Impl.Verified.ofLift (ff.trans gg)) :=
  ⟨rfl, rfl⟩

/-- A site selects an issue and sends each reply to its remaining computation.
At a selected issue the pure lens demand gives the exact bind postcondition. -/
theorem siteDemand {R : Type r} [PRSA R] {P : Poly.{r,cmd,resp} R} {Q : Poly.{r,cmd',resp'} R}
    {X : R → Type result} {t : R} {I : Type u} (site : I → P.Step (Q.Free X) t)
    (T : Spec.{r,cmd',resp',pre',post'} Q) (A : I → Type v)
    (D : (i : I) → A i → (u : R) → X u → Type proof) (i : I) (h : A i) :
    let layer := fun i => (P.expose (Q.Free X) t).to (site i)
    let C : Container := ⟨I, fun _ => Sigma (Q.Free X)⟩
    let l : Container.Hom C (P.signature t) :=
      ⟨fun i => (layer i).1, fun i d => ⟨d.1, (layer i).2 d.1 d.2⟩⟩
    let S : Container.DepPoly C := ⟨A, fun j a m => Free.Verified T (D j a) m.2⟩
    ∀ (u : R) (d : P.Reply (l.shape i) u),
      (l.demand S).Post (l.shape i) ⟨i, h, rfl⟩ ⟨u, d⟩ =
        Free.demand T (D i h) (layer i).2 u d :=
  fun _ _ => rfl

/-- Factor the proof through the source and substitute back. The resulting
verification computes exactly the original witness at each total provider. -/
theorem recoverSubst {R : Type r} [PRSA R] {P : Poly.{r,cmd,resp} R} {Q : Poly.{r,cmd',resp'} R}
    {X : R → Type result} {t : R} {m : P.Free X t}
    {T : Spec.{r,cmd',resp',pre',post'} Q} {D : (u : R) → X u → Type proof}
    (f : Impl P.expanded Q) (h : Free.Verified T D (m.subst f))
    {p : Container.Section (Container.sigma Q.signature)}
    (good : Container.Evidence (Container.DepPoly.sigma T) p) :
    let recovered := Free.Verified.toSpec f (m := m) h
    (Free.Verified.subst (f.specDep T) recovered).run good = h.run good :=
  Free.Verified.recoverSubst f (m := m) h good

/-- Extract the continuation obligation and bind it back. Both executions
compute the same dependent witness at the actual return index. -/
theorem recoverBind {R : Type r} [PRSA R] {P : Poly.{r,cmd,resp} R}
    {X : R → Type u} {Y : R → Type result} {t : R} {m : P.Free X t}
    {S : Spec.{r,cmd,resp,pre,post} P} {E : (u : R) → Y u → Type proof}
    (k : (u : R) → X u → P.Free Y u) (h : Free.Verified S E (m.bind k))
    {p : Container.Section (Container.sigma P.signature)}
    (good : Container.Evidence (Container.DepPoly.sigma S) p) :
    let recovered := Free.Verified.toDemand k (m := m) h
    (Free.Verified.ofDemand (k := k) recovered).run good = h.run good :=
  Free.Verified.recoverBind k (m := m) h good

end Iteration

end Sonatina.Checks.Universes
