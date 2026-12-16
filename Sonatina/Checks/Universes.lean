import Sonatina.Analysis.Consumer
import Sonatina.Analysis.Exchange
import Sonatina.Binding.Label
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
universe code prim op
variable {L : Sig.{code, prim, op}} (V : L.Base → Type v) (ops : PureOp L V)

/-- The cover sends the bound value to both subtrees. Substitution for the
other input lands between its two uses, even at equal types. -/
theorem sharedSubst {A : Ty L.Base} (x : Val V A) (y : L.Pure .one A) :
    let k : Consumer L A [.tensor A (.tensor A A)] [A] :=
      .muTilde (.cut (.pair .var (.both (.right .nil))
        (.pair .var (.right (.left .nil)) .var)) (.left (.left .nil)) (.covar .here))
    let s : Sub L [A] [] := ⟨.const y, .nil, Sub.identity []⟩
    Container.Free.Agreement ((k.subst s).eval (Model.free L V ops) ⟨⟩ x)
      (.pure (Sum.inl (x, ops y ⟨⟩, x))) := by
  intro k s
  exact Container.Free.Agreement.symm (k.evalSubst (LawfulModel.free L V ops) s ⟨⟩ x)

/-- The operation, constant and carrier live at independent levels. -/
theorem issueLiteral {A B : Ty L.Base} (op : L.Eff A B) (x : L.Pure .one A) :
    let d : Command L [B] [] := .perform op (.const x) .nil (.covar .here)
    d.eval (Model.free L V ops) ⟨⟩ =
      Container.Free.request (C := Eff L V) ⟨op, ops x ⟨⟩⟩ (fun y => .pure (Sum.inl y)) :=
  rfl

/-- Observe a command composed with a receiving consumer. A tail exit
bypasses that consumer and keeps its occurrence. -/
theorem observeCut {A : Ty L.Base} {Γ Δ Θ D : Ctx L.Base} {O : Type y}
    (d : Command L (A :: D) Γ) (w : Binding.Cover Γ Δ Θ) (k : Consumer L A D Δ)
    (hd : d.isPure) (hk : k.isPure) (ρ : Env V Θ) (observe : ExitVal V D → O) :
    let r := w.split ρ
    observe ((Command.join d w k).runPure V ops ⟨hd, hk⟩ ρ) =
      observe (Sum.elim (k.runPure V ops hk r.2) id (d.runPure V ops hd r.1)) :=
  rfl

def reducePost {D Γ : Ctx L.Base} (d : Command L D Γ) (hd : d.isPure) (hr : d.reduce.term.isPure)
    {S : Container.DepPoly.{_, _, a, b} (interaction V D Γ)}
    (good : Container.Evidence S (d.runPure V ops hd)) (ρ : Env V Γ) (admit : S.Pre ρ) :
    S.Post ρ admit (d.reduce.term.runPure V ops hr (d.reduce.thin.select ρ)) :=
  d.reduceVerified V ops hd hr good ρ admit

def exchangePost {A : Ty L.Base} {Γ : Ctx L.Base} (h : NoEff L)
    {d : Command L [.tensor A A] Γ} (s : Sequent.Exchange.Site V d)
    {S : Container.DepPoly.{_, _, a, b} (interaction V [.tensor A A] Γ)}
    (ok : s.Need V ops h (fun ρ => Nonempty (S.Pre ρ)) id)
    (good : Container.Evidence S (d.runPure V ops (d.pureOf h)))
    (ρ : Env V Γ) (pre : S.Pre ρ) :
    S.Post ρ pre ((s.plug (.covar .here)).runPure V ops ((s.plug _).pureOf h) ρ) :=
  s.refill V ops h S ok good ρ pre

/-- Uncurry verification on the formation witness at independent contract levels. -/
def cutPost {A : Ty L.Base} {D : Ctx L.Base} {Θ : Ctx L.Base}
    (s : PRSA.Star (Producer L A) (Consumer L A D) Θ) (hk : s.qx.isPure)
    {P : Container.DepPoly.{_, _, u, w} (valueInteraction V A s.left)}
    {S : Container.DepPoly.{_, _, a, b} (interaction V D Θ)}
    (good : Container.Evidence P (s.px.evalVal V ops)) (accept : s.qx.Accepts V ops hk s.sep P S)
    (ρ : Env V Θ) (h : S.Pre ρ) :
    S.Post ρ h ((cut s).runPure V ops hk ρ) :=
  PRSA.DWand.uncurry (Producer.verifyCut (L := L) (A := A) (D := D) V ops) Θ s hk good accept ρ h

/-- Sending a consumer proof through the structural obligations recovers
the same dependent postcondition witness for the actual producer. -/
theorem recoverPost {A : Ty L.Base} {D : Ctx L.Base} {Γ Δ Θ : Ctx L.Base}
    (p : Producer L A Γ) (split : Binding.Cover Γ Δ Θ) (k : Consumer L A D Δ) (hk : k.isPure)
    {P : Container.DepPoly.{_, _, u, w} (valueInteraction V A Γ)}
    {S : Container.DepPoly.{_, _, a, b} (interaction V D Θ)}
    (good : Container.Evidence P (p.evalVal V ops)) (accept : k.Accepts V ops hk split P S)
    (ρ : Env V Θ) (h : S.Pre ρ) :
    let recovered := k.toAccepts V ops hk split P S (k.ofAccepts V ops hk split P S accept)
    cutPost V ops ⟨p, split, k⟩ hk (P := P) (S := S) good recovered ρ h =
      cutPost V ops ⟨p, split, k⟩ hk (P := P) (S := S) good accept ρ h :=
  let r := split.split ρ
  let step := accept ρ h
  let Q := fun x y => P.Post r.1 step.admit x → S.Post ρ h y
  congrArg (fun f => f (good r.1 step.admit))
    (k.atInput_ofInputs V ops hk r.2 Q step.decode (p.evalVal V ops r.1))

/-- Linking a verified producer through a specification map or as a
one-call implementation gives exactly the evidence of the separating rule. -/
theorem cutEvidence {A : Ty L.Base} {D : Ctx L.Base} {Γ Δ Θ : Ctx L.Base}
    (p : Producer L A Γ) (witness : Binding.Cover Γ Δ Θ) (k : Consumer L A D Δ) (hk : k.isPure)
    {P : Container.DepPoly.{_, _, u, w} (valueInteraction V A Γ)}
    {S : Container.DepPoly.{_, _, a, b} (interaction V D Θ)}
    (good : Container.Evidence P (p.evalVal V ops)) (accept : k.Accepts V ops hk witness P S) :
    let l := k.lens V ops hk witness
    let proof := p.verifyCut V ops witness k hk (P := P) (S := S) good accept
    (l.ofDemand (Container.Evidence.map (l.demandMap accept) good) = proof) ∧
    ((l.toImplDep accept).run good = proof) :=
  ⟨rfl, rfl⟩

/-- The consumer's premise specializes the dependent action at exactly
the producer inputs chosen by the cover. -/
theorem cutAction {A : Ty L.Base} {D : Ctx L.Base} {Γ Δ Θ : Ctx L.Base}
    (k : Consumer L A D Δ) (hk : k.isPure) (s : Binding.Cover Γ Δ Θ)
    (P : Container.DepPoly.{_, _, u, w} (valueInteraction V A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction V D Θ)) :
    k.Accepts V ops hk s P S = ((ρ : Env V Θ) → (h : S.Pre ρ) →
      P.act (s.split ρ).1 (fun x => S.Post ρ h (k.runPure V ops hk (s.split ρ).2 x))) :=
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

namespace Sonatina.Checks.Universes.LargeSharing
open Prelude Sonatina.Binding Sonatina.Sequent

/-- Symbols and contexts live below semantic arguments, answers and computations. -/
abbrev T : Ty Type := .base Unit

set_option genInjectivity false in
inductive Symbol : Ty Type → Ty Type → Type 1 where
  | step : Symbol T T

abbrev L : Sig.{1,1,1} := ⟨Type, Symbol, Symbol⟩
abbrev V : Type → Type 2 := fun _ => PUnit

def ops : PureOp L V := by
  intro _ _ op
  cases op
  exact id

abbrev model : LawfulModel.{1,1,1,2,2} L := LawfulModel.free L V ops

def request : Command L [T, T] [T] :=
  .perform Symbol.step .var (.left .nil) (.covar (.there .here))

/-- Instantiate the cutCase, tailPeel and factorJoin chain. -/
theorem share (ρ : Env V [T, .sum .one .one]) :
    model.Rel ((Sharing56.unshared (L := L) (T := T) Symbol.step Symbol.step Symbol.step
      Symbol.step).eval model.toModel ρ)
      ((Sharing56.shared (L := L) (T := T) Symbol.step Symbol.step Symbol.step
        Symbol.step).eval model.toModel ρ) :=
  Sharing56.figure56 Symbol.step Symbol.step Symbol.step Symbol.step model ρ

private def keep : Consumer L T [T, T] [T] := .drop (.cut .var (.left .nil) (.covar .here))
private def ask : Consumer L T [T, T] [T] := .drop request

theorem order (ρ : Env V [.sum T T, .sum T T]) :
    model.Rel ((Command.cut .var (.left (.right .nil)) (.caseSum
      (.muTilde (.cut .var (.right (.left .nil)) (.caseSum ask (.diag _) keep)))
      (.diag _)
      (.muTilde (.cut .var (.right (.left .nil)) (.caseSum ask (.diag _) ask))))).eval model.toModel ρ)
      ((Command.cut .var (.right (.left .nil)) (.caseSum
        (.muTilde (.cut .var (.right (.left .nil)) (.caseSum ask.turn (.diag _) ask.turn)))
        (.diag _)
        (.muTilde (.cut .var (.right (.left .nil)) (.caseSum keep.turn (.diag _) ask.turn))))).eval
          model.toModel ρ) :=
  Command.caseComm model .var (.left (.right .nil)) .var (.left .nil) ask keep ask ask ρ

/-- In the free model two identical requests with a unique reply commute.
This leaves every request and reply in the tree. -/
private theorem independent (x y : Val V T) : model.Commutes Symbol.step x Symbol.step y := by
  cases x
  cases y
  intro X k
  refine model.effOpCongr Symbol.step ⟨⟩ fun a =>
    model.effOpCongr Symbol.step ⟨⟩ fun b => ?_
  cases a
  cases b
  exact model.refl _

private def done : Command L [T, T] [T, T] := .cut .var (.left (.right .nil)) keep

theorem commute (ρ : Env V [T, T]) :
    model.Rel ((Command.perform Symbol.step .var (.left (.right .nil)) (.muTilde
      (.perform Symbol.step .var (.right (.left .nil)) (.muTilde done)))).eval model.toModel ρ)
      ((Command.perform Symbol.step .var (.right (.left .nil)) (.muTilde
        (.perform Symbol.step .var (.right (.left .nil))
          (.muTilde (done.subst (Sub.swapTop (L := L) T T [])))))).eval model.toModel ρ) :=
  Command.performComm model Symbol.step .var (.left (.right .nil))
    Symbol.step .var (.left .nil) done ρ (independent _ _)

/-- The two requests read a common input. Their order still requires
value-specific commutation in the execution model. -/
theorem sharedCommute (ρ : Env V [T]) :
    model.Rel ((Command.perform Symbol.step .var (.both .nil) (.muTilde
      (.perform Symbol.step .var (.right (.left .nil)) (.muTilde done)))).eval model.toModel ρ)
      ((Command.perform Symbol.step .var (.both .nil) (.muTilde
        (.perform Symbol.step .var (.right (.left .nil))
          (.muTilde (done.subst (Sub.swapTop (L := L) T T [])))))).eval model.toModel ρ) :=
  Command.performComm model Symbol.step .var (.both .nil)
    Symbol.step .var (.left .nil) done ρ (independent _ _)

theorem bypass (ρ : Env V [T, T]) :
    model.Rel ((Command.join (.cut .var (.left .nil) (.covar (.there .here)))
      (.left (.right .nil)) ask).eval model.toModel ρ)
      (model.ret (Sum.inl ρ.1 : ExitVal V [T, T])) :=
  Command.joinBypass model .var .here (.left .nil) (.left (.right .nil)) ask ρ

theorem fold (ρ : Env V [T]) :
    model.Rel (model.fold (request.eval (Model.free L V ops) ρ)) (request.eval model.toModel ρ) :=
  request.evalFold model ρ

/-- The same primitive syntax admits both a small arithmetic carrier
and a larger singleton carrier. -/
private def step : Command L [T, T] [T] :=
  .cut (.prim Symbol.step .var) (.left .nil) (.covar (.there .here))

private def increment : PureOp L (fun _ => Nat) := by
  intro _ _ op
  cases op
  exact Nat.succ

theorem interpret (n : Nat) :
    Command.runPure (L := L) V ops step True.intro (PUnit.unit, PUnit.unit) = .inr (.inl PUnit.unit) ∧
    Command.runPure (L := L) (fun _ => Nat) increment step True.intro (n, PUnit.unit) = .inr (.inl (n + 1)) :=
  ⟨rfl, rfl⟩

private def input : Container.DepPoly (valueInteraction V T [T]) where
  Pre _ := Unit
  Post _ _ _ := Unit

private def target : Container.DepPoly (interaction V [T, T] [T]) where
  Pre _ := Unit
  Post ρ _ z := PLift (z = .inr (.inl ρ.1))

/-- Both exits have the same payload type. The receipt requires the second. -/
def secondExit : Container.Evidence target (fun ρ => step.runPure V ops True.intro ρ) :=
  Producer.verifyCut (L := L) (D := [T, T]) V ops (.prim Symbol.step .var)
    (.left .nil) (.covar (.there .here)) True.intro (P := input) (S := target)
    (fun _ _ => ()) (fun ρ _ => ⟨(), fun y _ => by cases y; cases ρ.1; exact ⟨rfl⟩⟩)

/-- One input feeds an increment and the consumer of that increment.
The shared occurrence in the separating conjunction is computational. -/
private def sharing : PRSA.Star (Producer L T) (Consumer L T [.tensor T T]) [T] :=
  ⟨.prim Symbol.step .var, .both .nil, .muTilde
    (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) (.covar .here))⟩

private def incSpec : Container.DepPoly (valueInteraction (fun _ => Nat) T [T]) where
  Pre _ := Unit
  Post ρ _ y := PLift (y = Nat.succ ρ.1)

private def pairSpec : Container.DepPoly (interaction (fun _ => Nat) [.tensor T T] [T]) where
  Pre _ := Unit
  Post ρ _ z := PLift (z = .inl (Nat.succ ρ.1, ρ.1))

/-- Uncurrying the dependent wand with a shared formation witness proves
the result contains both the incremented and the original input. -/
def sharedCut : Container.Evidence pairSpec
    (fun ρ => (cut sharing).runPure (fun _ => Nat) increment True.intro ρ) :=
  cutPost (fun _ => Nat) increment sharing True.intro (P := incSpec) (S := pairSpec)
    (fun _ _ => ⟨rfl⟩)
    (fun ρ _ => ⟨(), fun _ eq => ⟨congrArg (fun n => Sum.inl (n, ρ.1)) eq.down⟩⟩)

/-- In a four-position ambient context, skip the second position and
share the third. Repeated types do not identify distinct occurrences. -/
theorem selections (A : Type) (a b c d : A) :
    let l : Thin [A, A] [A, A, A, A] := .keep (.skip (.keep (.skip .nil)))
    let r : Thin [A, A] [A, A, A, A] := .skip (.skip (.keep (.keep .nil)))
    let u := l.coprod r
    u.2.2.split (F := id) (u.2.1.select (a, b, c, d, ⟨⟩)) = ((a, c, ⟨⟩), c, d, ⟨⟩) :=
  Thin.selectCoprod _ _ _

end Sonatina.Checks.Universes.LargeSharing

namespace Sonatina.Checks.Universes.Labels

open Prelude Sonatina.Binding

/-- A label is itself a type. The value routed at that position inhabits the
type, so the address family is one universe smaller than the label alphabet. -/
private def entry (A : Type) : LabelIntf Type := ⟨[A], []⟩

private def use (A : Type) : LabelIntf Type := ⟨[], [A]⟩

private def contract (A : Type) : Cover [A] [A] [A] := .both .nil

private def share (A : Type) : Comp (use A) (use A) (use A) :=
  .parallel .nil (contract A)

private def retain (A : Type) : Binds [A] [A] [A] [] :=
  .ordered (.right .nil) (contract A)

/-- Re-exporting a used destination allows another enclosing use. -/
theorem sharedEntry (A : Type) (a : A) :
    let w : Comp (use A) (entry A) (entry A) := .ordered .pass (retain A) (.right .nil) .nil
    let ρ := (a, PUnit.unit)
    w = .reexport ∧ w.exports (F := id) ⟨⟩ ρ = ρ ∧
    w.imports (F := id) ⟨⟩ ρ ⟨⟩ = (ρ, PUnit.unit) ∧
    (share A).imports (F := id) ⟨⟩ ⟨⟩ ρ = (ρ, ρ) := ⟨rfl, rfl, rfl, rfl⟩

private def refs (A B : Type) : LabelIntf Type := ⟨[], [A, B]⟩
private def published (A B : Type) : LabelIntf Type := ⟨[B, A], []⟩

/-- Bind first B, then A, while retaining both exports in order [B, A]. -/
def leftGrouping (A B : Type) :
    Comp (refs A B) (entry B) ⟨[B], [A]⟩ ×
    Comp ⟨[B], [A]⟩ (entry A) (published A B) :=
  ⟨.ordered .pass (.ordered (.left (.right .nil)) (.both .nil)) (.right .nil) (.left .nil),
   .ordered .pass (retain A) (.left (.right .nil)) .nil⟩

/-- Binding both at once reconciles the opposite public and import orders. -/
def rightGrouping (A B : Type) :
    (K : LabelIntf Type) × Comp (refs A B) K (published A B) × Comp (entry B) (entry A) K :=
  PRSA.assoc (A := LabelIntf Type) (a := refs A B) (b := entry B) (ab := ⟨[B], [A]⟩)
    (c := entry A) (abc := published A B) (leftGrouping A B).1 (leftGrouping A B).2

private def reroute {A B : Type} {F : Type → Type}
    (p : (K : LabelIntf Type) × Comp (refs A B) K (published A B) × Comp (entry B) (entry A) K)
    (a : F A) (b : F B) : All F [B, A] × All F [A, B] :=
  let ba := p.2.2.exports (F := F) (b, ⟨⟩) (a, ⟨⟩)
  (p.2.1.exports (F := F) ⟨⟩ ba, (p.2.1.imports (F := F) ⟨⟩ ba ⟨⟩).1)

theorem rightRoutes (A B : Type) (a : A) (b : B) :
    reroute (F := id) (rightGrouping A B) a b = ((b, a, ⟨⟩), (a, b, ⟨⟩)) := by
  let w := leftGrouping A B
  exact Prod.ext (w.1.exportsAssoc (F := id) w.2 ⟨⟩ (b, ⟨⟩) (a, ⟨⟩)).symm
    (congrArg Prod.fst (w.1.importsAssoc (F := id) w.2 ⟨⟩ (b, ⟨⟩) (a, ⟨⟩) ⟨⟩).symm)

/-- Two callers use the same destinations in opposite orders. Each export
is supplied once and both imports are fully discharged. -/
theorem oppositeOrders (A B : Type) (a : A) (b : B) :
    let both : Comp (refs A B) (refs B A) (refs A B) :=
      .mk .pass .pass (.ordered .nil) (.mk (.refl _) .swap (.refl _) (.both (.both .nil)))
    let one : Comp (refs A B) (entry A) (use B) := .link (.right (.left .nil)) (.left .nil)
    let two : Comp (use B) (entry B) ⟨[], []⟩ := .forward
    let bs := (two.imports (F := id) ⟨⟩ (b, ⟨⟩) ⟨⟩).1
    let ab := (one.imports (F := id) ⟨⟩ (a, ⟨⟩) bs).1
    both.imports (F := id) ⟨⟩ ⟨⟩ ab = ((a, b, ⟨⟩), (b, a, ⟨⟩)) := rfl

/-- Extract the permutation from a composition with the unit. A proof of
list equality alone could not distinguish these two routings. -/
private def reorder (T : Type) (π : Perm [T, T] [T, T]) : (refs T T).Eqv (refs T T) :=
  PRSA.idLeftInv (A := LabelIntf Type) (a := refs T T) (b := refs T T)
    (show Comp ⟨[], []⟩ (refs T T) (refs T T) from
      .mk .pass .pass (.ordered .nil) (.mk .nil (.refl _) π (.right (.right .nil))))

private def reorderLeft (T : Type) (π : Perm [T, T] [T, T]) :
    Comp (refs T T) (entry T) ⟨[T], [T]⟩ :=
  (leftGrouping T T).1.resp (reorder T π) (.refl _, .refl _) (.refl _, .refl _)

private def routes (T : Type) (π : Perm [T, T] [T, T]) :=
  (reroute (F := fun _ => Nat) ((reorderLeft T π).assoc (leftGrouping T T).2) 80 37).2

private theorem routing (T : Type) (π : Perm [T, T] [T, T]) :
    routes T π = π.apply (F := fun _ => Nat) (80, 37, ⟨⟩) := by
  let w := leftGrouping T T
  refine (congrArg Prod.fst ((reorderLeft T π).importsAssoc (F := fun _ => Nat)
    w.2 ⟨⟩ (37, ⟨⟩) (80, ⟨⟩) ⟨⟩).symm).trans ?_
  refine (congrArg Prod.fst (w.1.importsResp (F := fun _ => Nat)
    (reorder T π) ((.refl _, .refl _) : (entry T).Eqv (entry T))
    ((.refl _, .refl _) : LabelIntf.Eqv ⟨[T], [T]⟩ ⟨[T], [T]⟩)
    ⟨⟩ (37, ⟨⟩) (80, ⟨⟩))).trans ?_
  change ((Perm.refl [T, T]).trans ((Perm.refl [T, T]).trans π)).apply
    (F := fun _ => Nat) (80, 37, ⟨⟩) = _
  rw [Perm.apply_trans, Perm.apply_trans, Perm.apply_refl, Perm.apply_refl]

theorem equalTypes (T : Type) :
    routes T (.refl _) = (80, 37, ⟨⟩) ∧ routes T .swap = (37, 80, ⟨⟩) :=
  ⟨routing T (.refl _), routing T .swap⟩

end Sonatina.Checks.Universes.Labels
