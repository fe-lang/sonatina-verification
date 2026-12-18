import Sonatina.Backend
import Sonatina.Analysis.Consumer
import Sonatina.Analysis.Exchange
import Sonatina.Binding.Label
import Sonatina.Bounce
import Sonatina.Core.Choice
import Sonatina.Dialects.Compose
import Sonatina.Frontend
import Sonatina.Checks.Sequent
import Sonatina.Sequent.Verify
import Sonatina.Sequent.Context

/-!
# Clients with independently sized data and evidence
-/

set_option autoImplicit false

universe y w r a b c u v

namespace Sonatina.Checks.Universes

open Prelude

/-- Suspending a builder preserves both supports and its dependent term,
even when the term lives in a different universe from the indices. -/
theorem resumeBuilder {S : Type u} {P : List S → List S → Type v} {Γ Δ : List S}
    (x : Binding.BiThinned P Γ Δ) :
    (Bounce.more fun _ => .more fun _ => .done x).run = x := rfl

/-- The result of currying can depend on the whole split and two
independently sized witnesses. -/
def extend {R : Type r} [PRSA R] (A : R → Type a) (B : {i : R} → A i → R → Type b)
    (C : {i j : R} → (x : A i) → B x j → R → Type c)
    (Δ : (t : R) → PRSA.Conj (PRSA.Conj A B) (fun z => C z.px z.qx) t → Type u)
    (h : (t : R) → (z : PRSA.Conj (PRSA.Conj A B) (fun z => C z.px z.qx) t) → Δ t z)
    {t : R} (ab : PRSA.Conj A B t) :
    PRSA.DWand (Q := fun z => C z.px z.qx) Δ ab :=
  PRSA.DWand.curry h ab

/-- Test indices, observations and the two sides of a hole can live at
independent levels. The recovered obligation uses the same relation. -/
theorem pullBack {P : Type a} {R : Type b} {O : Type c} {plug : P → R} {d : R}
    (tests : Contextual.Tests.{b,c,u} R O) (hole : Hole.Factor plug d) (x : P)
    (ok : Contextual.Equivalent (tests.pull plug) hole.original x) :
    Hole.Exact plug tests d x :=
  hole.refill (Δ := tests) ok

def box : Container where
  Shape := Type
  Pos X := X → X

def keep : Container.Section box := fun _ => id

/-- A section over large shapes with a separately sized observation.
The selected section must preserve every caller's observation. -/
theorem chooseSection {O : Type y} (tests : Contextual.Tests.{_, y, u} (Container.Section box) O)
    (pool : List (Candidate tests keep)) (cost : Container.Section box → Nat) (t : tests.Test) :
    tests.Rel (tests.observe t keep) (tests.observe t (Candidate.choose cost pool).winner.term) :=
  (Candidate.choose cost pool).winner.correct t

section
open Sonatina.Sequent
universe code prim op carry runtime

/-- A pure conversion feeding a request over unrelated sort, operation,
value and computation levels. The second input is unused. -/
theorem scopedRequest {L : Sig.{code,prim,op}} {A B C : Ty L.Base}
    (M : ElgotModel.{code,prim,op,carry,runtime} L)
    (f : L.Pure A B) (req : L.Eff B C) (x : Val M.ValBase A) (y : Val M.ValBase C) :
    let d : Frontend.TCmd L [A,C] [C] :=
      Frontend.call req (Frontend.prim f (Frontend.var .here))
        (Frontend.returnVal (Frontend.var .here))
    d.term.evalIn M d.thinΔ (d.thinΓ.select (F := Val M.ValBase) (x,y,⟨⟩)) =
      M.effOp (X := ExitVal M.ValBase [C]) req (M.pureOp f x) (fun z => M.ret (.inl z)) :=
  rfl

/-- Inject an arbitrary command into a larger language. The two pure and
effect alphabets can vary independently of both model universes. -/
theorem embedSlice {L : Sig.{code,prim,op}} {Γ Δ : Ctx L.Base}
    (P : Ty L.Base → Ty L.Base → Type a) (E : Ty L.Base → Ty L.Base → Type b)
    (M : LawfulElgotModel.{code,max prim a,max op b,carry,runtime} (Sig.sum L.Pure L.Eff P E))
    (d : Command L Γ Δ) (ρ : Env M.ValBase Γ) :
    let h := SigHom.inl (P₁ := L.Pure) (E₁ := L.Eff) (P₂ := P) (E₂ := E)
    M.Rel ((d.mapSig h).eval M.toElgotModel ρ) (d.eval (h.pull M.toElgotModel) ρ) :=
  d.eval_mapSig _ M ρ

theorem contextualLift {L : Sig.{code,prim,op}} {Γ Ξ Δ Ω : Ctx L.Base}
    (M : LawfulElgotModel.{code,prim,op,carry,runtime} L)
    (k : Context L (.cmd Δ) Γ (.cmd Ω) Ξ) (d : Command L Γ Δ)
    (x : Candidate (Contextual.Tests.ofExactModel M) d) :
    Contextual.Equivalent (Contextual.Tests.ofExactModel M) (k.plug d) (k.plug x.term) :=
  k.plugCongr M x.correct

variable {L : Sig.{code, prim, op}} (V : L.Base → Type v) (ops : PureOp L V)

private def afterSubst {A : Ty L.Base} {Γ Γ₁ Δ : Ctx L.Base}
    (M : ElgotModel L) (k : Consumer L A Γ Δ) (s : HSub L Γ Γ₁)
    (ρ : Env M.ValBase Γ₁) (x : Val M.ValBase A) : M.Comp (ExitVal M.ValBase Δ) :=
  let r := hsubK k s
  r.term.eval M (r.thin.select ρ) x

/-- The cover sends the bound value to both subtrees. Substitution for the
other input lands between its two uses, even at equal types. -/
theorem sharedSubst {A : Ty L.Base} (x : Val V A) (y : L.Pure .one A) :
    let k : Consumer L A [A] [.tensor A (.tensor A A)] :=
      .muTilde (.cut (.pair .var (.both (.right .nil))
        (.pair .var (.right (.left .nil)) .var)) (.left (.left .nil)) .covar)
    let s : HSub L [A] [] := .ofCut (.const y) .nil
    let M := LawfulElgotModel.observe L V ops
    M.Rel (afterSubst M.toElgotModel k s ⟨⟩ x)
      (M.ret (Sum.inl (x, ops y ⟨⟩, x))) := by
  intro k s M
  exact M.symm (hsubK_sound M k s ⟨⟩ x)

/-- The operation, constant and carrier live at independent levels. -/
theorem issueLiteral {A B : Ty L.Base} (op : L.Eff A B) (x : L.Pure .one A) :
    let d : Command L [] [B] := .perform op (.const x) .nil .covar
    d.evalFree V ops trivial ⟨⟩ =
      Container.Free.request (C := Eff L.Base L.Eff V) ⟨op, ops x ⟨⟩⟩ (fun y => .pure (Sum.inl y)) :=
  rfl

/-- Observe a command composed with a receiving consumer. A tail exit
bypasses that consumer and keeps its occurrence. -/
theorem observeCut {A : Ty L.Base} {Γ Γ₁ Θ Δ : Ctx L.Base} {O : Type y}
    {Δ₁ Δ₂ : Ctx L.Base} (d : Command L Γ (A :: Δ₁)) (u : Binding.Cover Δ₁ Δ₂ Δ)
    (w : Binding.Cover Γ Γ₁ Θ) (k : Consumer L A Γ₁ Δ₂)
    (hd : d.isStraight) (hk : k.isStraight) (ρ : Env V Θ) (observe : ExitVal V Δ → O) :
    let r := w.split ρ
    observe ((Command.join d w u k).runPure V ops ⟨hd, hk⟩ ρ) =
      observe (Sum.elim (k.runPureIn V ops (u.thinRight.comp (.id _)) hk r.2) id
        (d.runPureIn V ops (.keep (u.thinLeft.comp (.id _))) hd r.1)) :=
  rfl

def reducePost {Γ Δ : Ctx L.Base} (d : Command L Γ Δ) (hd : d.isStraight)
    {S : Container.DepPoly.{_, _, a, b} (interaction V Γ Δ)}
    (good : Container.Evidence S (d.runPure V ops hd)) (ρ : Env V Γ) (admit : S.Pre ρ) :
    S.Post ρ admit (d.runReduced V ops hd ρ) :=
  d.reduceVerified V ops hd good ρ admit

def exchangePost {A : Ty L.Base} {Γ : Ctx L.Base} (h : NoEff L)
    {d : Acyclic L Γ [.tensor A A]} (s : Sequent.Exchange.Site V d)
    {S : Container.DepPoly.{_, _, a, b} (interaction V Γ [.tensor A A])}
    (ok : s.Need V ops h (fun ρ => Nonempty (S.Pre ρ)) id)
    (good : Container.Evidence S (d.val.runPure V ops (d.val.straightOf h d.property)))
    (ρ : Env V Γ) (pre : S.Pre ρ) :
    let t := s.plug ⟨.covar, trivial⟩
    S.Post ρ pre (t.val.runPure V ops (t.val.straightOf h t.property) ρ) :=
  s.refill V ops h S ok good ρ pre

/-- Uncurry verification on the formation witness at independent contract levels. -/
def cutPost {A : Ty L.Base} {Δ : Ctx L.Base} {Θ : Ctx L.Base}
    (s : PRSA.Star (Producer L A) (Consumer.onInputs L A Δ) Θ) (hk : s.qx.isStraight)
    {P : Container.DepPoly.{_, _, u, w} (valueInteraction V A s.left)}
    {S : Container.DepPoly.{_, _, a, b} (interaction V Θ Δ)}
    (good : Container.Evidence P (s.px.evalVal V ops)) (accept : s.qx.Accepts V ops hk s.sep P S)
    (ρ : Env V Θ) (h : S.Pre ρ) :
    S.Post ρ h ((cut s).runPure V ops hk ρ) :=
  PRSA.DWand.uncurry (Producer.verifyCut (L := L) (A := A) (Δ := Δ) V ops) Θ s hk good accept ρ h

/-- Sending a consumer proof through the structural obligations recovers
the same dependent postcondition witness for the actual producer. -/
theorem recoverPost {A : Ty L.Base} {Δ : Ctx L.Base} {Γ Γ₁ Θ : Ctx L.Base}
    (p : Producer L A Γ) (split : Binding.Cover Γ Γ₁ Θ) (k : Consumer L A Γ₁ Δ) (hk : k.isStraight)
    {P : Container.DepPoly.{_, _, u, w} (valueInteraction V A Γ)}
    {S : Container.DepPoly.{_, _, a, b} (interaction V Θ Δ)}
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
theorem cutEvidence {A : Ty L.Base} {Δ : Ctx L.Base} {Γ Γ₁ Θ : Ctx L.Base}
    (p : Producer L A Γ) (witness : Binding.Cover Γ Γ₁ Θ) (k : Consumer L A Γ₁ Δ) (hk : k.isStraight)
    {P : Container.DepPoly.{_, _, u, w} (valueInteraction V A Γ)}
    {S : Container.DepPoly.{_, _, a, b} (interaction V Θ Δ)}
    (good : Container.Evidence P (p.evalVal V ops)) (accept : k.Accepts V ops hk witness P S) :
    let l := k.lens V ops hk witness
    let proof := p.verifyCut V ops witness k hk (P := P) (S := S) good accept
    (l.ofDemand (Container.Evidence.map (l.demandMap accept) good) = proof) ∧
    ((l.toImplDep accept).run good = proof) :=
  ⟨rfl, rfl⟩

/-- The consumer's premise specializes the dependent action at exactly
the producer inputs chosen by the cover. -/
theorem cutAction {A : Ty L.Base} {Δ : Ctx L.Base} {Γ Γ₁ Θ : Ctx L.Base}
    (k : Consumer L A Γ₁ Δ) (hk : k.isStraight) (s : Binding.Cover Γ Γ₁ Θ)
    (P : Container.DepPoly.{_, _, u, w} (valueInteraction V A Γ))
    (S : Container.DepPoly.{_, _, a, b} (interaction V Θ Δ)) :
    k.Accepts V ops hk s P S = ((ρ : Env V Θ) → (h : S.Pre ρ) →
      P.act (s.split ρ).1 (fun x => S.Post ρ h (k.runPure V ops hk (s.split ρ).2 x))) :=
  rfl

end

section Verify
open Sonatina.Sequent Sonatina.Sequent.Relational Prelude.Container

universe symbols pure effect state stop pre post receipt extra forbidden pre' post'

variable {tot : Bool} {L : Sig.{symbols,pure,effect}} {V : L.Base → Type v}
  {R : Type state} {E : Type stop} {S : DepPoly.{_,_,pre,post} ((Eff L.Base L.Eff V).runtime R E)}
  {m : Machine (Eff L.Base L.Eff V) R E} {ops : PureOp L V} {Γ Δ : Ctx L.Base}
  {d : Command L Γ Δ} {ρ : Env V Γ} {t : R}
  {Q : Out R E (ExitVal V Δ) → Type receipt}

/-- Skipping the first field leaves the second in front of the free inputs.
Its certificate retains the caller's postcondition and evidence universe. -/
def verifySecond {A B : Ty L.Base} (x : Val V A) (y : Val V B)
    {body : Command L (B :: Γ) Δ}
    (cert : Command.Verify ops S tot Q body (y, ρ) t) :
    Consumer.Verify ops S tot Q (.splitSnd (A := A) body) ρ (x, y) t :=
  .splitSnd cert

/-- Change both the supplier's contract and the requested receipt before
executing the proof. The two specifications may use unrelated levels. -/
def mapReceipt {T : DepPoly.{_,_,pre',post'} ((Eff L.Base L.Eff V).runtime R E)}
    {Q' : Out R E (ExitVal V Δ) → Type receipt}
    (cert : Command.Verify ops S tot Q d ρ t) (rely : S.Map T) (give : ∀ o, Q o → Q' o)
    (ev : Evidence T m) {out : Out R E (ExitVal V Δ)}
    (path : d.eval (ElgotModel.rel m ops) ρ t out) : Q' out :=
  ((cert.mapSpec rely).mapQ give).run ev path

/-- The frame assertion and fault classification do not contribute to the
level of the final receipt, even when the derivation contains nested loops. -/
def verifyFramed [PRSA R] {F : R → Type extra} {Bad : E → Type forbidden}
    {frame whole : R} (σ : PRSA.Sep t frame whole) (f : F frame)
    (loc : m.Local Bad) (safe : ∀ a pre e, S.Post a pre (.inl e) → Bad e → Empty)
    (ev : Evidence S m) (cert : Command.Verify ops S tot Q d ρ t)
    {out : Out R E (ExitVal V Δ)} (path : d.eval (ElgotModel.rel m ops) ρ whole out) :
    Framed Q frame out :=
  (cert.frame (F := F) σ f).run (Evidence.frame F loc safe ev) path

/-- Renaming stops may change both the error and bad-stop levels. Neither
the index nor the new error level raises the admission or receipt level. -/
def renamed [PRSA R] {ι : Type u} {F : ι → Container.{a,b}} {E' : Type extra}
    {ms : (j : ι) → Machine (F j) R E}
    {specs : (j : ι) → DepPoly.{_,_,pre,post} ((F j).runtime R E)}
    {Bad : E → Type forbidden} {Bad' : E' → Type w}
    (f : E → E') (keep : ∀ e, Bad e → Bad' (f e))
    (loc : ∀ j, (ms j).Local Bad) (ev : ∀ j, Evidence (specs j) (ms j)) :
    let provider := (Machine.copair ms).mapStop f
    let spec : DepPoly.{_,_,pre,max stop post} ((Container.sigma F).runtime R E') :=
      (DepPoly.sigmaRuntime specs).mapStop f
    provider.Local Bad' × Evidence spec provider :=
  ⟨Machine.Local.mapStop f keep (Machine.Local.copair loc), (Evidence.copair ev).mapStop f⟩

def saturate [PRSA R] {frame whole : R} (σ : PRSA.Sep t frame whole)
    (h : Command.Verify ops (S.frame (fun _ => PUnit.{extra+1})) tot Q d ρ t) :
    Command.Verify ops (S.frame (fun _ => PUnit.{extra+1})) tot (Framed Q frame) d ρ whole :=
  h.frameIn σ

/-- The trivial contract imposes no requirement on which commands have
finite runs. Receipts and both contract fields may have unrelated levels. -/
def unrestricted (d : Command L Γ Δ) (ρ : Env V Γ) (t : R) (ops : PureOp L V) :
    Command.Verify ops (DepPoly.trivial.{_,_,pre,post} ((Eff L.Base L.Eff V).runtime R E)) false
      (fun _ => PUnit.{receipt+1}) d ρ t :=
  Command.Verify.trivial ops d ρ t

/-- Unrolling a body that captures every input reuses the invariant at
the same receipt level. The captured environment stays fixed. -/
def unroll {A : Ty L.Base} (p : Producer L A Γ)
    (body : Consumer L A Γ (A :: Δ)) (Inv : Val V A → R → Type receipt)
    (start : Inv (p.evalVal V ops ρ) t)
    (step : ∀ a u, Inv a u → Consumer.Verify ops S false (Δ := A :: Δ) (StepPost Inv Q) body ρ a u) :
    Command.Verify ops S false Q (.cut p (.diag Γ) body.twice.loop) ρ t := by
  refine .cut (.loop Inv ?_ ?_)
  · rw [Sonatina.Binding.Cover.splitDiag]
    exact start
  · rw [Sonatina.Binding.Cover.splitDiag]
    exact Consumer.Verify.twice (body := body) step

/-- A join may carry more data than the final receipt. The lifted interface
keeps the receipt universe independent of every runtime and contract level. -/
theorem embedReceipt (ops : PureOp L V) (d : Command L Γ Δ) (ha : d.isAcyclic)
    (ρ : Env V Γ) (t : R) (h : FreeDep S Q ((d.evalFree V ops ha ρ).thread t))
    (ev : Evidence S m)
    (path : d.eval (ElgotModel.rel m ops) ρ t (m.run (d.evalFree V ops ha ρ) t)) :
    ((Command.Verify.ofFreeDepLift ops d ha ρ t h).run ev path).down = h.run ev :=
  Command.Verify.run_ofFreeDepLift ops d ha ρ t h ev path

/-- Raising the receipt leaves inputs, effects and the totality judgment fixed. -/
def raisedReceipt (cert : Command.Verify ops S tot Q d ρ t) :
    Command.Verify ops S tot (fun o => ULift.{extra} (Q o)) d ρ t :=
  cert.raise fun _ => ULift.up

def computeReceipt (cert : Command.Verify ops S true Q d ρ t) (ev : Evidence S m) :
    (o : Out R E (ExitVal V Δ)) × d.eval (ElgotModel.rel m ops) ρ t o × Q o :=
  cert.total ev

theorem projectedReceipt (cert : Command.Verify ops S tot Q d ρ t)
    (ha : d.isAcyclic) (ev : Evidence S m) :
    (cert.toFreeDep ha).run ev = cert.run ev (d.freePath m ops ha ρ t) :=
  cert.run_toFreeDep ha ev _

end Verify

end Sonatina.Checks.Universes

namespace Sonatina.Checks.Universes.LargeSharing
open Prelude Sonatina.Binding Sonatina.Sequent

/-- Symbols and contexts live below semantic arguments, answers and computations. -/
abbrev T : Ty Type := .base Unit

inductive Symbol : Ty Type → Ty Type → Type 1 where
  | step : Symbol T T

abbrev L : Sig.{1,1,1} := ⟨Type, Symbol, Symbol⟩
abbrev V : Type → Type 2 := fun _ => PUnit

def ops : PureOp L V := by
  intro _ _ op
  cases op
  exact id

private def provider : Container.Machine (Eff L.Base L.Eff V) (PUnit.{2}) Unit := by
  rintro ⟨⟨op,x⟩,s⟩
  cases op
  exact .inr (x,s)

abbrev model : LawfulElgotModel.{1,1,1,2,3} L := LawfulElgotModel.rel provider ops

def request : Command L [T] [T] :=
  .perform Symbol.step .var (.left .nil) .covar

/-- Instantiate the cutCase, tailPeel and factorJoin chain. -/
theorem share (ρ : Env V [T, .sum .one .one]) :
    model.Rel ((Sharing56.unshared (L := L) (T := T) Symbol.step Symbol.step Symbol.step
      Symbol.step).eval model.toElgotModel ρ)
      ((Sharing56.shared (L := L) (T := T) Symbol.step Symbol.step Symbol.step
        Symbol.step).eval model.toElgotModel ρ) :=
  Sharing56.figure56 Symbol.step Symbol.step Symbol.step Symbol.step model ρ

private def keep : Consumer L T [T] [T] := .drop (.cut .var (.left .nil) .covar)
private def ask : Consumer L T [T] [T] := .drop request

theorem order (ρ : Env V [.sum T T, .sum T T]) :
    model.Rel ((Command.cut .var (.left (.right .nil)) (.caseSum
      (.muTilde (.cut .var (.right (.left .nil)) (.caseSum ask (.diag _) (.diag _) keep)))
      (.diag _) (.diag _)
      (.muTilde (.cut .var (.right (.left .nil)) (.caseSum ask (.diag _) (.diag _) ask))))).eval model.toElgotModel ρ)
      ((Command.cut .var (.right (.left .nil)) (.caseSum
        (.muTilde (.cut .var (.right (.left .nil)) (.caseSum ask.turn (.diag _) (.diag _) ask.turn)))
        (.diag _) (.diag _)
        (.muTilde (.cut .var (.right (.left .nil)) (.caseSum keep.turn (.diag _) (.diag _) ask.turn))))).eval
          model.toElgotModel ρ) :=
  Command.caseComm model .var (.left (.right .nil)) .var (.left .nil) ask keep ask ask ρ

/-- The identity provider returns both operands and keeps the state. -/
private theorem independent (x y : Val V T) : model.Commutes Symbol.step x Symbol.step y :=
  fun _ _ _ => Iff.rfl

private def done : Command L [T, T] [T] := .cut .var (.left (.right .nil)) keep

theorem commute (ρ : Env V [T, T]) :
    model.Rel ((Command.perform Symbol.step .var (.left (.right .nil)) (.muTilde
      (.perform Symbol.step .var (.right (.left .nil)) (.muTilde done)))).eval model.toElgotModel ρ)
      ((Command.swapPerform (L := L) Symbol.step .var Symbol.step .var
        (.left (.right .nil)) (.left .nil) (.both done)).eval model.toElgotModel ρ) :=
  Command.performComm model Symbol.step .var (.left (.right .nil))
    Symbol.step .var (.left .nil) (.both done) ρ (independent _ _)

/-- The two requests read a common input. Their order still requires
value-specific commutation in the execution model. -/
theorem sharedCommute (ρ : Env V [T]) :
    model.Rel ((Command.perform Symbol.step .var (.both .nil) (.muTilde
      (.perform Symbol.step .var (.right (.left .nil)) (.muTilde done)))).eval model.toElgotModel ρ)
      ((Command.swapPerform (L := L) Symbol.step .var Symbol.step .var
        (.both .nil) (.left .nil) (.both done)).eval model.toElgotModel ρ) :=
  Command.performComm model Symbol.step .var (.both .nil)
    Symbol.step .var (.left .nil) (.both done) ρ (independent _ _)

theorem bypass (ρ : Env V [T, T]) :
    let d : Command L [T] [T] := .cut .var (.left .nil) .covar
    model.Rel (resume model.toModel (d.evalIn model.toElgotModel (.skip (x := T) (.keep .nil))
      (ρ.1, ⟨⟩)) (ask.eval model.toElgotModel ρ.2))
      (model.ret (Sum.inl ρ.1 : ExitVal V [T])) :=
  Command.joinBypass model (.cut .var (.left .nil) .covar) (.left (.right .nil)) ask ρ

theorem fold (ρ : Env V [T]) :
    let F := LawfulModel.free L V ops
    F.Rel (F.fold (request.evalFree V ops trivial ρ)) (request.evalAcyclic F.toModel trivial ρ) :=
  request.evalFold (LawfulModel.free L V ops) trivial ρ

private def finish : Consumer L T [] [T,T] :=
  let arm : Consumer L .one [T] [T] := .drop (.cut .var (.left .nil) .covar)
  .muTilde (.cut (.inr .unit) (.right .nil) (.caseSum arm (.both .nil) (.left (.right .nil)) arm))
private def cycleOnce : Command L [T] [T] := .cut .var (.left .nil) finish.loop

theorem peel (ρ : Env V [T]) :
    model.Rel (cycleOnce.eval model.toElgotModel ρ)
      ((Command.join (.cut .var (.left .nil) finish) (.left .nil) (.both .nil)
        finish.loop).eval model.toElgotModel ρ) :=
  Consumer.loopUnfold model finish ⟨⟩ ρ.1

theorem twice (ρ : Env V [T]) :
    model.Rel (cycleOnce.eval model.toElgotModel ρ)
      ((Command.cut .var (.left .nil) finish.twice.loop).eval model.toElgotModel ρ) :=
  Command.loopUnroll2 model .var (.left .nil) finish ρ

theorem agrees (ρ : Env V [T]) (s : PUnit.{2}) (o : Unit ⊕ ExitVal V [T] × PUnit.{2}) :
    Nonempty (cycleOnce.eval (ElgotModel.rel provider ops) ρ s o) ↔
      ∃ n, cycleOnce.eval (ElgotModel.fuel provider ops) ρ s n = some o :=
  cycleOnce.relIffFuel provider ops ρ s o

inductive Stop : Ty Type → Ty Type → Type 1 where
  | abort : Stop T .zero

abbrev AbortSig : Sig.{1,1,1} := ⟨Type, Symbol, Stop⟩

private def stopper : Container.Machine (Eff AbortSig.Base AbortSig.Eff V) PUnit.{2} Unit :=
  fun _ => .inl ()

private abbrev combined : LawfulElgotModel.{1,1,1,2,3} (Sig.sum Symbol Stop Symbol Symbol) :=
  LawfulElgotModel.rel (Sig.sumMachine stopper provider)
    (PureOp.sum ops ops)

/-- The right injection dispatches to the returning provider even though
the left one always stops. Both providers use the same large carrier. -/
theorem returningSlice (ρ : Env V [T]) :
    combined.Rel ((request.mapSig (.inr (P₁ := Symbol) (E₁ := Stop))).eval
      combined.toElgotModel ρ) (request.eval model.toElgotModel ρ) :=
  request.eval_mapSig (.inr (P₁ := Symbol) (E₁ := Stop)) combined ρ

theorem abortJoin (M : LawfulElgotModel.{1,1,1,2,2} AbortSig)
    (ρ : Env M.ValBase [T]) (k : Consumer AbortSig T [] [T]) :
    let d : Command AbortSig [T] [] := .perform Stop.abort .var (.left .nil) .absurd
    M.Rel (resume M.toModel (d.evalIn M.toElgotModel (thinEmpty [T,T]) ρ) (k.eval M.toElgotModel ⟨⟩))
      (d.evalIn M.toElgotModel (thinEmpty [T]) ρ) :=
  Command.performAbortJoin M Stop.abort .var (.left .nil) k ρ

/-- The same primitive syntax admits both a small arithmetic carrier
and a larger singleton carrier. -/
private def step : Command L [T] [T] :=
  .cut (.prim Symbol.step .var) (.left .nil) .covar

private def increment : PureOp L (fun _ => Nat) := by
  intro _ _ op
  cases op
  exact Nat.succ

theorem interpret (n : Nat) :
    Command.runPureIn (L := L) V ops (.skip (x := T) (.keep .nil)) step True.intro (PUnit.unit, PUnit.unit) = .inr (.inl PUnit.unit) ∧
    Command.runPureIn (L := L) (fun _ => Nat) increment (.skip (x := T) (.keep .nil)) step True.intro (n, PUnit.unit) = .inr (.inl (n + 1)) :=
  ⟨rfl, rfl⟩

private def input : Container.DepPoly (valueInteraction V T [T]) where
  Pre _ := Unit
  Post _ _ _ := Unit

private def target : Container.DepPoly (interaction V [T] [T, T]) where
  Pre _ := Unit
  Post ρ _ z := PLift (z = .inr (.inl ρ.1))

/-- Both exits have the same payload type. The receipt requires the second. -/
def secondExit : Container.Evidence target
    (fun ρ => step.runPureIn V ops (.skip (x := T) (.keep .nil)) True.intro ρ) :=
  let post : Container.DepPoly (interaction V [T] [T]) :=
    ⟨target.Pre, fun ρ h y => target.Post ρ h (.inr y)⟩
  Producer.verifyCut (L := L) (Δ := [T]) V ops (.prim Symbol.step .var)
    (.left .nil) .covar True.intro (P := input) (S := post)
    (fun _ _ => ()) (fun ρ _ => ⟨(), fun y _ => by cases y; cases ρ.1; exact ⟨rfl⟩⟩)

/-- One input feeds an increment and the consumer of that increment.
The shared occurrence in the separating conjunction is computational. -/
private def sharing : PRSA.Star (Producer L T) (Consumer.onInputs L T [.tensor T T]) [T] :=
  ⟨.prim Symbol.step .var, .both .nil, .muTilde
    (.cut (.pair .var (.left (.right .nil)) .var) (.left (.left .nil)) .covar)⟩

private def incSpec : Container.DepPoly (valueInteraction (fun _ => Nat) T [T]) where
  Pre _ := Unit
  Post ρ _ y := PLift (y = Nat.succ ρ.1)

private def pairSpec : Container.DepPoly (interaction (fun _ => Nat) [T] [.tensor T T]) where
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

/-- Only the middle position of this cover is shared, despite the repeated type. -/
theorem overlap (A : Type) :
    let w : Cover [A, A] [A, A] [A, A, A] := .left (.both (.right .nil))
    w.fromLeft (.there .here) = w.fromRight .here ∧
      w.fromLeft .here ≠ w.fromRight (.there .here) :=
  ⟨rfl, fun h => nomatch h⟩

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

/-- Reorder two same-typed exports with distinct addresses. -/
theorem swapPublic (T : Type) (a b : Nat) :
    let w := (leftGrouping T T).2
    let π : (published T T).Eqv (published T T) := (.swap, .nil)
    (w.resp (.refl _, .refl _) (.refl _, .refl _) π).exports
      (F := fun _ => Nat) (a, ⟨⟩) (b, ⟨⟩) = (b, a, ⟨⟩) := by
  intro w π
  exact w.exportsResp (F := fun _ => Nat)
    (show LabelIntf.Eqv ⟨[T], [T]⟩ ⟨[T], [T]⟩ from (.refl _, .refl _))
    (show (entry T).Eqv (entry T) from (.refl _, .refl _)) π (a, ⟨⟩) (b, ⟨⟩)

end Sonatina.Checks.Universes.Labels

namespace Sonatina.Checks.Universes
open Sequent Backend

/-- Receipt computation commutes with target selection even when sort,
value, resource, stop and receipt levels are all independent. -/
theorem selectedReceipt {L : Sig.{u,a,b}} {V : L.Base → Type v}
    {R : Type r} {E : Type w} {M : TargetMachine}
    {A : Ty L.Base} {Γ : Ctx L.Base} {rt : Runtime M L V R E}
    {ops : PureOp L V} {read : M.Env → Env V Γ} {encode : Val V A → M.Ret}
    {Metrics : Type c} (C : Compiler.{u,a,b,v,r,w,y} M rt ops read encode Metrics)
    {base : Driver.Artifact C.target} (pool : List (C.Eligible base))
    (cost : Driver.Artifact C.target → Nat)
    {Q P : Relational.Out R E (ExitVal V [A]) → Type y} {cd : M.Env} {sent world}
    (ref : rt.Refines sent cd world)
    (source : Command.Verify ops rt.spec true Q base.source (read cd) sent)
    (clean : Clean rt Q)
    (winner : Command.Verify ops rt.spec false P
      (Candidate.choose cost pool).winner.term.source (read cd) sent) :
    (C.runSelected pool cost cd ref source clean winner).receipt =
      (source.total rt.ev).2.2 := rfl

end Sonatina.Checks.Universes
