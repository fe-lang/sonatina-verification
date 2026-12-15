import Sonatina.Sequent.Projection
import Sonatina.Core.Hole

/-!
# Principal cut reduction

An emission facing a case analysis selects a single branch. Compose the
argument substitutions, reuse the branch, and derive its new contract from
the cut. The comparison includes requests made by the selected branch.
-/

set_option autoImplicit false
set_option genInjectivity false

universe t v r p q o s d a b

namespace Sonatina.Sequent

open Prelude Prelude.Container Sonatina.Binding
open scoped Prelude

variable {Ty : Type t} {R : Type r} [PRSA R] {V : Ty → Type v}
  {L : Language.{t,v,r,p,q,o,s,d,a,b} R V}
  {i j k : R} {Γ : List Ty} {P I Q Z : Ports Ty}
  {A : Contract.{p,q,v,max t v} (All V Γ) (Message V P)}
  {B : Contract.{p,q,max t v,max t v} (Message V Q) (Message V Z)}
  {S : Contract.{p,q,v,max t v} (All V Γ) (Message V Z)}

/-- Keep the external judgment and compare the open computations pointwise. -/
structure Rewrite (src : Command L k Γ Z S) where
  term : Command L k Γ Z S
  agrees : (x : All V Γ) → src.exec x ≡ term.exec x

/-- Instantiate the cut rule on the constructor's actual response. Transport
the admission and return obligation together along substitution composition. -/
def betaMap (tgt : Target Γ P) (ok : Evidence A tgt.send) (prep : Wire P I)
    (w : Comp (need I) (offer Q) closed)
    (link : Link prep w A B (closedSpec S)) :
    let dst := Transfer.target prep w tgt.tag
    DepPoly.Map (closedSpec S) (restrict (closedSpec (restrict B (fun ys => ⟨dst.tag, ys⟩)))
      (Input.select (tgt.args.select dst.args))) :=
  fun x => match x with
    | .inr m => m.1.2.ofNil
    | .inl xs => fun h =>
      let dst := Transfer.target prep w tgt.tag
      Identity.transport (fun ys : All V dst.tag.1 =>
          (m : B.Pre ⟨dst.tag, ys⟩) ×
            ((z : Message V Z) → B.Post ⟨dst.tag, ys⟩ m z → S.Post xs h z))
        (All.selectSelect xs tgt.args dst.args).symm
        (link.resume xs h (tgt.send xs) (ok xs (link.start xs h)))

/-- Only a closed cut can discard all the unselected clauses. -/
def beta (split : PRSA.Sep PRSA.unit j k)
    (tgt : Target Γ P) (ok : Evidence A tgt.send) (prep : Wire P I)
    (w : Comp (need I) (offer Q) closed)
    (arms : (u : Tag Q) → Command L j u.1 Z (restrict B (fun ys => ⟨u, ys⟩)))
    (link : Link prep w A B (closedSpec S)) :
    Rewrite (Code.cut split (.emit tgt ok) prep w (.cases (B := B) arms) link) :=
  let dst := Transfer.target prep w tgt.tag
  let body := arms dst.tag
  ⟨.subst split (tgt.args.select dst.args) body (betaMap tgt ok prep w link),
    fun x => Identity.cong body.exec (All.selectSelect x tgt.args dst.args).symm⟩

def Rewrite.keep (cmd : Command L k Γ Z S) : Rewrite cmd := ⟨cmd, fun _ => .refl⟩

private def reduceEmit (tgt : Target Γ P) (ok : Evidence A tgt.send) (prep : Wire P I) :
    {j : R} → {Q Z B : _} → (c : Consumer L j Q Z B) →
    {k : R} → {S : Contract (All V Γ) (Message V Z)} →
    (split : PRSA.Sep PRSA.unit j k) → (w : Comp (need I) (offer Q) closed) →
    (link : Link prep w A B (closedSpec S)) →
    Rewrite (Code.cut split (.emit tgt ok) prep w c link)
  | _, _, _, _, .ret h, _, _, split, w, link =>
      .keep (.cut split (.emit tgt ok) prep w (.ret h) link)
  | _, _, _, _, .cases arms, _, _, split, w, link => beta split tgt ok prep w arms link

private def reduceProducer (c : Consumer L j Q Z B) :
    {i : R} → {Γ P A : _} → (src : Producer L i Γ P A) →
    {k : R} → {S : Contract (All V Γ) (Message V Z)} →
    (split : PRSA.Sep i j k) → (prep : Wire P I) → (w : Comp (need I) (offer Q) closed) →
    (link : Link prep w A B (closedSpec S)) →
    Rewrite (Code.cut split src prep w c link)
  | _, _, _, _, .activate body, _, _, split, prep, w, link =>
      .keep (.cut split (.activate body) prep w c link)
  | _, _, _, _, .emit tgt ok, _, _, split, prep, w, link =>
      reduceEmit tgt ok prep c split w link

/-- Existential views for focusing a cut with a fixed outer judgment. -/
structure Source (L : Language.{t,v,r,p,q,o,s,d,a,b} R V) (Γ : List Ty) (i : R) where
  exits : Ports Ty
  spec : Contract (All V Γ) (Message V exits)
  term : Producer L i Γ exits spec

structure Continuation (L : Language.{t,v,r,p,q,o,s,d,a,b} R V)
    (P Z : Ports Ty) (j : R) where
  entries : Ports Ty
  imports : Ports Ty
  prep : Wire P imports
  binding : Comp (need imports) (offer entries) closed
  spec : Contract (Message V entries) (Message V Z)
  term : Consumer L j entries Z spec

/-- A producer is the fixed side. Its protocol determines which tables can
accompany a replacement consumer. Keep the original orientation of the split. -/
def cutAssembly (L : Language.{t,v,r,p,q,o,s,d,a,b} R V) (Γ : List Ty) (Z : Ports Ty)
    (S : Contract.{p,q,v,max t v} (All V Γ) (Message V Z)) : Hole.Assembly R where
  Context := Source L Γ
  Filler src := Continuation L src.exits Z
  Fits _ z := Link z.qx.prep z.qx.binding z.px.spec z.qx.spec (closedSpec S)

def assemble (t : (cutAssembly L Γ Z S).Term k) : Command L k Γ Z S :=
  .cut t.parts.sep t.parts.px.term t.parts.qx.prep t.parts.qx.binding t.parts.qx.term t.fits

/-- A dependent separating implication for every compatible continuation.
The rewrite is indexed by the exact assembled command, including the wiring. -/
def reduceWith (src : (cutAssembly L Γ Z S).Context i) :
    (cutAssembly L Γ Z S).Certifies src (fun t => Rewrite (assemble t)) :=
  fun split c link => reduceProducer c.term src.term split c.prep c.binding link

/-- Attempt one principal reduction at the root. No traversal of the unused arms. -/
def Command.reduce : {k : R} → {Γ Z S : _} → (cmd : Command L k Γ Z S) → Rewrite cmd
  | _, _, _, _, .op code adapt => .keep (.op code adapt)
  | _, _, _, _, .cut split src prep w c link =>
      reduceWith (L := L) ⟨_, _, src⟩ split ⟨_, _, prep, w, _, c⟩ link
  | _, _, _, _, .seq split left args flow right link =>
      .keep (.seq split left args flow right link)
  | _, _, _, _, .subst split args body adapt => .keep (.subst split args body adapt)

end Sonatina.Sequent

/-!
## Factoring executable sequents

A focused occurrence retains the enclosing evidence. Its context acts on
code and on label views. A replacement can change the internal frontier.
Agreement includes external requests and the continuations of those requests.
-/

namespace Sonatina.Sequent

open Prelude Prelude.Container Sonatina.Binding
open scoped Prelude

variable {Ty : Type t} {R : Type r} [PRSA R] {V : Ty → Type v}
  {L : Language.{t,v,r,p,q,o,s,d,a,b} R V}
  {i j k : R} {Γ Δ Θ : List Ty} {P I Q Z : Ports Ty} {U W K : Labels Ty}
  {A : Spec.{t,v,p,q} V Γ P U} {B : Spec.{t,v,p,q} V Δ Z W}
  {S : Spec.{t,v,p,q} V Θ Q K}

def Code.Agrees (x y : Code L i Γ P U A) :=
  (u : Input V Γ U.exports) → Free.Agreement (x.eval u) (y.eval u)

def Rewrite.openAgreement {T : Contract (All V Γ) (Message V P)} {d : Command L i Γ P T}
    (e : Rewrite d) : d.Agrees e.term
  | .inl x => .ofIdentity (e.agrees x)
  | .inr m => m.1.2.ofNil

/-- A context at the fixed typing judgment of the selected subterm.
The induced action on bindings must work for every replacement. -/
structure Code.Focus (whole : Code L j Δ Z W B) (part : Code L i Γ P U A) where
  plug : Code L i Γ P U A → Code L j Δ Z W B
  rebuild : plug part ≡ whole
  project : View U → View W
  commutes : (x : Code L i Γ P U A) → (plug x).view ≡ project x.view
  congr : {x y : Code L i Γ P U A} → x.Agrees y → (plug x).Agrees (plug y)

namespace Code.Focus

variable {x : Code L i Γ P U A} {y : Code L j Δ Z W B} {z : Code L k Θ Q K S}

def factor (h : Focus y x) : Hole.Factor h.plug y := ⟨x, h.rebuild⟩

def compose (g : Focus z y) (h : Focus y x) : Focus z x where
  plug e := g.plug (h.plug e)
  rebuild := (Identity.cong g.plug h.rebuild).trans g.rebuild
  project v := g.project (h.project v)
  commutes e := (g.commutes _).trans (Identity.cong g.project (h.commutes e))
  congr a := g.congr (h.congr a)

def replace (h : Focus y x) {x' : Code L i Γ P U A} (e : x.Agrees x') :
    y.Agrees (h.plug x') :=
  Identity.transport (fun d => d.Agrees (h.plug x')) h.rebuild (h.congr e)

section Sequence

variable {T : Spec.{t,v,p,q} V Γ Z K}

private def together (split : PRSA.Sep i j k) (args : Args P Δ)
    (flow : Forward U W K) (link : flow.Fits args A B T)
    {l l' : Code L i Γ P U A} {r r' : Code L j Δ Z W B}
    (a : l.Agrees l') (b : r.Agrees r') :
    (Code.seq split l args flow r link).Agrees (.seq split l' args flow r' link) :=
  fun u =>
    let next : (m : Input V Δ W.exports ⊕ Message V K.imports) →
        Free.Agreement (flow.finish r.eval m) (flow.finish r'.eval m) :=
      fun m => match m with
        | .inl t => (b t).bind (f := fun z => .pure (flow.leave z))
            (g := fun z => .pure (flow.leave z)) fun _ => .pure .refl
        | .inr _ => .pure .refl
    let same : (start : Input V Γ U.exports ⊕ Input V Δ W.exports) →
        Free.Agreement
          (Sum.elim (fun t => (l.eval t).bind fun m => flow.finish r.eval (flow.handoff args m))
            (fun t => flow.finish r.eval (.inl t)) start)
          (Sum.elim (fun t => (l'.eval t).bind fun m => flow.finish r'.eval (flow.handoff args m))
            (fun t => flow.finish r'.eval (.inl t)) start) :=
      fun start => match start with
        | .inl t => (a t).bind (fun m => next (flow.handoff args m))
        | .inr t => next (.inl t)
    same (flow.enter u)

def left (split : PRSA.Sep i j k) (l : Code L i Γ P U A) (args : Args P Δ)
    (flow : Forward U W K) (r : Code L j Δ Z W B) (link : flow.Fits args A B T) :
    Focus (.seq split l args flow r link) l where
  plug e := .seq split e args flow r link
  rebuild := .refl
  project v := .join flow.binding v r.view
  commutes _ := .refl
  congr h := together split args flow link h (fun _ => .refl _)

def right (split : PRSA.Sep i j k) (l : Code L i Γ P U A) (args : Args P Δ)
    (flow : Forward U W K) (r : Code L j Δ Z W B) (link : flow.Fits args A B T) :
    Focus (.seq split l args flow r link) r where
  plug e := .seq split l args flow e link
  rebuild := .refl
  project v := .join flow.binding l.view v
  commutes _ := .refl
  congr h := together split args flow link (fun _ => .refl _) h

end Sequence

def subst {T : Spec.{t,v,p,q} V Δ P U} (split : PRSA.Sep PRSA.unit i k)
    (args : Sub Δ Γ) (x : Code L i Γ P U A)
    (adapt : DepPoly.Map T (restrict A (Input.select args))) :
    Focus (.subst split args x adapt) x where
  plug e := .subst split args e adapt
  rebuild := .refl
  project := id
  commutes _ := .refl
  congr h u := h (Input.select args u)

def activate {D : Contract (All V Γ) (Message V P)}
    {C : Contract (Message V Q) (Message V Z)} {T : Spec.{t,v,p,q} V Γ Z K}
    (split : PRSA.Sep i j k) (x : Command L i Γ P D) (prep : Wire P I)
    (w : Comp (need I) (offer Q) K) (dst : Consumer L j Q Z C) (link : Link prep w D C T) :
    Focus (.cut split (.activate x) prep w dst link) x where
  plug e := .cut split (.activate e) prep w dst link
  rebuild := .refl
  project v := .join w (v.send I) dst.view
  commutes _ := .refl
  congr h u := match u with
    | .inl a => (h (.inl a)).bind
        (f := fun m => Output.continueWith dst.exec K.imports (Transfer.route prep w m))
        (g := fun m => Output.continueWith dst.exec K.imports (Transfer.route prep w m))
        (fun _ => .refl _)
    | .inr _ => .refl _

end Code.Focus
end Sonatina.Sequent
