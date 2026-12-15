import Sonatina.Sequent.Syntax
import Sonatina.Binding

/-!
# Binding projection for positive sequents

Each arm contributes its own entry and the bindings of its nested commands.
The control witness at the cut joins these entries to the prepared imports.
The projection records label occurrences, leaving code and contracts in the
command that determines it.
-/

set_option autoImplicit false
set_option genInjectivity false

universe t y v r p q o s d a b

namespace Sonatina.Sequent

open Prelude Sonatina.Binding
open scoped Prelude

variable {Ty : Type t}

/-- Label leaves distinguish jumps and entries even for empty argument rows. -/
inductive Marker : Interface (List Ty) → Type t where
  | empty : Marker closed
  | jump (I : Ports Ty) : Marker (need I)
  | entry (x : List Ty) : Marker (offer [x])

structure View (K : Interface (List Ty)) where
  frontier : Frontier (List Ty)
  tree : Tree Marker frontier K

namespace View

variable {L R K : Interface (List Ty)} {I Q : Ports Ty} {x : List Ty}
  {Y : Type y}

def empty : View (Ty := Ty) closed :=
  ⟨_, .leaf .empty⟩

def join (w : Comp L R K) (l : View L) (r : View R) : View K :=
  ⟨_, .join (.pair _ _) w l.tree r.tree⟩

def send (src : View (Ty := Ty) closed) (I : Ports Ty) : View (need I) :=
  join (Interface.emptyLeft _) src ⟨_, .leaf (.jump I)⟩

private def prepend (x : List Ty) (Q : Ports Ty) :
    Comp (offer [x]) (offer Q) (offer (x :: Q)) :=
  ⟨⟨.ordered .nil, .ordered (.left .nil)⟩,
   ⟨.ordered .nil, .ordered (.allLeft true Q)⟩,
   .ordered (.left (.allRight false Q)), .ordered .nil⟩

/-- Enumerate the clauses in port order, including distinct occurrences of
the same row. Each subtree keeps its internal bindings. -/
def cases : (Q : Ports Ty) → (Tag Q → View (Ty := Ty) closed) → View (offer Q)
  | [], _ => empty
  | x :: xs, arms =>
    let h := join (Interface.emptyLeft _) (arms ⟨x, .here⟩) ⟨_, .leaf (.entry x)⟩
    join (prepend x xs) h (cases xs (fun j => arms ⟨j.1, .there j.2⟩))

/-- Addresses of the jumps added after the producer. -/
def jump (src : View (Ty := Ty) closed) (I : Ports Ty) (i : Elem x I) :
    (send src I).frontier.uses x := .inr i

/-- Address of a clause's own entry, distinct from entries in its body. -/
def entry : (Q : Ports Ty) → (arms : Tag Q → View (Ty := Ty) closed) → Elem x Q →
    (cases Q arms).frontier.defs x
  | _, _, .here => .inl (.inr .here)
  | _ :: xs, arms, .there j =>
    .inr (entry xs (fun t => arms ⟨t.1, .there t.2⟩) j)

def jumpEval (src : View (Ty := Ty) closed) (i : Elem x I)
    (e : (send src I).frontier.defs x → Y) (z : Elem x I → Y) :
    ((send src I).tree.eval x Y).jump e z (jump src I i) ≡ z i :=
  let w := Interface.emptyLeft (need I)
  let h : w.right i ≡ .inr i :=
    (Identity.cong (Sum.map id w.imports.fromRight) (Binds.unboundRoute i)).trans
      (Identity.cong Sum.inr (Split.keepRight true i))
  Identity.cong (Sum.elim ((src.tree.eval x Y).enter (fun j => e (.inl j))) z) h

private def keepLeft : {Q : Ports Ty} → (j : Elem x Q) →
    (Split.allLeft true Q).fromLeft j ≡ j
  | _, .here => .refl
  | _, .there j => Identity.cong Elem.there (keepLeft j)

private def exposeTail (a : List Ty) (j : Elem x Q) :
    (prepend a Q).expose (.there j) ≡ .inr j :=
  let w := prepend a Q
  (Identity.cong (fun v => Sum.map w.bindLeft.exports.fromLeft w.bindRight.exports.fromLeft
    (Sum.map id id (Sum.map Elem.there id v))) (Split.classifyRight j)).trans
      (Identity.cong Sum.inr (keepLeft j))

def entryEval : (Q : Ports Ty) → (arms : Tag Q → View (Ty := Ty) closed) → (j : Elem x Q) →
    (e : (cases Q arms).frontier.defs x → Y) →
    ((cases Q arms).tree.eval x Y).enter e j ≡ e (entry Q arms j)
  | _, _, .here, _ => .refl
  | a :: xs, arms, .there j, e =>
    let rest := fun t : Tag xs => arms ⟨t.1, .there t.2⟩
    let h := join (Interface.emptyLeft _) (arms ⟨a, .here⟩) ⟨_, .leaf (.entry a)⟩
    let f := (h.tree.eval x Y).enter (fun i => e (.inl i))
    let g := ((cases xs rest).tree.eval x Y).enter (fun i => e (.inr i))
    (Identity.cong (Sum.elim f g) (exposeTail a j)).trans (entryEval xs rest j _)

/-- Each prepared jump reaches the arm selected by the binding, or the
residual import selected by that very same witness. -/
def routeOpen (w : Comp (need I) (offer Q) K) (src : View (Ty := Ty) closed)
    (arms : Tag Q → View (Ty := Ty) closed) (i : Elem x I) :
    (join w (send src I) (cases Q arms)).tree.route x (.inl (.inl (jump src I i))) ≡
      Sum.map (fun j => Sum.inr (entry Q arms j)) id (w.left i) :=
  let Y := Tree.Target (join w (send src I) (cases Q arms)).frontier K x
  let e : (cases Q arms).frontier.defs x → Y := fun j => .inl (.inr j)
  let z : Elem x Q ⊕ Elem x K.imports → Y :=
    Sum.elim (((cases Q arms).tree.eval x Y).enter e) Sum.inr
  let h : (k : Elem x Q ⊕ Elem x K.imports) →
      z k ≡ Sum.map (fun j => Sum.inr (entry Q arms j)) id k :=
    fun k => match k with
      | .inl j => entryEval Q arms j e
      | .inr _ => .refl
  (jumpEval (Y := Y) src i (fun j => .inl (.inl j)) (fun j => z (w.left j))).trans (h (w.left i))

/-- Direct jumps reach their designated clauses even when entries are re-exported. -/
def routeDirect {E : Ports Ty} (w : Comp (need I) (offer Q) (offer E)) (src : View (Ty := Ty) closed)
    (arms : Tag Q → View (Ty := Ty) closed) (i : Elem x I) :
    (join w (send src I) (cases Q arms)).tree.route x (.inl (.inl (jump src I i))) ≡
      .inl (.inr (entry Q arms (w.direct i))) :=
  let h : (d : Elem x Q ⊕ Elem x []) →
      (Sum.map (fun j => Sum.inr (entry Q arms j)) id d :
        Tree.Target (join w (send src I) (cases Q arms)).frontier (offer E) x) ≡
        .inl (.inr (entry Q arms (Sum.elim id Elem.ofNil d))) :=
    fun d => match d with
      | .inl _ => .refl
      | .inr i => i.ofNil
  (routeOpen w src arms i).trans (h (w.left i))

/-- A public entry can only be re-exported from the consumer. -/
def routeExport (w : Comp (need I) (offer Q) K) (src : View (Ty := Ty) closed)
    (arms : Tag Q → View (Ty := Ty) closed) (i : Elem x K.exports) :
    (join w (send src I) (cases Q arms)).tree.route x (.inr i) ≡
      .inl (.inr (entry Q arms (Sum.elim Elem.ofNil id (w.expose i)))) :=
  let Y := Tree.Target (join w (send src I) (cases Q arms)).frontier K x
  let l := ((send src I).tree.eval x Y).enter (fun j => .inl (.inl j))
  let r := ((cases Q arms).tree.eval x Y).enter (fun j => .inl (.inr j))
  let h : (d : Elem x [] ⊕ Elem x Q) →
      Sum.elim l r d ≡ .inl (.inr (entry Q arms (Sum.elim Elem.ofNil id d))) :=
    fun d => match d with
      | .inl j => j.ofNil
      | .inr j => entryEval (Y := Y) Q arms j (fun q => .inl (.inr q))
  h (w.expose i)

/-- Recover the clause occurrence from its address. An internal address, for
example a binder in a nested cut, has no tag in the outer cases. -/
def clause : (Q : Ports Ty) → (arms : Tag Q → View (Ty := Ty) closed) →
    (cases Q arms).frontier.defs x → Option (Elem x Q)
  | [], _, i => i.ofNil
  | _ :: _, _, .inl (.inl _) => none
  | _ :: _, _, .inl (.inr j) =>
    j.consCases (motive := fun y _ => Option (Elem y (_ :: _))) (some .here) (fun _ k => k.ofNil)
  | _ :: xs, arms, .inr k =>
    (clause xs (fun t => arms ⟨t.1, .there t.2⟩) k).map Elem.there

def clauseEntry : (Q : Ports Ty) → (arms : Tag Q → View (Ty := Ty) closed) → (j : Elem x Q) →
    clause Q arms (entry Q arms j) ≡ some j
  | _, _, .here => .refl
  | _ :: xs, arms, .there j =>
    Identity.cong (Option.map Elem.there) (clauseEntry xs (fun t => arms ⟨t.1, .there t.2⟩) j)

end View
end Sonatina.Sequent

/-!
## From a sequent to its label wiring

The term fixes every label composition and the order of the clauses.
To compare routing with execution, supply the prepared fields at the jump
and recover the destination clause or outstanding import from the tree.
-/

namespace Sonatina.Sequent

open Prelude Sonatina.Binding
open scoped Prelude

variable {Ty : Type t} {V : Ty → Type v} {R : Type r} [PRSA R]
  {L : Language.{t,v,r,p,q,o,s,d,a,b} R V}

mutual
  def Producer.view : {i : R} → {Γ P A : _} → Producer L i Γ P A → View (Ty := Ty) closed
    | _, _, _, _, .emit .. => .empty
    | _, _, _, _, .activate body => body.view

  def Consumer.armView : {i : R} → {Q Z B : _} → Consumer L i Q Z B →
      Tag Q → View (Ty := Ty) closed
    | _, _, _, _, .ret _, _ => .empty
    | _, _, _, _, .cases arms, j => (arms j).view

  def Code.view : {i : R} → {Γ Z K S : _} → Code L i Γ Z K S → View K
    | _, _, _, _, _, .op .. => .empty
    | _, _, _, _, _, .cut _ src _ w dst _ =>
      .join w (src.view.send _) (.cases _ dst.armView)
    | _, _, _, _, _, .seq _ left _ flow right _ =>
      .join flow.binding left.view right.view
    | _, _, _, _, _, .subst _ _ body _ => body.view
end

variable {Γ x : List Ty} {P I Q Z : Ports Ty} {K : Labels Ty} {i j k : R}
  {A : Contract.{p,q,v,max t v} (All V Γ) (Message V P)}
  {B : Contract.{p,q,max t v,max t v} (Message V Q) (Message V Z)}
  {S : Spec.{t,v,p,q} V Γ Z K}

def Consumer.view (dst : Consumer L j Q Z B) : View (offer Q) :=
  .cases Q dst.armView

/-- Decode at the cut boundary. An address inside the producer or inside
a nested command is outside this consumer's entry protocol. -/
def Consumer.decode {D : Type t} (dst : Consumer L j Q Z B) (J : Ports Ty)
    (xs : All V x) : (D ⊕ dst.view.frontier.defs x) ⊕ Elem x J → Option (Output V Q J)
  | .inl (.inl _) => none
  | .inl (.inr a) =>
    (View.clause Q dst.armView a).map (fun b => Output.done ⟨⟨x, b⟩, xs⟩ J)
  | .inr i => some (Output.escape ⟨⟨x, i⟩, xs⟩)

def Consumer.decodeEntry {D : Type t} (dst : Consumer L j Q Z B) (J : Ports Ty)
    (xs : All V x) (b : Elem x Q) :
    dst.decode (D := D) J xs (.inl (.inr (View.entry Q dst.armView b))) ≡
      some (Output.done ⟨⟨x, b⟩, xs⟩ J) :=
  Identity.cong (Option.map (fun j => Output.done (Z := Q) (V := V) ⟨⟨x, j⟩, xs⟩ J))
    (View.clauseEntry Q dst.armView b)

private def routePrepared (src : Producer L i Γ P A) (prep : Wire P I) {E : Ports Ty} :
    {J : Ports Ty} → (w : Comp (need I) (offer Q) ⟨E, J⟩) → (dst : Consumer L j Q Z B) →
    (m : Message V P) →
    let a := prep.deliver m
    let v := View.join w (src.view.send I) dst.view
    dst.decode J a.2 (v.tree.route _ (.inl (.inl (src.view.jump I a.1.2)))) ≡
      some (Transfer.route prep w m)
  | [], w, dst, m =>
    let a := prep.deliver m
    (Identity.cong (dst.decode [] a.2)
      (View.routeDirect w src.view dst.armView a.1.2)).trans
      (dst.decodeEntry [] a.2 (w.direct a.1.2))
  | x :: xs, w, dst, m =>
    let a := prep.deliver m
    let z := dst.decode (D := (src.view.send I).frontier.defs a.1.1) (x :: xs) a.2
    let h : (d : Elem a.1.1 Q ⊕ Elem a.1.1 (x :: xs)) →
        z (Sum.map (fun j => Sum.inr (View.entry Q dst.armView j)) id d) ≡
          some (Sum.elim (fun j => Sum.inl ⟨⟨_, j⟩, a.2⟩)
            (fun j => Sum.inr ⟨⟨_, j⟩, a.2⟩) d) :=
      fun d => match d with
        | .inl j => dst.decodeEntry (x :: xs) a.2 j
        | .inr _ => .refl
    (Identity.cong z (View.routeOpen w src.view dst.armView a.1.2)).trans (h (w.left a.1.2))

/-- Transfer at the projected cut agrees with the operational route on
both the occurrence and the complete typed row, even on an escape. -/
def Code.routeView (split : PRSA.Sep i j k) (src : Producer L i Γ P A) (prep : Wire P I)
    (w : Comp (need I) (offer Q) K) (dst : Consumer L j Q Z B)
    (link : Link prep w A B S) (m : Message V P) :
    let a := prep.deliver m
    let v := (Code.cut split src prep w dst link).view
    dst.decode K.imports a.2 (v.tree.route _ (.inl (.inl (src.view.jump I a.1.2)))) ≡
      some (Transfer.route prep w m) :=
  routePrepared src prep w dst m

/-- Public entry bypasses the producer. Its original fields arrive at the
clause exposed by the very same binding. -/
def Code.enterView (split : PRSA.Sep i j k) (src : Producer L i Γ P A) (prep : Wire P I)
    (w : Comp (need I) (offer Q) K) (dst : Consumer L j Q Z B)
    (link : Link prep w A B S) (m : Message V K.exports) :
    let v := (Code.cut split src prep w dst link).view
    dst.decode K.imports m.2 (v.tree.route _ (.inr m.1.2)) ≡
      some (Output.done (Transfer.enter w m) K.imports) :=
  (Identity.cong (dst.decode K.imports m.2)
    (View.routeExport w src.view dst.armView m.1.2)).trans
    (dst.decodeEntry K.imports m.2 (Transfer.enter w m).1.2)

end Sonatina.Sequent
