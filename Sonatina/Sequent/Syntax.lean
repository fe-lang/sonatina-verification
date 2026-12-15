import Sonatina.Sequent.Judgment

/-!
# Intrinsic sequents for finite, positive interactions

A command has an input environment and named ways to leave the command.
Activation exposes those exits to a new consumer. Clauses bind the fields
of one message. The resource index accounts for static requirements.
-/

set_option autoImplicit false
set_option genInjectivity false

universe t v r p q o s d a b

namespace Sonatina.Sequent

open Prelude Prelude.Container Sonatina.Binding
open scoped Prelude

variable {Ty : Type t} {R : Type r} {V : Ty → Type v}
variable [PRSA R]

mutual
  /-- Positive introduction or a command with its exits abstracted. -/
  inductive Producer (L : Language.{t,v,r,p,q,o,s,d,a,b} R V) :
      R → (Γ : List Ty) → (P : Ports Ty) →
      Contract.{p,q,v,max t v} (All V Γ) (Message V P) →
      Type (max t v r (p+1) (q+1) o s d a b) where
    | emit {Γ P} {A : Contract (All V Γ) (Message V P)}
        (tgt : Target Γ P) (ok : Evidence A (tgt.send (V := V))) :
        Producer L PRSA.unit Γ P A
    | activate {i Γ P A} (body : Code L i Γ P closed (closedSpec A)) : Producer L i Γ P A

  /-- A free return continuation or an exhaustive family of clauses.
  The clauses are alternatives and share the same static requirements. -/
  inductive Consumer (L : Language.{t,v,r,p,q,o,s,d,a,b} R V) :
      R → (Q Z : Ports Ty) →
      Contract.{p,q,max t v,max t v} (Message V Q) (Message V Z) →
      Type (max t v r (p+1) (q+1) o s d a b) where
    | ret {Q} {B : Contract (Message V Q) (Message V Q)}
        (ok : Evidence B (id : Message V Q → Message V Q)) :
        Consumer L PRSA.unit Q Q B
    | cases {i Q Z} {B : Contract (Message V Q) (Message V Z)} (arms : (j : Tag Q) →
        Code L i j.1 Z closed (closedSpec (restrict B (fun xs => ⟨j, xs⟩)))) : Consumer L i Q Z B

  /-- A sequent is a predicate on a label interface. Its specification
  covers the ordinary input and every re-exported entry. -/
  inductive Code (L : Language.{t,v,r,p,q,o,s,d,a,b} R V) :
      R → (Γ : List Ty) → (Z : Ports Ty) → (K : Labels Ty) →
      Spec.{t,v,p,q} V Γ Z K →
      Type (max t v r (p+1) (q+1) o s d a b) where
    | op {i Γ Z S} (code : L.Op i Γ Z) (adapt : DepPoly.Map S (closedSpec (L.spec code))) :
        Code L i Γ Z closed S
    | cut {i j k Γ P I Q Z K A B S} (split : PRSA.Sep i j k)
        (src : Producer L i Γ P A) (prep : Wire P I)
        (binding : Comp (need I) (offer Q) K) (dst : Consumer L j Q Z B)
        (link : Link prep binding A B S) : Code L k Γ Z K S
    | seq {i j k Γ Δ P Z L₁ L₂ K A B S} (split : PRSA.Sep i j k)
        (left : Code L i Γ P L₁ A) (args : Args P Δ) (flow : Forward L₁ L₂ K)
        (right : Code L j Δ Z L₂ B) (link : flow.Fits args A B S) : Code L k Γ Z K S
    | subst {i k Γ Δ Z K S T} (split : PRSA.Sep PRSA.unit i k)
        (args : Sub Γ Δ) (body : Code L i Δ Z K T)
        (adapt : DepPoly.Map S (restrict T (Input.select args))) :
        Code L k Γ Z K S
end

/-- The label-closed judgment has only ordinary inputs and returns. -/
abbrev Command (L : Language R V) (i : R) (Γ : List Ty) (Z : Ports Ty)
    (S : Contract (All V Γ) (Message V Z)) := Code L i Γ Z closed (closedSpec S)

variable {L : Language R V}

/-- Use a primitive in producer position by exposing its ordinary exits. -/
def Producer.op {i Γ P : _} (code : L.Op i Γ P) : Producer L i Γ P (L.spec code) :=
  .activate (.op code (.id _))

mutual
  def Producer.exec : {i : R} → {Γ P A : _} → Producer L i Γ P A →
      All V Γ → Free L.Requests (Message V P)
    | _, _, _, _, .emit tgt _, x => .pure (tgt.send x)
    | _, _, _, _, .activate body, x => body.eval (.inl x)

  def Consumer.exec : {i : R} → {Q Z B : _} → Consumer L i Q Z B →
      Message V Q → Free L.Requests (Message V Z)
    | _, _, _, _, .ret _, m => .pure m
    | _, _, _, _, .cases arms, m => (arms m.1).eval (.inl m.2)

  def Code.eval : {i : R} → {Γ Z K S : _} → Code L i Γ Z K S →
      Input V Γ K.exports → Free L.Requests (Output V Z K.imports)
    | _, _, _, _, _, .op code _, x => L.perform code (Input.only x)
    | _, _, _, K, _, .cut _ src prep w dst _, .inl x =>
        (src.exec x).bind fun m =>
          Output.continueWith dst.exec K.imports (Transfer.route prep w m)
    | _, _, _, K, _, .cut _ _ _ w dst _, .inr m =>
        Output.continueWith dst.exec K.imports (Output.done (Transfer.enter w m) K.imports)
    | _, _, _, _, _, .seq _ left args flow right _, x => flow.run args left.eval right.eval x
    | _, _, _, _, _, .subst _ args body _, x => body.eval (Input.select args x)
end

mutual
  def Producer.sound : {i : R} → {Γ P A : _} → (p : Producer L i Γ P A) →
      ImplDep A L.assumes p.exec
    | _, _, _, _, .emit _ ok => fun x a => .pure (ok x a)
    | _, _, _, _, .activate body => fun x h => body.verified (.inl x) h

  def Consumer.sound : {i : R} → {Q Z B : _} → (c : Consumer L i Q Z B) →
      ImplDep B L.assumes c.exec
    | _, _, _, _, .ret ok => fun m a => .pure (ok m a)
    | _, _, _, _, .cases arms => fun m h => (arms m.1).verified (.inl m.2) h

  def Code.verified : {i : R} → {Γ Z K S : _} → (cmd : Code L i Γ Z K S) →
      ImplDep S L.assumes cmd.eval
    | _, _, _, _, _, .op code adapt => fun x h =>
        FreeDep.mapQ (adapt x h).2 _ (L.correct code (Input.only x) (adapt x h).1)
    | _, _, _, K, S, .cut _ src prep w dst link => fun x h => match x with
      | .inl y =>
        (src.sound y (link.start y h)).bind
          (f := fun m => Output.continueWith dst.exec K.imports (Transfer.route prep w m))
          fun m post => Output.justify dst.sound K.imports (S.Post (.inl y) h) _
            (link.resume y h m post)
      | .inr m => Output.justify dst.sound K.imports (S.Post (.inr m) h) _ (link.enter m h)
    | _, _, _, _, _, .seq _ left _ flow right link =>
        flow.sound link left.verified right.verified
    | _, _, _, _, _, .subst _ args body adapt => fun x h =>
        FreeDep.mapQ (adapt x h).2 _ (body.verified (Input.select args x) (adapt x h).1)
end

variable {i : R} {Γ : List Ty} {Zs : Ports Ty} {S : Contract (All V Γ) (Message V Zs)}

def Command.exec (cmd : Command L i Γ Zs S) (x : All V Γ) : Free L.Requests (Message V Zs) :=
  cmd.eval (.inl x)

def Command.sound (cmd : Command L i Γ Zs S) : ImplDep S L.assumes cmd.exec :=
  fun x h => cmd.verified (.inl x) h

variable {j k : R} {P : Ports Ty} {A : Contract (All V Γ) (Message V P)}
  {B : Contract (Message V P) (Message V Zs)}

/-- Matching ports bind in order. The selected occurrence and all its
fields reach the consumer unchanged, even for repeated signatures. -/
def Fits.direct (h : Fits id A B S) :
    Link (.straight P) (.hide (.refl P)) A B (closedSpec S) where
  start := h.start
  resume x a m ok :=
    let t := (Wire.straight P).deliver m
    have same : Transfer.deliver (.straight P) (.hide (.refl P)) m ≡ m :=
      (Identity.cong (fun i => (⟨⟨t.1.1, i⟩, t.2⟩ : Message V P))
        (Comp.hideRoute (.refl P) t.1.2)).trans (Wire.straightDelivers m)
    Identity.transport (Output.Owes B [] (S.Post x a)) same.symm (h.resume x a m ok)
  enter m := m.1.2.ofNil

/-- Cut a producer directly against a consumer of its messages. -/
def Command.connect (split : PRSA.Sep i j k) (src : Producer L i Γ P A)
    (dst : Consumer L j P Zs B) (h : Fits id A B S) : Command L k Γ Zs S :=
  .cut split src (.straight P) (.hide (.refl P)) dst h.direct

end Sonatina.Sequent
