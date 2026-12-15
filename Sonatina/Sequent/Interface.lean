import Sonatina.Binding.Contraction

/-!
# Finite sums of typed argument rows

A port is an occurrence, so two alternatives can have identical fields.
Substitutions select ordinary values. Exclusive resources are accounted for
separately in the sequent judgment.
-/

set_option autoImplicit false
set_option genInjectivity false

universe t v a b c d

namespace Sonatina.Sequent

open Prelude
open scoped Prelude

abbrev Ports (Ty : Type t) := List (List Ty)

variable {Ty : Type t}

abbrev Tag (P : Ports Ty) := (row : List Ty) × Elem row P
abbrev Message (V : Ty → Type v) (P : Ports Ty) := (i : Tag P) × All V i.1
abbrev Sub (Γ Δ : List Ty) := All (fun t => Elem t Γ) Δ

/-- One typed destination and a simultaneous substitution for its fields. -/
structure Target (Γ : List Ty) (Q : Ports Ty) where
  tag : Tag Q
  args : Sub Γ tag.1

variable {Γ : List Ty} {P Q : Ports Ty} {V : Ty → Type v}

def Target.send (d : Target Γ Q) (x : All V Γ) : Message V Q :=
  ⟨d.tag, x.select d.args⟩

/-- A finite table, with one entry per source occurrence. -/
structure Wire (P Q : Ports Ty) where
  table : All (fun Γ => Target Γ Q) P

namespace Wire

def atTag (w : Wire P Q) (i : Tag P) : Target i.1 Q := w.table.lookup i.2

def deliver (w : Wire P Q) (x : Message V P) : Message V Q :=
  (w.atTag x.1).send x.2

def straight (P : Ports Ty) : Wire P P :=
  ⟨All.tabulate P fun Γ i => ⟨⟨Γ, i⟩, All.tabulate Γ fun _ j => j⟩⟩

def straightDelivers (x : Message V P) : (straight P).deliver x ≡ x :=
  (Identity.cong (fun dst : Target x.1.1 P => dst.send x.2)
    (All.lookupTabulate (fun Γ i => Target.mk ⟨Γ, i⟩ (All.tabulate Γ fun _ j => j)) x.1.2)).trans
    (Identity.cong (fun row => Sigma.mk (β := fun i : Tag P => All V i.1) x.1 row)
      (All.selectTabulate x.2 x.2 (fun _ j => j) (fun _ _ => .refl)))

/-- Forget the sorts of the slots for the ordinary (one-variable) polynomial. -/
abbrev poly (P : Ports Ty) : Container where
  Shape := Tag P
  Pos i := (t : Ty) × Elem t i.1

def hom (w : Wire P Q) : Container.Hom (poly P) (poly Q) where
  shape i := (w.atTag i).tag
  position i j := ⟨j.1, (w.atTag i).args.lookup j.2⟩

/-- A common carrier of tagged values permits comparison even for heterogeneous rows. -/
def flatten (x : Message V P) : (poly P).Ext ((t : Ty) × V t) :=
  ⟨x.1, fun j => ⟨j.1, x.2.lookup j.2⟩⟩

/-- Interpreting the polynomial map supplies the same value in every destination slot
as executing the table. Control agrees by construction. -/
def agrees (w : Wire P Q) (x : Message V P) (j : (poly Q).Pos (w.hom.shape x.1)) :
    (flatten (w.deliver x)).2 j ≡ (w.hom.apply (flatten x)).2 j :=
  Identity.cong (fun v : V j.1 => Sigma.mk (β := V) j.1 v)
    (All.lookupMap (fun _ k => x.2.lookup k) (w.atTag x.1).args j.2)

/-- Total part of the Int wiring for a cut of boxes (X,P) and (Q,Z) inside
(X,Z). The three summands route entry, handoff and exit, respectively. -/
def diagram (w : Wire P Q) (X : Container.{a,b}) (Z : Container.{c,d}) :
    Container.Hom (X.sum ((poly P).sum Z)) (Z.sum (X.sum (poly Q))) where
  shape
    | .inl x => .inr (.inl x)
    | .inr (.inl m) => .inr (.inr (w.hom.shape m))
    | .inr (.inr z) => .inl z
  position
    | .inl _, j => ⟨j.down.down⟩
    | .inr (.inl m), j => ⟨⟨w.hom.position m j.down.down⟩⟩
    | .inr (.inr _), j => ⟨⟨j.down⟩⟩

/-- The handoff in the diagram agrees on the destination and all its fields. -/
def handoff (w : Wire P Q) (X : Container.{a,b}) (Z : Container.{c,d}) (x : Message V P) :
    Container.Ext.Agreement (Z.sum (X.sum (poly Q)))
      (Container.sumIn (.inr (Container.sumIn (.inr (flatten (w.deliver x))))))
      ((w.diagram X Z).apply (Container.sumIn (.inr (Container.sumIn (.inl (flatten x)))))) :=
  ⟨.refl, fun j => w.agrees x j.down.down⟩

end Wire
end Sonatina.Sequent

/-!
## Typed transfers at a sequent cut

The preparation table chooses an import and computes its fields. The
interface split determines whether the import reaches an entry or escapes.
A public entry bypasses preparation and starts at its designated clause.
-/

namespace Sonatina.Sequent

open Prelude Sonatina.Binding
open scoped Prelude

variable {Ty : Type t} {V : Ty → Type v} {P I Q Z E J : Ports Ty}

/-- Results of a transfer with outstanding imports J. A closed transfer
has exactly the ordinary result protocol. -/
def Output (V : Ty → Type v) (Z : Ports Ty) : Ports Ty → Type (max t v)
  | [] => Message V Z
  | j :: js => Message V Z ⊕ Message V (j :: js)

namespace Output

def done (z : Message V Z) : (J : Ports Ty) → Output V Z J
  | [] => z
  | _ :: _ => .inl z

def escape : {J : Ports Ty} → Message V J → Output V Z J
  | [], m => m.1.2.ofNil
  | _ :: _, m => .inr m

end Output

/-- A cut with ordinary input Γ and ordinary return Z has a distinct label
interface. Those labels have the same signatures as the prepared rows. -/
abbrev Labels (Ty : Type t) := Interface (List Ty)

namespace Transfer

def target (prep : Wire P I) (w : Comp (need I) (offer Q) (offer E))
    (i : Tag P) : Target i.1 Q :=
  let a := prep.atTag i
  ⟨⟨a.tag.1, w.direct a.tag.2⟩, a.args⟩

def deliver (prep : Wire P I) (w : Comp (need I) (offer Q) (offer E))
    (m : Message V P) : Message V Q :=
  (target prep w m.1).send m.2

def route (prep : Wire P I) : {J : Ports Ty} →
    Comp (need I) (offer Q) ⟨E, J⟩ → Message V P → Output V Q J
  | [], w, m => deliver prep w m
  | _ :: _, w, m =>
    let a := prep.deliver m
    Sum.elim (fun i => .inl ⟨⟨_, i⟩, a.2⟩) (fun i => .inr ⟨⟨_, i⟩, a.2⟩)
      (w.left a.1.2)

def enter (w : Comp (need I) (offer Q) ⟨E, J⟩) (m : Message V E) : Message V Q :=
  ⟨⟨_, Sum.elim Elem.ofNil id (w.expose m.1.2)⟩, m.2⟩

/-- A closed cut induces an ordinary polynomial wire. -/
def wire (prep : Wire P I) (w : Comp (need I) (offer Q) (offer E)) : Wire P Q :=
  ⟨All.tabulate P fun row i => target prep w ⟨row, i⟩⟩

def wireDelivers (prep : Wire P I) (w : Comp (need I) (offer Q) (offer E))
    (m : Message V P) : (wire prep w).deliver m ≡ deliver prep w m :=
  Identity.cong (fun a : Target m.1.1 Q => a.send m.2)
    (All.lookupTabulate (P := fun row => Target row Q) (fun row i => target prep w ⟨row, i⟩) m.1.2)

end Transfer
end Sonatina.Sequent
