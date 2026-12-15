import Sonatina.Binding.Algebra

/-!
# Binding syntax and interpretation

A frontier numbers the jumps and binders of the leaves. The interface
numbers the ports still visible outside. A partition records where each
leaf occurrence lives, independently of the binding at its parent.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u b v

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {L R K : Interface S} {x : S}

/-- The external numbering of all the leaf occurrences, including hidden ones. -/
structure Frontier (S : Type u) where
  uses : S → Type u
  defs : S → Type u

def Frontier.single (k : Interface S) : Frontier S :=
  ⟨fun x => Elem x k.imports, fun x => Elem x k.exports⟩

def Frontier.pair (a b : Frontier S) : Frontier S :=
  ⟨fun x => a.uses x ⊕ b.uses x, fun x => a.defs x ⊕ b.defs x⟩

structure Partition (a b total : Frontier S) where
  uses : (x : S) → Iso (total.uses x) (a.uses x ⊕ b.uses x)
  defs : (x : S) → Iso (total.defs x) (a.defs x ⊕ b.defs x)

variable {F G H J T : Frontier S}

namespace Partition

def pair (a b : Frontier S) : Partition a b (a.pair b) :=
  ⟨fun _ => .refl _, fun _ => .refl _⟩

def pivot {A B C M Z : Type u} (l : Iso M (A ⊕ B)) (r : Iso Z (M ⊕ C)) :
    Iso Z (A ⊕ B ⊕ C) :=
  let unpack : M ⊕ C → A ⊕ B ⊕ C :=
    Sum.elim (fun i => Sum.map id Sum.inl (l.to i)) (fun i => .inr (.inr i))
  let pack : A ⊕ B ⊕ C → M ⊕ C :=
    Sum.elim (fun i => .inl (l.inv (.inl i)))
      (Sum.elim (fun i => .inl (l.inv (.inr i))) Sum.inr)
  let round : (i : A ⊕ B) → pack (Sum.map id Sum.inl i) ≡
      Sum.inl (l.inv i) :=
    fun i => match i with | .inl _ => .refl | .inr _ => .refl
  r.trans {
    to := unpack
    inv := pack
    invTo := fun i => match i with
      | .inl j => (round (l.to j)).trans (Identity.cong Sum.inl (l.invTo j))
      | .inr _ => .refl
    toInv := fun i => match i with
      | .inl j => Identity.cong (Sum.map id Sum.inl) (l.toInv (.inl j))
      | .inr (.inl j) => Identity.cong (Sum.map id Sum.inl) (l.toInv (.inr j))
      | .inr (.inr _) => .refl }

/-- Move the cut while keeping every leaf address at the parent. -/
def rotate (l : Partition F G J) (r : Partition J H T) : Partition F (G.pair H) T :=
  ⟨fun x => pivot (l.uses x) (r.uses x), fun x => pivot (l.defs x) (r.defs x)⟩

end Partition

/-- The body parameter lets clients retain their own intrinsically indexed leaves. -/
inductive Tree (Body : Interface S → Type b) : Frontier S → Interface S → Type (max (u+1) b) where
  | leaf {k} : Body k → Tree Body (.single k) k
  | join {a b t l r k} : Partition a b t → Comp l r k →
      Tree Body a l → Tree Body b r → Tree Body t k

/-- A boundary assignment can be a typed address, an entry obligation or
the destination occurrence itself. -/
structure Wiring (F : Frontier S) (K : Interface S) (x : S) (Y : Type v) where
  enter : (F.defs x → Y) → Elem x K.exports → Y
  jump : (F.defs x → Y) → (Elem x K.imports → Y) → F.uses x → Y

variable {Y : Type v} {Body : Interface S → Type b}

def Wiring.join (p : Partition F G T) (w : Comp L R K)
    (l : Wiring F L x Y) (r : Wiring G R x Y) : Wiring T K x Y where
  enter e i :=
    let a := fun j => e ((p.defs x).inv (.inl j))
    let b := fun j => e ((p.defs x).inv (.inr j))
    Sum.elim (l.enter a) (r.enter b) (w.expose i)
  jump e z i :=
    let a := fun j => e ((p.defs x).inv (.inl j))
    let b := fun j => e ((p.defs x).inv (.inr j))
    Sum.elim
      (l.jump a (fun j => Sum.elim (r.enter b) z (w.left j)))
      (r.jump b (fun j => Sum.elim (l.enter a) z (w.right j))) ((p.uses x).to i)

namespace Tree

def eval (x : S) (Y : Type v) : {F : Frontier S} → {K : Interface S} →
    Tree Body F K → Wiring F K x Y
  | _, _, .leaf _ => ⟨id, fun _ z => z⟩
  | _, _, .join p w l r => .join p w (l.eval x Y) (r.eval x Y)

abbrev Source (F : Frontier S) (K : Interface S) (x : S) :=
  F.uses x ⊕ Elem x K.exports
abbrev Target (F : Frontier S) (K : Interface S) (x : S) :=
  F.defs x ⊕ Elem x K.imports

def route (d : Tree Body F K) (x : S) : Source F K x → Target F K x :=
  let f := d.eval x (Target F K x)
  Sum.elim (f.jump Sum.inl Sum.inr) (f.enter Sum.inl)

/-- Read the original body and the exact occurrence within it. Binder
identity matters even when two leaves have identical port types. -/
def binder (x : S) : {F : Frontier S} → {K : Interface S} →
    Tree Body F K → F.defs x → (k : Interface S) × Body k × Elem x k.exports
  | _, _, .leaf a, i => ⟨_, a, i⟩
  | _, _, .join p _ l r, i => Sum.elim (l.binder x) (r.binder x) ((p.defs x).to i)

def caller (x : S) : {F : Frontier S} → {K : Interface S} →
    Tree Body F K → F.uses x → (k : Interface S) × Body k × Elem x k.imports
  | _, _, .leaf a, i => ⟨_, a, i⟩
  | _, _, .join p _ l r, i => Sum.elim (l.caller x) (r.caller x) ((p.uses x).to i)

/-- Retain even leaves with no incident label ports. Accumulating a suffix
makes reassociation of the enumeration definitional. -/
def leaves : {F : Frontier S} → {K : Interface S} → Tree Body F K →
    List ((k : Interface S) × Body k) → List ((k : Interface S) × Body k)
  | _, _, .leaf a, tail => ⟨_, a⟩ :: tail
  | _, _, .join _ _ l r, tail => l.leaves (r.leaves tail)

end Tree

end Sonatina.Binding
