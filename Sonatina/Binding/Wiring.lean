import Sonatina.Binding.Boundary
import Sonatina.Binding.Dispatch

/-!
# The comparison carried by an open reassociation

Follow the original Comp functions in each tree. Sources include public
entries. Targets include jumps that leave the composite. The common
destination list retains the identity of every leaf binder.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {D : List S} {x : S} {A B C M N Z : Interface S}

def Respects.follow {L R K : List S} {w : BagSplit false L R K}
    {a : Embedding L D} {b : Embedding R D} {z : Embedding K D}
    (h : Respects w a b z) (f : Elem x L ⊕ Elem x R → Elem x D)
    (p : (i : Elem x L) → f (.inl i) ≡ a.put i)
    (q : (j : Elem x R) → f (.inr j) ≡ b.put j) (i : Elem x K) :
    f (w.classify i) ≡ z.put i :=
  match w.covers i with
  | .inl v =>
    (Identity.cong f ((Identity.cong w.classify v.2.symm).trans (w.classL v.1))).trans
      ((p v.1).trans ((h.left v.1).symm.trans (Identity.cong z.put v.2)))
  | .inr v =>
    (Identity.cong f ((Identity.cong w.classify v.2.symm).trans (w.classR v.1))).trans
      ((q v.1).trans ((h.right v.1).symm.trans (Identity.cong z.put v.2)))

namespace Aligned

variable {w : Comp A B Z} {a : Labeling A D} {b : Labeling B D} {z : Labeling Z D}
  (h : Aligned w a b z)

def left {f : Elem x B.exports → Elem x D} {g : Elem x Z.imports → Elem x D}
    (p : (i : Elem x B.exports) → f i ≡ b.out.put i)
    (q : (j : Elem x Z.imports) → g j ≡ z.inp.put j) (i : Elem x A.imports) :
    Sum.elim f g (w.left i) ≡ a.inp.put i :=
  h.needL.follow
    (fun v => Sum.elim f g (Sum.map id w.imports.fromLeft
      (Sum.elim Sum.inr (fun j => .inl (w.bindRight.exports.fromRight j)) v)))
    (fun j => (q _).trans (h.imports.left j))
    (fun j => (p _).trans (h.offerR.right j)) i

def right {f : Elem x A.exports → Elem x D} {g : Elem x Z.imports → Elem x D}
    (p : (i : Elem x A.exports) → f i ≡ a.out.put i)
    (q : (j : Elem x Z.imports) → g j ≡ z.inp.put j) (i : Elem x B.imports) :
    Sum.elim f g (w.right i) ≡ b.inp.put i :=
  h.needR.follow
    (fun v => Sum.elim f g (Sum.map id w.imports.fromRight
      (Sum.elim Sum.inr (fun j => .inl (w.bindLeft.exports.fromRight j)) v)))
    (fun j => (q _).trans (h.imports.right j))
    (fun j => (p _).trans (h.offerL.right j)) i

def expose {f : Elem x A.exports → Elem x D} {g : Elem x B.exports → Elem x D}
    (p : (i : Elem x A.exports) → f i ≡ a.out.put i)
    (q : (j : Elem x B.exports) → g j ≡ b.out.put j) (i : Elem x Z.exports) :
    Sum.elim f g (w.expose i) ≡ z.out.put i :=
  h.exports.follow
    (fun v => Sum.elim f g
      (Sum.map w.bindLeft.exports.fromLeft w.bindRight.exports.fromLeft v))
    (fun j => (p _).trans (h.offerL.left j))
    (fun j => (q _).trans (h.offerR.left j)) i

end Aligned

namespace Boundary

variable (d : Boundary A B C Z D)

def before (w : Comp A B M) (t : Comp M C Z) (x : S) :
    Sources A B C Z x → Elem x D
  | .inl i => Sum.elim d.b.put (fun j => Sum.elim d.c.put d.z.put (t.left j)) (w.left i)
  | .inr (.inl i) => Sum.elim d.a.put (fun j => Sum.elim d.c.put d.z.put (t.left j)) (w.right i)
  | .inr (.inr (.inl i)) =>
    Sum.elim (fun j => Sum.elim d.a.put d.b.put (w.expose j)) d.z.put (t.right i)
  | .inr (.inr (.inr i)) =>
    Sum.elim (fun j => Sum.elim d.a.put d.b.put (w.expose j)) d.c.put (t.expose i)

def after (p : Comp A N Z) (q : Comp B C N) (x : S) :
    Sources A B C Z x → Elem x D
  | .inl i => Sum.elim (fun j => Sum.elim d.b.put d.c.put (q.expose j)) d.z.put (p.left i)
  | .inr (.inl i) => Sum.elim d.c.put (fun j => Sum.elim d.a.put d.z.put (p.right j)) (q.left i)
  | .inr (.inr (.inl i)) =>
    Sum.elim d.b.put (fun j => Sum.elim d.a.put d.z.put (p.right j)) (q.right i)
  | .inr (.inr (.inr i)) =>
    Sum.elim d.a.put (fun j => Sum.elim d.b.put d.c.put (q.expose j)) (p.expose i)

end Boundary

variable {w : Comp A B M} {t : Comp M C Z}

def Rotation.preserves {d : Boundary A B C Z D} {s : Assignment d w t} (r : Rotation s)
    (x : S) (i : Sources A B C Z x) : d.before w t x i ≡ d.after r.outer r.inner x i :=
  let ex := s.inner.expose (x := x) (f := d.a.put) (g := d.b.put)
    (fun _ => .refl) (fun _ => .refl)
  let im := s.outer.left (x := x) (f := d.c.put) (g := d.z.put)
    (fun _ => .refl) (fun _ => .refl)
  let ex' := r.atInner.expose (x := x) (f := d.b.put) (g := d.c.put)
    (fun _ => .refl) (fun _ => .refl)
  let im' := r.atOuter.right (x := x) (f := d.a.put) (g := d.z.put)
    (fun _ => .refl) (fun _ => .refl)
  match i with
  | .inl j => (s.inner.left (fun _ => .refl) im j).trans
      (r.atOuter.left ex' (fun _ => .refl) j).symm
  | .inr (.inl j) => (s.inner.right (fun _ => .refl) im j).trans
      (r.atInner.left (fun _ => .refl) im' j).symm
  | .inr (.inr (.inl j)) => (s.outer.right ex (fun _ => .refl) j).trans
      (r.atInner.right (fun _ => .refl) im' j).symm
  | .inr (.inr (.inr j)) => (s.outer.expose ex (fun _ => .refl) j).trans
      (r.atOuter.expose (fun _ => .refl) ex' j).symm

/-- A compiler rewrite with its certificate at every source of the open wiring. -/
structure Reassociated (w : Comp A B M) (t : Comp M C Z) where
  middle : Interface S
  outer : Comp A middle Z
  inner : Comp B C middle
  same : (x : S) → (i : Sources A B C Z x) →
    (Boundary.tag A B C Z).before w t x i ≡ (Boundary.tag A B C Z).after outer inner x i

def Comp.reassociate (w : Comp A B M) (t : Comp M C Z) : Reassociated w t :=
  let s := (Boundary.tag A B C Z).assign w t
  let r := s.rotate
  ⟨r.middle, r.outer, r.inner, r.preserves⟩

namespace Reassociated

open PRSA PRSA.Poly

variable (r : Reassociated w t)

def address {Addr : S → Type v}
    (env : (x : S) → Elem x (Destinations A B C Z) → Addr x) (x : S)
    (i : Sources A B C Z x) :
    env x ((Boundary.tag A B C Z).before w t x i) ≡
      env x ((Boundary.tag A B C Z).after r.outer r.inner x i) :=
  Identity.cong (env x) (r.same x i)

variable {R : Type v} [PRSA R] (P : Protocol R S)

def square :
    Lens.Square (P.wire ((Boundary.tag A B C Z).before w t))
      (P.wire ((Boundary.tag A B C Z).after r.outer r.inner)) (.id _) (.id _) :=
  P.agrees _ _ r.same

def above (U : (P.ports (Sources A B C Z)).Spec) :
    let f := (Boundary.tag A B C Z).before w t
    let g := (Boundary.tag A B C Z).after r.outer r.inner
    Lens.Lift.Above (l := P.wire f) (m := P.wire g) (r.square P)
      (P.admit f f U (fun _ _ => .refl)) (P.admit f g U r.same) :=
  P.above _ _ U r.same

/-- Keep arbitrary caller and provider specifications fixed. Carry an
existing verification across the square and certify the resulting lift. -/
def transport {U : (P.ports (Sources A B C Z)).Spec}
    {V : (P.ports (fun x => Elem x (Destinations A B C Z))).Spec}
    (l : (P.wire ((Boundary.tag A B C Z).before w t)).Lift U V) :
    (m : (P.wire ((Boundary.tag A B C Z).after r.outer r.inner)).Lift U V) ×
      Lens.Lift.Above (r.square P) l m :=
  ⟨Lens.Lift.move (r.square P) l, Lens.Lift.aboveMove (r.square P) l⟩

end Reassociated

end Sonatina.Binding
