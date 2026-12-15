import Sonatina.Binding.Congruence
import Sonatina.Binding.Substitute

/-!
# Verified transformations of binding trees

A rotation accepts arbitrary subtrees. The only changes of numbering
are the partitions of the leaf occurrences at the two affected joins.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u b v

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {F G H J T : Frontier S} {A B C M Z : Interface S}
  {Body : Interface S → Type b}

private def Partition.casesRotate {A B C M Z : Type u}
    (l : Iso M (A ⊕ B)) (r : Iso Z (M ⊕ C)) {Y : Type v} {a a' : A → Y} {b b' : B → Y} {c c' : C → Y}
    (ha : Homotopy a a') (hb : Homotopy b b') (hc : Homotopy c c') (i : Z) :
    Sum.elim (fun j => Sum.elim a b (l.to j)) c (r.to i) ≡
      Sum.elim a' (Sum.elim b' c') ((pivot l r).to i) :=
  let step : (j : A ⊕ B) →
      Sum.elim a b j ≡ Sum.elim a' (Sum.elim b' c') (Sum.map id Sum.inl j) :=
    fun j => match j with
      | .inl k => ha k
      | .inr k => hb k
  let both : (j : M ⊕ C) →
      Sum.elim (fun k => Sum.elim a b (l.to k)) c j ≡
        Sum.elim a' (Sum.elim b' c') (Sum.elim
          (fun i => Sum.map id Sum.inl (l.to i)) (fun i => .inr (.inr i)) j) :=
    fun j => match j with
      | .inl k => step (l.to k)
      | .inr k => hc k
  both (r.to i)

namespace Tree

variable {w : Comp A B M} {t : Comp M C Z}

/-- A proposed replacement and its comparison at the binding boundary.
The leaf sequence also covers bodies with no incident labels. -/
structure Rewrite (d : Tree Body F A) where
  term : Tree Body F A
  same : Agrees d term
  bodies : Homotopy d.leaves term.leaves
  binders : (x : S) → Homotopy (d.binder x) (term.binder x)
  callers : (x : S) → Homotopy (d.caller x) (term.caller x)

namespace Rewrite

def keep (d : Tree Body F A) : Rewrite d := ⟨d, .refl d, .refl _, fun _ => .refl _, fun _ => .refl _⟩

def thenDo {d : Tree Body F A} (p : Rewrite d) (q : Rewrite p.term) : Rewrite d :=
  ⟨q.term, p.same.trans q.same, p.bodies.trans q.bodies, fun x => (p.binders x).trans (q.binders x),
    fun x => (p.callers x).trans (q.callers x)⟩

def reverse {d : Tree Body F A} (p : Rewrite d) : Rewrite p.term :=
  ⟨d, p.same.symm, p.bodies.symm, fun x => (p.binders x).symm, fun x => (p.callers x).symm⟩

/-- A uniform rule over all compatible siblings and all actual bindings.
The result refers to the particular parent constructed by that split. -/
def under (l : Partition F G T) (a : Tree Body F A) :
    PRSA.DWand (P := Tree Body F) (Q := fun _ => Tree Body G)
      (fun _ z => Rewrite z.px → Rewrite z.qx → Rewrite (.join l z.sep z.px z.qx)) a :=
  fun w b p q =>
    ⟨.join l w p.term q.term, Agrees.join l w p.same q.same,
      fun tail => (p.bodies (b.leaves tail)).trans (Identity.cong p.term.leaves (q.bodies tail)),
      fun x i => Wiring.casesSame (p.binders x) (q.binders x) ((l.defs x).to i),
      fun x i => Wiring.casesSame (p.callers x) (q.callers x) ((l.uses x).to i)⟩

def rotate (l : Partition F G J) (r : Partition J H T) (s : Reassociated w t)
    (a : Tree Body F A) (b : Tree Body G B) (c : Tree Body H C) :
    Rewrite (.join r t (.join l w a b) c) :=
  let d := join (l.rotate r) s.outer a (.join (.pair _ _) s.inner b c)
  ⟨d, fun x Y =>
    let aa := fun (e : T.defs x → Y) j => e ((r.defs x).inv (.inl ((l.defs x).inv (.inl j))))
    let bb := fun (e : T.defs x → Y) j => e ((r.defs x).inv (.inl ((l.defs x).inv (.inr j))))
    let cc := fun (e : T.defs x → Y) j => e ((r.defs x).inv (.inr j))
    let u := fun e => (a.eval x Y).enter (aa e)
    let v := fun e => (b.eval x Y).enter (bb e)
    let h := fun e => (c.eval x Y).enter (cc e)
    let paths := fun e z => s.substitute x (u e) (v e) (h e) z
    { enter := fun {e _} eq i =>
        let z := fun _ : Elem x Z.imports => (d.eval x Y).enter e i
        (paths e z (.inr (.inr (.inr i)))).trans ((d.stable x Y).enter eq i)
      jump := fun {e _ z _} eq ez i =>
        let p := paths e z
        let throughA := (a.stable x Y).jump (.refl (aa e)) (fun j => p (.inl j))
        let throughB := (b.stable x Y).jump (.refl (bb e)) (fun j => p (.inr (.inl j)))
        let throughC := (c.stable x Y).jump (.refl (cc e)) (fun j => p (.inr (.inr (.inl j))))
        (Partition.casesRotate (l.uses x) (r.uses x) throughA throughB throughC i).trans
          ((d.stable x Y).jump eq ez i) },
   fun _ => .refl,
   fun x => Partition.casesRotate (l.defs x) (r.defs x)
     (.refl (a.binder x)) (.refl (b.binder x)) (.refl (c.binder x)),
   fun x => Partition.casesRotate (l.uses x) (r.uses x)
     (.refl (a.caller x)) (.refl (b.caller x)) (.refl (c.caller x))⟩

end Rewrite
end Tree

end Sonatina.Binding
