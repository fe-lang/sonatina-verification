import Sonatina.Binding.Rotation

/-!
# The boundary of three open fragments

The destinations are the tagged occurrences of leaf exports and root
imports. This order depends only on the boundary. An export of the root
and every original import are sources of the routing.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {A B C M N Z : Interface S} {D : List S}

def Split.append (B : List S) : (A : List S) → Split false A B (A ++ B)
  | [] => .allRight false B
  | _ :: as => .left (append B as)

def BagSplit.append (A B : List S) : BagSplit false A B (A ++ B) :=
  .ordered (.append B A)

abbrev Destinations (A B C Z : Interface S) :=
  (A.exports ++ B.exports) ++ (C.exports ++ Z.imports)

abbrev Sources (A B C Z : Interface S) (x : S) :=
  Elem x A.imports ⊕ Elem x B.imports ⊕ Elem x C.imports ⊕ Elem x Z.exports

structure Boundary (A B C Z : Interface S) (D : List S) where
  a : Embedding A.exports D
  b : Embedding B.exports D
  c : Embedding C.exports D
  z : Embedding Z.imports D
  ab : a.Apart b
  ac : a.Apart c
  az : a.Apart z
  bc : b.Apart c
  bz : b.Apart z
  cz : c.Apart z

def Boundary.tag (A B C Z : Interface S) : Boundary A B C Z (Destinations A B C Z) :=
  let l := BagSplit.append A.exports B.exports
  let r := BagSplit.append C.exports Z.imports
  let w := BagSplit.append (A.exports ++ B.exports) (C.exports ++ Z.imports)
  ⟨l.lEmb.trans w.lEmb, l.rEmb.trans w.lEmb, r.lEmb.trans w.rEmb, r.rEmb.trans w.rEmb,
    Embedding.Apart.under l.exclusive w.lEmb, Embedding.Apart.sub w.exclusive _ _,
    Embedding.Apart.sub w.exclusive _ _, Embedding.Apart.sub w.exclusive _ _,
    Embedding.Apart.sub w.exclusive _ _, Embedding.Apart.under r.exclusive w.rEmb⟩

/-- Label each leaf import and root export and the two ends of the internal cut. -/
structure Assignment (d : Boundary A B C Z D) (w : Comp A B M) (t : Comp M C Z) where
  {ai : Embedding A.imports D}
  {bi : Embedding B.imports D}
  {ci : Embedding C.imports D}
  {ze : Embedding Z.exports D}
  {mid : Labeling M D}
  inner : Aligned w ⟨d.a, ai⟩ ⟨d.b, bi⟩ mid
  outer : Aligned t mid ⟨d.c, ci⟩ ⟨ze, d.z⟩

def Boundary.assign (d : Boundary A B C Z D) (w : Comp A B M) (t : Comp M C Z) :
    Assignment d w t :=
  let me := w.exports.up (w.bindLeft.exports.lEmb.trans d.a)
    (w.bindRight.exports.lEmb.trans d.b) (Embedding.Apart.sub d.ab _ _)
  let mc : me.1.Apart d.c := me.2.apart (f := d.c)
    (fun i j => d.ac (w.bindLeft.exports.fromLeft i) j)
    (fun i j => d.bc (w.bindRight.exports.fromLeft i) j)
  let mz : me.1.Apart d.z := me.2.apart (f := d.z)
    (fun i j => d.az (w.bindLeft.exports.fromLeft i) j)
    (fun i j => d.bz (w.bindRight.exports.fromLeft i) j)
  let mi := t.bindRight.imports.up (t.imports.lEmb.trans d.z)
    (t.bindRight.exports.rEmb.trans d.c) (Embedding.Apart.sub (Embedding.Apart.flip d.cz) _ _)
  let ma : mi.1.Apart d.a := mi.2.apart (f := d.a)
    (fun i j => (Embedding.Apart.flip d.az) (t.imports.fromLeft i) j)
    (fun i j => (Embedding.Apart.flip d.ac) (t.bindRight.exports.fromRight i) j)
  let mb : mi.1.Apart d.b := mi.2.apart (f := d.b)
    (fun i j => (Embedding.Apart.flip d.bz) (t.imports.fromLeft i) j)
    (fun i j => (Embedding.Apart.flip d.bc) (t.bindRight.exports.fromRight i) j)
  let l := w.addresses d.a d.b mi.1 d.ab (Embedding.Apart.flip ma) (Embedding.Apart.flip mb)
  let r := t.addresses me.1 d.c d.z mc mz d.cz
  ⟨l.2.2.2, r.2.2.2⟩

structure Rotation {d : Boundary A B C Z D} {w : Comp A B M} {t : Comp M C Z}
    (s : Assignment d w t) where
  {middle : Interface S}
  outer : Comp A middle Z
  inner : Comp B C middle
  {mid : Labeling middle D}
  atOuter : Aligned outer ⟨d.a, s.ai⟩ mid ⟨s.ze, d.z⟩
  atInner : Aligned inner ⟨d.b, s.bi⟩ ⟨d.c, s.ci⟩ mid

def Assignment.rotate {d : Boundary A B C Z D} {w : Comp A B M} {t : Comp M C Z}
    (s : Assignment d w t) : Rotation s :=
  let u := s.inner.diagram.rotate s.outer.diagram
    (Embedding.Apart.regions d.bc) (Embedding.Apart.regions (Embedding.Apart.flip d.az))
  let n := u.1.enumerate
  let l : Labeling A D := ⟨d.a, s.ai⟩
  let b : Labeling B D := ⟨d.b, s.bi⟩
  let c : Labeling C D := ⟨d.c, s.ci⟩
  let z : Labeling Z D := ⟨s.ze, d.z⟩
  let p := u.2.1.realize l.layout n.2 z.layout
  let q := u.2.2.realize b.layout c.layout n.2
  ⟨p.1, q.1, p.2, q.2⟩

end Sonatina.Binding
