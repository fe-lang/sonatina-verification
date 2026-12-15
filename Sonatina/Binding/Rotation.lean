import Sonatina.Binding.Realize

/-!
# Reassociating the twelve separations

The contexts of each diagram are regions of the same typed destination
list. A bound context occurs in two premises with opposite separation
relations. See Rouvoet, Correct by Construction Language Implementations,
TU Delft, 2021, §5.5, Figures 5.11–5.14.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {D : List S}

structure Ports (D : List S) where
  out : Region D
  inp : Region D

structure Diagram (a b z : Ports D) where
  {el : Region D}
  {er : Region D}
  {il : Region D}
  {ir : Region D}
  {ab : Region D}
  {ba : Region D}
  offerL : Merge true el ab a.out
  offerR : Merge true er ba b.out
  needL : Merge false il ba a.inp
  needR : Merge false ir ab b.inp
  exports : Merge false el er z.out
  imports : Merge true il ir z.inp

namespace Diagram

variable {a b c m z : Ports D}

/-- The two inverse crosses put B and C exports side by side, and put
the open imports beside those bound by A. The tags of the destinations
justify precisely these two disjointness conditions. -/
def rotate (w : Diagram a b m) (t : Diagram m c z)
    (bc : {x : S} → {i : Elem x D} → b.out.has i → c.out.has i → Empty)
    (za : {x : S} → {i : Elem x D} → z.inp.has i → a.out.has i → Empty) :
    (n : Ports D) × Diagram a n z × Diagram b c n :=
  -- Figure 5.12. Cut the shared exports and the contracted imports.
  let e := t.offerL.cross w.exports
  let i := w.imports.cross t.needL
  -- Figure 5.13. Move a bound context to the opposite diagram at C.
  let ae := e.colC.assoc w.offerL
  let ai := i.rowA.assoc w.needL
  let be := e.colD.swap.assoc w.offerR
  let bi := i.rowB.swap.assoc w.needR
  let ce := i.colD.swap.assoc t.offerR.swap
  let ci := e.rowB.swap.assoc t.needR.swap
  let ze := e.rowA.assoc t.exports
  let zi := i.colC.assoc t.imports
  -- Figure 5.14. Exchange the new bound contexts at A and close both grids.
  let out := (Merge.Grid.mk ze.2 ai.2.swap be.2 ce.2.swap).join
    (fun p q => bc (be.1.right p) (ce.1.right q))
  let inp := (Merge.Grid.mk bi.2 ci.2.swap zi.2 ae.2.swap).join
    (fun p q => za (zi.1.right p) (ae.1.right q))
  ⟨⟨_, _⟩,
    ⟨ae.1, out.1, ai.1, inp.2, ze.1, zi.1⟩,
    ⟨be.1.swap, ce.1.swap, bi.1.swap, ci.1.swap, out.2, inp.1⟩⟩

end Diagram

/-- Destination assignments to the two polarities of a concrete interface. -/
structure Labeling (K : Interface S) (D : List S) where
  out : Embedding K.exports D
  inp : Embedding K.imports D

variable {L R K : Interface S}

def Labeling.ports (z : Labeling K D) : Ports D := ⟨z.out.region, z.inp.region⟩

/-- Each of the six premises agrees on the destination of each occurrence. -/
structure Aligned (w : Comp L R K) (l : Labeling L D) (r : Labeling R D)
    (z : Labeling K D) where
  {el : Embedding w.el D}
  {er : Embedding w.er D}
  {il : Embedding w.il D}
  {ir : Embedding w.ir D}
  {ab : Embedding w.bindLeft.bound D}
  {ba : Embedding w.bindRight.bound D}
  offerL : Respects w.bindLeft.exports el ab l.out
  offerR : Respects w.bindRight.exports er ba r.out
  needL : Respects w.bindRight.imports il ba l.inp
  needR : Respects w.bindLeft.imports ir ab r.inp
  exports : Respects w.exports el er z.out
  imports : Respects w.imports il ir z.inp

def Aligned.diagram {w : Comp L R K} {l : Labeling L D} {r : Labeling R D} {z : Labeling K D}
    (h : Aligned w l r z) : Diagram l.ports r.ports z.ports :=
  ⟨h.offerL.merge, h.offerR.merge, h.needL.merge, h.needR.merge, h.exports.merge, h.imports.merge⟩

structure Layout (p : Ports D) (K : Interface S) where
  out : Represents p.out K.exports
  inp : Represents p.inp K.imports

def Layout.labels {p : Ports D} (a : Layout p K) : Labeling K D := ⟨a.out.emb, a.inp.emb⟩

def Labeling.layout (a : Labeling K D) : Layout a.ports K := ⟨a.out.rep, a.inp.rep⟩

def Ports.enumerate (p : Ports D) : (K : Interface S) × Layout p K :=
  let e := p.out.enumerate
  let i := p.inp.enumerate
  ⟨⟨e.1, i.1⟩, e.2, i.2⟩

def Diagram.realize {a b c : Ports D} (w : Diagram a b c)
    (l : Layout a L) (r : Layout b R) (z : Layout c K) :
    (s : Comp L R K) × Aligned s l.labels r.labels z.labels :=
  let el := w.el.enumerate
  let er := w.er.enumerate
  let il := w.il.enumerate
  let ir := w.ir.enumerate
  let ab := w.ab.enumerate
  let ba := w.ba.enumerate
  let ol := w.offerL.realize el.2 ab.2 l.out
  let orr := w.offerR.realize er.2 ba.2 r.out
  let nl := w.needL.realize il.2 ba.2 l.inp
  let nr := w.needR.realize ir.2 ab.2 r.inp
  let e := w.exports.realize el.2 er.2 z.out
  let i := w.imports.realize il.2 ir.2 z.inp
  ⟨⟨⟨nr.1, ol.1⟩, ⟨nl.1, orr.1⟩, e.1, i.1⟩, ol.2, orr.2, nl.2, nr.2, e.2, i.2⟩

/-- Disjointness of both parts suffices for the whole. -/
def Respects.apart {A B C F : List S} {k : Bool} {w : BagSplit k A B C}
    {l : Embedding A D} {r : Embedding B D} {z : Embedding C D} {f : Embedding F D}
    (h : Respects w l r z) (left : l.Apart f) (right : r.Apart f) : z.Apart f :=
  fun i j eq =>
    match w.covers i with
    | .inl p => left p.1 j ((h.left p.1).symm.trans ((Identity.cong z.put p.2).trans eq))
    | .inr p => right p.1 j ((h.right p.1).symm.trans ((Identity.cong z.put p.2).trans eq))

def Embedding.Apart.under {A B C : List S} {l : Embedding A C} {r : Embedding B C}
    (h : l.Apart r) (e : Embedding C D) : (l.trans e).Apart (r.trans e) :=
  fun i j eq => h i j (e.mono eq)

namespace Comp

variable (w : Comp L R K)

/-- The three disjoint merges compute the outer exports and the two
incoming jump environments. Their dependencies are acyclic. -/
def addresses (a : Embedding L.exports D) (b : Embedding R.exports D)
    (z : Embedding K.imports D) (ab : a.Apart b) (az : a.Apart z) (bz : b.Apart z) :
    (l : Embedding L.imports D) × (r : Embedding R.imports D) ×
    (e : Embedding K.exports D) × Aligned w ⟨a,l⟩ ⟨b,r⟩ ⟨e,z⟩ :=
  let l := w.bindRight.imports.up (w.imports.lEmb.trans z)
    (w.bindRight.exports.rEmb.trans b) (Embedding.Apart.sub bz.flip _ _)
  let r := w.bindLeft.imports.up (w.imports.rEmb.trans z)
    (w.bindLeft.exports.rEmb.trans a) (Embedding.Apart.sub az.flip _ _)
  let e := w.exports.up (w.bindLeft.exports.lEmb.trans a)
    (w.bindRight.exports.lEmb.trans b) (ab.sub _ _)
  ⟨l.1, r.1, e.1, .down _ _, .down _ _, l.2, r.2, e.2, .down _ _⟩

end Comp

end Sonatina.Binding
