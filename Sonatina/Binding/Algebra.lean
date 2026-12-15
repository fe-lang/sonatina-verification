import Sonatina.Binding.Reassociate
import Sonatina.Binding.Wiring

/-!
# Separation of co-contextual interfaces

The unit is the closed interface. Equivalence permits independent typed
permutations of exports and imports. Associativity projects the certified
rotation, so a client can also recover the comparison on open wires.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {A B C : List S} {k : Bool}

def Split.flip : {k : Bool} → {A B C : List S} → Split k A B C → Split k B A C
  | _, _, _, _, .nil => .nil
  | _, _, _, _, .left w => .right w.flip
  | _, _, _, _, .right w => .left w.flip
  | _, _, _, _, .both w => .both w.flip

def BagSplit.flip (w : BagSplit k A B C) : BagSplit k B A C :=
  ⟨w.permR, w.permL, w.permOut, w.parts.flip⟩

def BagSplit.survivor (w : BagSplit k A B C) (v : Vacant A) : Elem.Same B C :=
  w.onlyRight v (fun _ => Elem.Same B C) (fun _ _ b c => b.symm.trans c)

namespace Interface

variable {L R K L' R' K' : Interface S}

structure Same (L R : Interface S) where
  exports : Elem.Same L.exports R.exports
  imports : Elem.Same L.imports R.imports

def emptyLeft (R : Interface S) : Comp closed R R :=
  ⟨.unbound _, ⟨.ordered .nil, .ordered (.allLeft true _)⟩,
    .ordered (.allRight false _), .ordered (.allRight true _)⟩

def emptyLeftInv (w : Comp closed R K) : Same R K :=
  let e := w.bindRight.exports.flip.survivor (fun i => (w.bindRight.imports.fromRight i).ofNil)
  let p := w.exports.survivor (fun i => (w.bindLeft.exports.fromLeft i).ofNil)
  let i := w.imports.survivor (fun j => (w.bindRight.imports.fromLeft j).ofNil)
  ⟨e.symm.trans p, w.bindLeft.residual.1.trans i⟩

def rename (l : Same L L') (r : Same R R') (z : Same K K') (w : Comp L R K) :
    Comp L' R' K' :=
  ⟨⟨w.bindLeft.imports.renameOut r.imports, w.bindLeft.exports.renameOut l.exports⟩,
    ⟨w.bindRight.imports.renameOut l.imports, w.bindRight.exports.renameOut r.exports⟩,
    w.exports.renameOut z.exports, w.imports.renameOut z.imports⟩

instance : PRSA (Interface S) where
  Eqv := Same
  eqvRefl _ := ⟨.refl _, .refl _⟩
  eqvSymm h := ⟨h.exports.symm, h.imports.symm⟩
  eqvTrans h j := ⟨h.exports.trans j.exports, h.imports.trans j.imports⟩
  Sep := Comp
  unit := closed
  idLeft := emptyLeft
  idLeftInv := emptyLeftInv
  comm w := ⟨w.bindRight, w.bindLeft, w.exports.flip, w.imports.flip⟩
  assocMid w t := ((w ()).reassociate (t ())).middle
  assocOuter w t := ((w ()).reassociate (t ())).outer
  assocInner w t := ((w ()).reassociate (t ())).inner
  assoc w t :=
    let r := w.reassociate t
    ⟨r.middle, r.outer, r.inner⟩
  resp := rename

/-- The split witnesses used by the logic are exactly the two used in
the certified wiring comparison. -/
def assocPreserves {A B C M Z : Interface S} (w : Comp A B M) (t : Comp M C Z)
    (x : S) (i : Sources A B C Z x) :
    let r := PRSA.assoc (a := A) (b := B) (ab := M) (c := C) (abc := Z) w t
    let d := Boundary.tag A B C Z
    d.before w t x i ≡ d.after r.2.1 r.2.2 x i :=
  (w.reassociate t).same x i

end Interface

end Sonatina.Binding
