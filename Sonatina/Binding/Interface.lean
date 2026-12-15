import Sonatina.Binding.Split

/-!
# Co-contextual label binding

Rouvoet, Krebbers and Visser, Intrinsically Typed Compilation with Nameless
Labels, POPL 2021, §3.2. Rouvoet, Correct by Construction Language
Implementations, TU Delft, 2021, Fig. 5.10.

A join contains six bag splits. The three route functions read these splits
at a signature, so the signature of the payload cannot change in transit.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u

namespace Sonatina.Binding

open Prelude
open scoped Prelude

structure Interface (S : Type u) where
  exports : List S
  imports : List S

variable {S : Type u} {x : S}

def need (I : List S) : Interface S := ⟨[], I⟩
def offer (E : List S) : Interface S := ⟨E, []⟩
def closed : Interface S := ⟨[], []⟩

/-- Bound imports leave the interface. The matching exports may remain. -/
structure Binds (E I E' I' : List S) where
  {bound : List S}
  imports : BagSplit false I' bound I
  exports : BagSplit true E' bound E

/-- Each side can provide binders to the other. Survivor contexts are local
to this witness. -/
structure Comp (L R K : Interface S) where
  {el : List S}
  {il : List S}
  {er : List S}
  {ir : List S}
  bindLeft : Binds L.exports R.imports el ir
  bindRight : Binds R.exports L.imports er il
  exports : BagSplit false el er K.exports
  imports : BagSplit true il ir K.imports

namespace Binds

variable {E I E' I' : List S}

/-- Resolve a reference to a binder or pass it on as a residual import. -/
def resolve (w : Binds E I E' I') (i : Elem x I) : Elem x E ⊕ Elem x I' :=
  Sum.elim Sum.inr (fun j => .inl (w.exports.fromRight j)) (w.imports.classify i)

def unbound (I : List S) : Binds [] I [] I :=
  ⟨.ordered (.allLeft false I), .ordered .nil⟩

def consume (p : Elem.Same I E) : Binds E I [] [] :=
  ⟨.ordered (.allRight false I), (.ordered (.allRight true I) : BagSplit true [] I I).renameOut p⟩

def keep (w : BagSplit true E' I E) : Binds E I E' [] :=
  ⟨.ordered (.allRight false I), w⟩

def unboundRoute (i : Elem x I) : (unbound I).resolve i ≡ .inr i :=
  Identity.cong
    (fun z => Sum.elim Sum.inr (fun j => .inl ((unbound I).exports.fromRight j))
      (Sum.map id id z)) (Split.classifyLeft i)

def keepRoute (w : BagSplit true E' I E) (i : Elem x I) :
    (keep w).resolve i ≡ .inl (w.fromRight i) :=
  Identity.cong
    (fun z => Sum.elim Sum.inr (fun j => .inl (w.fromRight j))
      (Sum.map id id z)) (Split.classifyRight i)

def consumeRoute (p : Elem.Same I E) (i : Elem x I) :
    (consume p).resolve i ≡ .inl ((p x).to i) :=
  (keepRoute (consume p).exports i).trans
    (Identity.cong (fun j => Sum.inl ((p x).to j)) (Split.keepRight true i))

end Binds

namespace Comp

variable {L R K : Interface S}

def left (w : Comp L R K) (i : Elem x L.imports) : Elem x R.exports ⊕ Elem x K.imports :=
  Sum.map id w.imports.fromLeft (w.bindRight.resolve i)

def right (w : Comp L R K) (i : Elem x R.imports) : Elem x L.exports ⊕ Elem x K.imports :=
  Sum.map id w.imports.fromRight (w.bindLeft.resolve i)

def expose (w : Comp L R K) (i : Elem x K.exports) : Elem x L.exports ⊕ Elem x R.exports :=
  Sum.map w.bindLeft.exports.fromLeft w.bindRight.exports.fromLeft (w.exports.classify i)

variable {A B D Z : List S}

def contract (w : BagSplit true A B D) : Comp (need A) (need B) (need D) :=
  ⟨.unbound B, .unbound A, .ordered .nil, w⟩

def hide (p : Elem.Same A Z) : Comp (need A) (offer Z) closed :=
  ⟨.unbound [], .consume p, .ordered .nil, .ordered .nil⟩

def reexport (w : BagSplit true A B Z) : Comp (need B) (offer Z) (offer A) :=
  ⟨.unbound [], .keep w, .ordered (.allRight false A), .ordered .nil⟩

end Comp
end Sonatina.Binding
