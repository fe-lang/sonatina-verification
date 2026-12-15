import Sonatina.Binding.Interface

/-!
# Typed subcontexts

An embedding can also decide which occurrences belong to its image. Membership
compares positions of one signature, without comparing signatures.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u

namespace Sonatina.Binding

open Prelude
open scoped Prelude

variable {S : Type u} {A B C D : List S} {x : S} {k : Bool}

abbrev MapTo (A D : List S) := {x : S} → Elem x A → Elem x D

abbrev Fiber (f : MapTo A D) (j : Elem x D) :=
  (i : Elem x A) × (f i ≡ j)

structure Embedding (A D : List S) where
  put : MapTo A D
  mono : {x : S} → {i j : Elem x A} → put i ≡ put j → i ≡ j
  find : {x : S} → (j : Elem x D) → Dec (Fiber put j)

namespace Embedding

def id (A : List S) : Embedding A A :=
  ⟨fun i => i, fun h => h, fun i => .yes ⟨i, .refl⟩⟩

def rename (p : Elem.Same A B) : Embedding A B where
  put i := (p _).to i
  mono {x i j} h := ((p x).invTo i).symm.trans
    ((Identity.cong (p x).inv h).trans ((p x).invTo j))
  find j := .yes ⟨(p _).inv j, (p _).toInv j⟩

def trans (a : Embedding A B) (b : Embedding B D) : Embedding A D where
  put i := b.put (a.put i)
  mono h := a.mono (b.mono h)
  find j :=
    match b.find j with
    | .no no => .no (fun h => no ⟨a.put h.1, h.2⟩)
    | .yes h => (a.find h.1).map
        (fun e => ⟨e.1, (Identity.cong b.put e.2).trans h.2⟩)
        (fun e => ⟨e.1, b.mono (e.2.trans h.2.symm)⟩)

def skip (b : S) (a : Embedding A B) : Embedding A (b :: B) where
  put i := .there (a.put i)
  mono h := a.mono (Identity.someInject (Identity.cong Elem.back h))
  find j := j.consCases (motive := fun _ j => Dec (Fiber
    (A := A) (D := b :: B) (fun i => .there (a.put i)) j))
    (.no (fun h => Identity.transport Elem.IsHere h.2.symm ()))
    (fun _ i => (a.find i).map
      (fun h => ⟨h.1, Identity.cong Elem.there h.2⟩)
      (fun h => ⟨h.1, Identity.someInject (Identity.cong Elem.back h.2)⟩))

def extend (b : S) (a : Embedding A B) : MapTo (b :: A) (b :: B) :=
  fun i => i.consCases (motive := fun x _ => Elem x (b :: B)) .here
    (fun _ j => .there (a.put j))

def keep (b : S) (a : Embedding A B) : Embedding (b :: A) (b :: B) where
  put := extend b a
  mono {x i j} := by
    cases i <;> cases j <;> intro h
    · exact .refl
    · exact (Identity.transport Elem.IsHere h ()).elim
    · exact (Identity.transport Elem.IsHere h.symm ()).elim
    · exact Identity.cong Elem.there (a.mono (Identity.someInject (Identity.cong Elem.back h)))
  find j := j.consCases (motive := fun _ j => Dec (Fiber (extend b a) j))
    (.yes ⟨.here, .refl⟩)
    (fun _ i => (a.find i).map
      (fun h => ⟨.there h.1, Identity.cong Elem.there h.2⟩)
      (fun h => by
        obtain ⟨j, h⟩ := h
        cases j
        · exact (Identity.transport Elem.IsHere h ()).elim
        · exact ⟨_, Identity.someInject (Identity.cong Elem.back h)⟩))

def adjust (a : Embedding A B) (f : MapTo A B)
    (e : {x : S} → (i : Elem x A) → a.put i ≡ f i) : Embedding A B where
  put := f
  mono {_ i j} h := a.mono ((e i).trans (h.trans (e j).symm))
  find j := (a.find j).map
    (fun h => ⟨h.1, (e h.1).symm.trans h.2⟩) (fun h => ⟨h.1, (e h.1).trans h.2⟩)

end Embedding

namespace Split

def lEmb : {k : Bool} → {A B C : List S} → Split k A B C → Embedding A C
  | _, _, _, _, .nil => .id _
  | _, _, _, _, .left w => .keep _ w.lEmb
  | _, _, _, _, .right w => .skip _ w.lEmb
  | _, _, _, _, .both w => .keep _ w.lEmb

def rEmb : {k : Bool} → {A B C : List S} → Split k A B C → Embedding B C
  | _, _, _, _, .nil => .id _
  | _, _, _, _, .left w => .skip _ w.rEmb
  | _, _, _, _, .right w => .keep _ w.rEmb
  | _, _, _, _, .both w => .keep _ w.rEmb

def putL : {k : Bool} → {A B C : List S} → (w : Split k A B C) → {x : S} →
    (i : Elem x A) → w.lEmb.put i ≡ w.fromLeft i
  | _, _, _, _, .nil, _, i => i.ofNil
  | _, _, _, _, .left _, _, .here => .refl
  | _, _, _, _, .left w, _, .there j => Identity.cong Elem.there (w.putL j)
  | _, _, _, _, .right w, _, j => Identity.cong Elem.there (w.putL j)
  | _, _, _, _, .both _, _, .here => .refl
  | _, _, _, _, .both w, _, .there j => Identity.cong Elem.there (w.putL j)

def putR : {k : Bool} → {A B C : List S} → (w : Split k A B C) → {x : S} →
    (i : Elem x B) → w.rEmb.put i ≡ w.fromRight i
  | _, _, _, _, .nil, _, i => i.ofNil
  | _, _, _, _, .right _, _, .here => .refl
  | _, _, _, _, .right w, _, .there j => Identity.cong Elem.there (w.putR j)
  | _, _, _, _, .left w, _, j => Identity.cong Elem.there (w.putR j)
  | _, _, _, _, .both _, _, .here => .refl
  | _, _, _, _, .both w, _, .there j => Identity.cong Elem.there (w.putR j)

def covers : {k : Bool} → {A B C : List S} → (w : Split k A B C) → {x : S} →
    (i : Elem x C) → Fiber w.fromLeft i ⊕ Fiber w.fromRight i
  | _, _, _, _, .nil, _, i => i.ofNil
  | _, _, _, _, .left _, _, .here => .inl ⟨.here, .refl⟩
  | _, _, _, _, .right _, _, .here => .inr ⟨.here, .refl⟩
  | _, _, _, _, .both _, _, .here => .inl ⟨.here, .refl⟩
  | _, _, _, _, .left w, _, .there i =>
    Sum.map (fun h => ⟨.there h.1, Identity.cong Elem.there h.2⟩)
      (fun h => ⟨h.1, Identity.cong Elem.there h.2⟩) (w.covers i)
  | _, _, _, _, .right w, _, .there i =>
    Sum.map (fun h => ⟨h.1, Identity.cong Elem.there h.2⟩)
      (fun h => ⟨.there h.1, Identity.cong Elem.there h.2⟩) (w.covers i)
  | _, _, _, _, .both w, _, .there i =>
    Sum.map (fun h => ⟨.there h.1, Identity.cong Elem.there h.2⟩)
      (fun h => ⟨.there h.1, Identity.cong Elem.there h.2⟩) (w.covers i)

def classL : {A B C : List S} → (w : Split false A B C) → {x : S} →
    (i : Elem x A) → w.classify (w.fromLeft i) ≡ .inl i
  | _, _, _, .nil, _, i => i.ofNil
  | _, _, _, .left _, _, .here => .refl
  | _, _, _, .left w, _, .there j => Identity.cong (Sum.map Elem.there id) (w.classL j)
  | _, _, _, .right w, _, j => Identity.cong (Sum.map id Elem.there) (w.classL j)

def classR : {A B C : List S} → (w : Split false A B C) → {x : S} →
    (i : Elem x B) → w.classify (w.fromRight i) ≡ .inr i
  | _, _, _, .nil, _, i => i.ofNil
  | _, _, _, .right _, _, .here => .refl
  | _, _, _, .right w, _, .there j => Identity.cong (Sum.map id Elem.there) (w.classR j)
  | _, _, _, .left w, _, j => Identity.cong (Sum.map Elem.there id) (w.classR j)

end Split

namespace BagSplit

def lEmb (w : BagSplit k A B C) : Embedding A C :=
  (((Embedding.rename w.permL.symm).trans w.parts.lEmb).trans (.rename w.permOut)).adjust
    w.fromLeft (fun i => Identity.cong (w.permOut _).to (w.parts.putL ((w.permL _).inv i)))

def rEmb (w : BagSplit k A B C) : Embedding B C :=
  (((Embedding.rename w.permR.symm).trans w.parts.rEmb).trans (.rename w.permOut)).adjust
    w.fromRight (fun i => Identity.cong (w.permOut _).to (w.parts.putR ((w.permR _).inv i)))

def covers (w : BagSplit k A B C) (i : Elem x C) :
    Fiber w.fromLeft i ⊕ Fiber w.fromRight i :=
  Sum.map (fun h : Fiber w.parts.fromLeft ((w.permOut x).inv i) => ⟨(w.permL x).to h.1,
      (Identity.cong (w.permOut x).to
        ((Identity.cong w.parts.fromLeft ((w.permL x).invTo h.1)).trans h.2)).trans
        ((w.permOut x).toInv i)⟩)
    (fun h : Fiber w.parts.fromRight ((w.permOut x).inv i) => ⟨(w.permR x).to h.1,
      (Identity.cong (w.permOut x).to
        ((Identity.cong w.parts.fromRight ((w.permR x).invTo h.1)).trans h.2)).trans
        ((w.permOut x).toInv i)⟩) (w.parts.covers ((w.permOut x).inv i))

def classL (w : BagSplit false A B C) (i : Elem x A) :
    w.classify (w.fromLeft i) ≡ .inl i :=
  (Identity.cong (Sum.map (w.permL x).to (w.permR x).to)
    ((Identity.cong w.parts.classify ((w.permOut x).invTo _)).trans
      (w.parts.classL ((w.permL x).inv i)))).trans
    (Identity.cong Sum.inl ((w.permL x).toInv i))

def classR (w : BagSplit false A B C) (i : Elem x B) :
    w.classify (w.fromRight i) ≡ .inr i :=
  (Identity.cong (Sum.map (w.permL x).to (w.permR x).to)
    ((Identity.cong w.parts.classify ((w.permOut x).invTo _)).trans
      (w.parts.classR ((w.permR x).inv i)))).trans
    (Identity.cong Sum.inr ((w.permR x).toInv i))

def apart (w : BagSplit false A B C) {i : Elem x A} {j : Elem x B}
    (h : w.fromLeft i ≡ w.fromRight j) : Empty :=
  Identity.inlNotInr ((w.classL i).symm.trans ((Identity.cong w.classify h).trans (w.classR j)))

end BagSplit

end Sonatina.Binding
