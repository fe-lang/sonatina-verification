import Sonatina.Sequent
import Sonatina.Resources.HeapMachine

/-! # Typed key/value requests on an owned heap

Key and value sorts are independent. An interpretation can normalize keys
and values on the way into the heap and values on the way out. Identity
functions give the ordinary unencoded heap. -/

set_option autoImplicit false
universe s v e p f

namespace Sonatina.Sequent
open Prelude Prelude.Container

variable {Base : Type s}

inductive KVStorage (k v : Base) : Ty Base → Ty Base → Type where
  | load : KVStorage k v (.base k) (.base v)
  | store : KVStorage k v (.tensor (.base k) (.base v)) .one

namespace KVStorage

abbrev sig (k v : Base) : Sig := ⟨Base, fun _ _ => Empty, KVStorage k v⟩

variable {k v : Base} {V : Base → Type v}

def impl (key : V k → V k) (value : V v → V v) :
    Impl (Eff Base (KVStorage k v) V) (Heap.container (V k) (V v))
  | ⟨.load, x⟩ => .request (.load (key x)) fun y => .pure (value y)
  | ⟨.store, x⟩ => .request (.store (key x.1) (value x.2)) fun _ => .pure ⟨⟩

variable [DecidableEq (V k)] (key : V k → V k) (value : V v → V v)

def machine : Container.Machine (Eff Base (KVStorage k v) V) (Heap (V k) (V v)) Unit :=
  Heap.machine.impl (impl key value)

def localMachine : (machine key value).Local (fun _ => Unit) :=
  Heap.machineLocal.impl (impl key value)

theorem loadStep (x : V k) (m : Heap (V k) (V v)) :
    machine key value (⟨.load,x⟩,m) = Heap.loadOut ((m (key x)).map value) m := by
  change Heap.afterLoad (fun y => .pure (value y)) (m (key x)) m = _
  cases m (key x) <;> rfl

theorem storeStep (x : V k) (y : V v) (m : Heap (V k) (V v)) :
    machine key value (⟨.store,(x,y)⟩,m) =
      Heap.storeOut (m (key x)) (m.set (key x) (value y)) := by
  change Heap.afterStore (fun _ => .pure PUnit.unit) (m (key x)) (m.set (key x) (value y)) = _
  cases m (key x) <;> rfl

def spec : DepPoly ((Eff Base (KVStorage k v) V).runtime (Heap (V k) (V v)) Unit) where
  Pre
    | (⟨.load,x⟩,m) => (old : V v) × Heap.PointsTo (key x) old m
    | (⟨.store,x⟩,m) => (old : V v) × Heap.PointsTo (key x.1) old m
  Post
    | (⟨.load,x⟩,_), h, .inr (y,t) => PLift (y = value h.1) × Heap.PointsTo (key x) h.1 t
    | (⟨.load,_⟩,_), _, .inl _ => PEmpty
    | (⟨.store,x⟩,_), _, out => Heap.StorePost (key x.1) (value x.2) out

def verified : ImplDep (spec key value) Heap.spec (impl key value).thread := by
  rintro ⟨⟨op,x⟩,m⟩ h
  cases op with
  | load =>
    refine .request h ?_
    intro o post
    cases o with
    | inl => exact .pure post
    | inr => exact .pure ⟨⟨congrArg value post.1.down⟩,post.2⟩
  | store =>
    refine .request h ?_
    intro o post
    cases o <;> exact .pure post

def evidence : Evidence (spec key value) (machine key value) :=
  (verified key value).run Heap.evidence

/-- Single-cell admission under an arbitrary retained frame. This is
definitionally the precondition of the framed storage specification. -/
abbrev Owned {K X : Type v} [DecidableEq K] (i : K) (s : Heap K X) :=
  PRSA.Star (fun p => (x : X) × Heap.PointsTo i x p) (fun _ => PUnit.{1}) s

section Ownership
variable {K X : Type v} [DecidableEq K] {i : K} {x : X} {s t p : Heap K X}

def owns (h : s i = some x) : Owned i s := by
  refine {
    left := PMap.single i x
    right := fun j => if j = i then none else s j
    px := ⟨x,Heap.PointsTo.single _ _⟩
    sep := ?_
    qx := ⟨⟩ }
  intro j
  dsimp only
  by_cases same : j = i
  · subst j
    rw [PMap.single_same, if_pos rfl, h]
    exact ⟨⟨rfl⟩⟩
  · rw [PMap.single_other same, if_neg same]
    exact ⟨⟨rfl⟩⟩

def ownsOfNe (h : s i ≠ none) : Owned i s := by
  cases e : s i with
  | none => exact False.elim (h e)
  | some _ => exact owns e

theorem Owned.cell (own : Owned i s) : s i = some own.px.1 := by
  have free := PMap.frameFree (own.sep i) (fun h => nomatch own.px.2.cell.symm.trans h)
  exact (Heap.frameCell (PRSA.comm own.sep) free).trans own.px.2.cell

/-- A returned frame gives a pointwise update without function extensionality. -/
theorem Owned.update (own : Owned i s) (join : PRSA.Sep p own.right t) (cell : Heap.PointsTo i x p)
    (j : K) : t j = s.set i x j := by
  by_cases same : j = i
  · subst j
    rw [PMap.set_same]
    exact Owned.cell (i := i) (s := t) ⟨⟨x,cell⟩,join,⟨⟩⟩
  · rw [PMap.set_other s same]
    exact Heap.keptCell own.sep join (own.px.2.free same) (cell.free same)

theorem Owned.unchanged (own : Owned i s) (join : PRSA.Sep p own.right t)
    (cell : Heap.PointsTo i own.px.1 p) (j : K) : t j = s j := by
  rw [own.update join cell]
  by_cases same : j = i
  · subst j; exact (PMap.set_same s _ _).trans own.cell.symm
  · exact PMap.set_other s same _

/-- A procedure can return the updated heap pointwise, preserving exact
observations while allowing different representations of the same heap. -/
def Returns {Y : Type p} (y : Y) (s : Heap K X) : Unit ⊕ (Y × Heap K X) → Type
  | .inl _ => PEmpty
  | .inr (z,t) => PLift (z = y ∧ ∀ j, t j = s j)

theorem setCongr (same : ∀ j, s j = t j) (i : K) (x : X) (j : K) :
    s.set i x j = t.set i x j := by
  by_cases e : j = i
  · subst j; rw [PMap.set_same, PMap.set_same]
  · rw [PMap.set_other s e, PMap.set_other t e, same]

def rejoin {frame whole : Heap K X} (same : ∀ j, s j = t j)
    (sep : PRSA.Sep s frame whole) : PRSA.Sep t frame whole :=
  fun j => by
    have h := sep j
    rw [same] at h
    exact h

end Ownership

def framed : Evidence ((spec key value).frame (fun _ => PUnit.{1})) (machine key value) :=
  Evidence.frame _ (localMachine key value) (by
    rintro ⟨⟨op,_⟩,_⟩ _ _ stopped
    cases op <;> exact fun _ => PEmpty.elim stopped) (evidence key value)

end KVStorage

/-- A typed projection out of an effect vocabulary. The round trip pins
the recognized operation to its particular injection, even for repeated slices. -/
structure StoreCap (k v : Base) (E : Ty Base → Ty Base → Type e) where
  inject : {A B : Ty Base} → KVStorage k v A B → E A B
  project : {A B : Ty Base} → E A B → Option (KVStorage k v A B)
  exactOp : ∀ {A B} (op : E A B) {x}, project op = some x → inject x = op
  recognizes : ∀ {A B} (x : KVStorage k v A B), project (inject x) = some x

namespace StoreCap

variable {k v : Base} {E : Ty Base → Ty Base → Type e}

def here : StoreCap k v (KVStorage k v) :=
  ⟨id, some, by intro A B op x h; exact (Option.some.inj h).symm, fun _ => rfl⟩

def left (c : StoreCap k v E) (F : Ty Base → Ty Base → Type f) :
    StoreCap k v (fun A B => E A B ⊕ F A B) where
  inject op := .inl (c.inject op)
  project := Sum.elim c.project (fun _ => none)
  exactOp
    | .inl op, h => congrArg Sum.inl (c.exactOp op h)
    | .inr _, h => nomatch h
  recognizes := c.recognizes

def right (c : StoreCap k v E) (F : Ty Base → Ty Base → Type f) :
    StoreCap k v (fun A B => F A B ⊕ E A B) where
  inject op := .inr (c.inject op)
  project := Sum.elim (fun _ => none) c.project
  exactOp
    | .inr op, h => congrArg Sum.inr (c.exactOp op h)
    | .inl _, h => nomatch h
  recognizes := c.recognizes

end StoreCap
end Sonatina.Sequent
