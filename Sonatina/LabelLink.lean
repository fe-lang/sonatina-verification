import Sonatina.Label

/-!
# Maps, data, and linking of label interfaces

* Maps of the elements. `Ins.map`, `InsIf.map`, `Sep.map`, `Intf.map`, `Binds.map`, and
  `Comp.map` are the images of the insertions, the separations, the interfaces, and the
  compositions under a function of the elements.
* Data over a bag. A list of data is over a list `xs` when its entry `j` is the entry of the
  element `j` of `xs`. `Ins.get`, `Ins.drop`, and `Ins.put` are the entry at an insertion, the
  data without it, and the data with it. `Sep.left` and `Sep.right` give the data over a part
  from the data over the whole, and `Sep.join` gives the data over the whole from the data over
  the two parts. `Comp.exports` gives the data over the exports of a composite from the data
  over the exports of its parts. `Comp.importsLeft` and `Comp.importsRight` give the data over
  the imports of a part from the data over the exports of the other part and the data over the
  imports of the composite. With the address of each label as the data, these are the
  environments of the translation of labels to addresses.
* Data that are a function of the elements. Each witness carries the data `g` of the elements
  to the data `g` (`Sep.left_map`, `Sep.right_map`, `Sep.join_map`, `Comp.exports_map`,
  `Comp.importsLeft_map`, `Comp.importsRight_map`), so the data of the labels are the same over
  each composition that `Comp.resp`, `Comp.comm`, and `Comp.assoc` give (`Comp.carries_resp`,
  `Comp.carries_comm`, `Comp.carries_assoc`). The data that a witness gives depend on its
  positions only (`Sep.left_mapWitness` and the theorems with this suffix).
* Decision. `Sep.find?` gives a separation of given bags over a type with decidable equality,
  and `Comp.link` gives the composition of two interfaces that binds each import of one part
  with the name of an export of the other part.

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021: §3.2 for the composition of interfaces, and §3.3 for the
addresses of labels along the witnesses of the composition.
-/

set_option autoImplicit false

namespace Sonatina

variable {α β γ : Type}

/-! ### Maps of the elements -/

/-- The image of an insertion under a function of the elements. -/
def Ins.map (f : α → β) {x : α} : {xs ys : List α} → Ins x xs ys →
    Ins (f x) (xs.map f) (ys.map f)
  | _, _, .here => .here
  | _, _, .there i => .there (Ins.map f i)

/-- The image of an insertion under a flag. -/
def InsIf.map (f : α → β) {x : α} : {b : Bool} → {xs ys : List α} → InsIf x b xs ys →
    InsIf (f x) b (xs.map f) (ys.map f)
  | _, _, _, .skip => .skip
  | _, _, _, .ins i => .ins (i.map f)

/-- The image of a separation: the same steps, on the images of the elements. -/
def Sep.map (f : α → β) {ok : Bool → Bool → Bool} : {xs ys zs : List α} → Sep ok xs ys zs →
    Sep ok (xs.map f) (ys.map f) (zs.map f)
  | _, _, _, .nil => .nil
  | _, _, _, .cons k il ir iw s => .cons k (il.map f) (ir.map f) (iw.map f) (Sep.map f s)

/-- The image of an interface. -/
def Intf.map (f : α → β) (K : Intf α) : Intf β :=
  ⟨K.exp.map f, K.imp.map f⟩

/-- The image of a binding. -/
def Binds.map (f : α → β) {E I Em Im : List α} (b : Binds E I Em Im) :
    Binds (E.map f) (I.map f) (Em.map f) (Im.map f) :=
  { imp := b.imp.map f, exp := b.exp.map f }

/-- The image of a composition. -/
def Comp.map (f : α → β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) :
    Comp (K₁.map f) (K₂.map f) (K.map f) :=
  { b₁ := σ.b₁.map f, b₂ := σ.b₂.map f, exp := σ.exp.map f, imp := σ.imp.map f }

/-! ### Data over a bag -/

/-- The entry at the position of an insertion, for data over `ys`. The entry is the default
`d` when the data are too short. -/
def Ins.get (d : β) {x : α} : {xs ys : List α} → Ins x xs ys → List β → β
  | _, _, .here, [] => d
  | _, _, .here, b :: _ => b
  | _, _, .there _, [] => d
  | _, _, .there i, _ :: e => Ins.get d i e

/-- The data over `xs` from the data over `ys`: the data without the entry at the position of
the insertion. -/
def Ins.drop {x : α} : {xs ys : List α} → Ins x xs ys → List β → List β
  | _, _, .here, [] => []
  | _, _, .here, _ :: e => e
  | _, _, .there _, [] => []
  | _, _, .there i, b :: e => b :: Ins.drop i e

/-- The data over `ys` from the data over `xs`: the data with one more entry at the position
of the insertion. -/
def Ins.put {x : α} : {xs ys : List α} → Ins x xs ys → β → List β → List β
  | _, _, .here, b, e => b :: e
  | _, _, .there _, b, [] => [b]
  | _, _, .there i, b, c :: e => c :: Ins.put i b e

/-- The entry at the position of an insertion under a flag, and `d` when the flag is not
set. -/
def InsIf.get (d : β) {x : α} : {b : Bool} → {xs ys : List α} → InsIf x b xs ys → List β → β
  | _, _, _, .skip, _ => d
  | _, _, _, .ins i, e => i.get d e

/-- The data over `xs` from the data over `ys`, at an insertion under a flag. -/
def InsIf.drop {x : α} : {b : Bool} → {xs ys : List α} → InsIf x b xs ys → List β → List β
  | _, _, _, .skip, e => e
  | _, _, _, .ins i, e => i.drop e

/-- The data over `ys` from the data over `xs`, at an insertion under a flag: the entry `c` is
in the data when the flag is set. -/
def InsIf.put {x : α} : {b : Bool} → {xs ys : List α} → InsIf x b xs ys → β → List β → List β
  | _, _, _, .skip, _, e => e
  | _, _, _, .ins i, c, e => i.put c e

/-- The data over the left part from the data over the whole. -/
def Sep.left (d : β) {ok : Bool → Bool → Bool} : {xs ys zs : List α} → Sep ok xs ys zs →
    List β → List β
  | _, _, _, .nil, _ => []
  | _, _, _, .cons _ il _ iw s, e => il.put (iw.get d e) (Sep.left d s (iw.drop e))

/-- The data over the right part from the data over the whole. -/
def Sep.right (d : β) {ok : Bool → Bool → Bool} : {xs ys zs : List α} → Sep ok xs ys zs →
    List β → List β
  | _, _, _, .nil, _ => []
  | _, _, _, .cons _ _ ir iw s, e => ir.put (iw.get d e) (Sep.right d s (iw.drop e))

/-- The data over the whole from the data over the left part and the data over the right part.
The entry of an element of the two parts is its entry in the left part. -/
def Sep.join (d : β) {ok : Bool → Bool → Bool} : {xs ys zs : List α} → Sep ok xs ys zs →
    List β → List β → List β
  | _, _, _, .nil, _, _ => []
  | _, _, _, .cons _ il ir iw s, e₁, e₂ =>
    iw.put (il.get (ir.get d e₂) e₁) (Sep.join d s (il.drop e₁) (ir.drop e₂))

/-- The data over the exports of a composite from the data over the exports of its two parts:
the data over the exports that remain of each part, joined. -/
def Comp.exports (d : β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) (e₁ e₂ : List β) : List β :=
  σ.exp.join d (σ.b₁.exp.left d e₁) (σ.b₂.exp.left d e₂)

/-- The data over the imports of the first part. An import that remains has its entry in
`imp`, the data over the imports of the composite, and a bound import has the entry of its
export in `e₂`, the data over the exports of the second part. -/
def Comp.importsLeft (d : β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) (e₂ imp : List β) :
    List β :=
  σ.b₂.imp.join d (σ.imp.left d imp) (σ.b₂.exp.right d e₂)

/-- The data over the imports of the second part. An import that remains has its entry in
`imp`, the data over the imports of the composite, and a bound import has the entry of its
export in `e₁`, the data over the exports of the first part. -/
def Comp.importsRight (d : β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) (e₁ imp : List β) :
    List β :=
  σ.b₁.imp.join d (σ.imp.right d imp) (σ.b₁.exp.right d e₁)

/-! ### Data that are a function of the elements -/

/-- The entry at an insertion of `x`, in the data `g` of the elements, is `g x`. -/
theorem Ins.get_map {d : β} (g : α → β) {x : α} : {xs ys : List α} → (i : Ins x xs ys) →
    i.get d (ys.map g) = g x
  | _, _, .here => rfl
  | _, _, .there i => Ins.get_map g i

/-- The data `g` of the elements of `ys`, without the entry at an insertion, are the data `g`
of the elements of `xs`. -/
theorem Ins.drop_map (g : α → β) {x : α} : {xs ys : List α} → (i : Ins x xs ys) →
    i.drop (ys.map g) = xs.map g
  | _, _, .here => rfl
  | _, _, .there (y := y) i => congrArg (g y :: ·) (Ins.drop_map g i)

/-- The data `g` of the elements of `xs`, with the entry `g x` at an insertion of `x`, are the
data `g` of the elements of `ys`. -/
theorem Ins.put_map (g : α → β) {x : α} : {xs ys : List α} → (i : Ins x xs ys) →
    i.put (g x) (xs.map g) = ys.map g
  | _, _, .here => rfl
  | _, _, .there (y := y) i => congrArg (g y :: ·) (Ins.put_map g i)

/-- The entry at an insertion of `x` under a flag, in the data `g` of the elements, is `g x`
when the flag is set. -/
theorem InsIf.get_map {d : β} (g : α → β) {x : α} : {b : Bool} → {xs ys : List α} →
    (i : InsIf x b xs ys) → i.get d (ys.map g) = bif b then g x else d
  | _, _, _, .skip => rfl
  | _, _, _, .ins i => Ins.get_map g i

/-- The data `g` of the elements of `ys`, without the entry at an insertion under a flag. -/
theorem InsIf.drop_map (g : α → β) {x : α} : {b : Bool} → {xs ys : List α} →
    (i : InsIf x b xs ys) → i.drop (ys.map g) = xs.map g
  | _, _, _, .skip => rfl
  | _, _, _, .ins i => Ins.drop_map g i

/-- The data `g` of the elements of `xs`, with the entry `g x` at an insertion of `x` under a
flag. -/
theorem InsIf.put_map (g : α → β) {x : α} : {b : Bool} → {xs ys : List α} →
    (i : InsIf x b xs ys) → i.put (g x) (xs.map g) = ys.map g
  | _, _, _, .skip => rfl
  | _, _, _, .ins i => Ins.put_map g i

/-- A separation carries the data `g` of the elements of the whole to the data `g` of the
elements of the left part. -/
theorem Sep.left_map {d : β} (g : α → β) {ok : Bool → Bool → Bool} : {xs ys zs : List α} →
    (σ : Sep ok xs ys zs) → σ.left d (zs.map g) = xs.map g
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ il _ iw s => by
    rw [Sep.left, Ins.get_map, Ins.drop_map, Sep.left_map g s, InsIf.put_map]

/-- A separation carries the data `g` of the elements of the whole to the data `g` of the
elements of the right part. -/
theorem Sep.right_map {d : β} (g : α → β) {ok : Bool → Bool → Bool} : {xs ys zs : List α} →
    (σ : Sep ok xs ys zs) → σ.right d (zs.map g) = ys.map g
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ _ ir iw s => by
    rw [Sep.right, Ins.get_map, Ins.drop_map, Sep.right_map g s, InsIf.put_map]

/-- A separation in which each element of the whole is in a part carries the data `g` of the
elements of the two parts to the data `g` of the elements of the whole. -/
theorem Sep.join_map {d : β} {ok : Bool → Bool → Bool} (h : ok false false = false)
    (g : α → β) : {xs ys zs : List α} → (σ : Sep ok xs ys zs) →
    σ.join d (xs.map g) (ys.map g) = zs.map g
  | _, _, _, .nil => rfl
  | _, _, _, .cons (x := x) (l := l) (r := r) k il ir iw s => by
    have hx : (bif l then g x else bif r then g x else d) = g x := by
      cases l <;> cases r <;> first | rfl | exact absurd k (by rw [h]; decide)
    rw [Sep.join, InsIf.get_map, InsIf.get_map, InsIf.drop_map, InsIf.drop_map,
      Sep.join_map h g s, hx, Ins.put_map]

/-- A disjoint separation carries the data `g` of the elements of the two parts to the data
`g` of the elements of the whole. -/
theorem Split.join_map {d : β} (g : α → β) {xs ys zs : List α} (σ : Split xs ys zs) :
    σ.join d (xs.map g) (ys.map g) = zs.map g :=
  Sep.join_map rfl g σ

/-- A separation with overlap carries the data `g` of the elements of the two parts to the
data `g` of the elements of the whole. -/
theorem Cover.join_map {d : β} (g : α → β) {xs ys zs : List α} (σ : Cover xs ys zs) :
    σ.join d (xs.map g) (ys.map g) = zs.map g :=
  Sep.join_map rfl g σ

/-- A composition carries the data `g` of the exports of its parts to the data `g` of the
exports of the composite. -/
theorem Comp.exports_map {d : β} (g : α → β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) :
    σ.exports d (K₁.exp.map g) (K₂.exp.map g) = K.exp.map g := by
  rw [Comp.exports, Sep.left_map, Sep.left_map, Split.join_map]

/-- A composition carries the data `g` of the exports of the second part and of the imports of
the composite to the data `g` of the imports of the first part. -/
theorem Comp.importsLeft_map {d : β} (g : α → β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) :
    σ.importsLeft d (K₂.exp.map g) (K.imp.map g) = K₁.imp.map g := by
  rw [Comp.importsLeft, Sep.left_map, Sep.right_map, Split.join_map]

/-- A composition carries the data `g` of the exports of the first part and of the imports of
the composite to the data `g` of the imports of the second part. -/
theorem Comp.importsRight_map {d : β} (g : α → β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) :
    σ.importsRight d (K₁.exp.map g) (K.imp.map g) = K₂.imp.map g := by
  rw [Comp.importsRight, Sep.right_map, Sep.right_map, Split.join_map]

/-- A composition carries the data `g` of the elements: the data `g` over the exports and the
imports of the composite and of each part agree with the three transports. -/
structure Comp.Carries (d : β) (g : α → β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) : Prop where
  /-- The exports of the composite. -/
  exports : σ.exports d (K₁.exp.map g) (K₂.exp.map g) = K.exp.map g
  /-- The imports of the first part. -/
  importsLeft : σ.importsLeft d (K₂.exp.map g) (K.imp.map g) = K₁.imp.map g
  /-- The imports of the second part. -/
  importsRight : σ.importsRight d (K₁.exp.map g) (K.imp.map g) = K₂.imp.map g

/-- Each composition carries the data `g` of the elements. -/
theorem Comp.carries (d : β) (g : α → β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) :
    σ.Carries d g :=
  ⟨Comp.exports_map g σ, Comp.importsLeft_map g σ, Comp.importsRight_map g σ⟩

/-- The composition of equivalent interfaces that `Comp.resp` gives carries the data `g`. -/
theorem Comp.carries_resp (d : β) (g : α → β) {K₁ K₁' K₂ K₂' K K' : Intf α}
    (h₁ : Intf.Eqv K₁ K₁') (h₂ : Intf.Eqv K₂ K₂') (h : Intf.Eqv K K') (σ : Comp K₁ K₂ K) :
    (Comp.resp h₁ h₂ h σ).Carries d g :=
  Comp.carries d g _

/-- The composition in the other order that `Comp.comm` gives carries the data `g`. -/
theorem Comp.carries_comm (d : β) (g : α → β) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) :
    (Comp.comm σ).Carries d g :=
  Comp.carries d g _

/-- The two compositions that `Comp.assoc` gives carry the data `g`. -/
theorem Comp.carries_assoc (d : β) (g : α → β) {a b ab c abc : Intf α} (σ₁ : Comp a b ab)
    (σ₂ : Comp ab c abc) :
    (Comp.assoc σ₁ σ₂).2.1.Carries d g ∧ (Comp.assoc σ₁ σ₂).2.2.Carries d g :=
  ⟨Comp.carries d g _, Comp.carries d g _⟩

/-! ### The data of the image of a witness -/

/-- The entry at the image of an insertion is the entry at the insertion. -/
theorem Ins.get_mapWitness {d : β} (f : α → γ) {x : α} : {xs ys : List α} →
    (i : Ins x xs ys) → (e : List β) → (i.map f).get d e = i.get d e
  | _, _, .here, [] => rfl
  | _, _, .here, _ :: _ => rfl
  | _, _, .there _, [] => rfl
  | _, _, .there i, _ :: e => Ins.get_mapWitness f i e

/-- The data without the entry at the image of an insertion. -/
theorem Ins.drop_mapWitness (f : α → γ) {x : α} : {xs ys : List α} → (i : Ins x xs ys) →
    (e : List β) → (i.map f).drop e = i.drop e
  | _, _, .here, [] => rfl
  | _, _, .here, _ :: _ => rfl
  | _, _, .there _, [] => rfl
  | _, _, .there i, b :: e => congrArg (b :: ·) (Ins.drop_mapWitness f i e)

/-- The data with one more entry at the image of an insertion. -/
theorem Ins.put_mapWitness (f : α → γ) {x : α} : {xs ys : List α} → (i : Ins x xs ys) →
    (b : β) → (e : List β) → (i.map f).put b e = i.put b e
  | _, _, .here, _, _ => rfl
  | _, _, .there _, _, [] => rfl
  | _, _, .there i, b, c :: e => congrArg (c :: ·) (Ins.put_mapWitness f i b e)

/-- The entry at the image of an insertion under a flag. -/
theorem InsIf.get_mapWitness {d : β} (f : α → γ) {x : α} : {b : Bool} → {xs ys : List α} →
    (i : InsIf x b xs ys) → (e : List β) → (i.map f).get d e = i.get d e
  | _, _, _, .skip, _ => rfl
  | _, _, _, .ins i, e => Ins.get_mapWitness f i e

/-- The data without the entry at the image of an insertion under a flag. -/
theorem InsIf.drop_mapWitness (f : α → γ) {x : α} : {b : Bool} → {xs ys : List α} →
    (i : InsIf x b xs ys) → (e : List β) → (i.map f).drop e = i.drop e
  | _, _, _, .skip, _ => rfl
  | _, _, _, .ins i, e => Ins.drop_mapWitness f i e

/-- The data with one more entry at the image of an insertion under a flag. -/
theorem InsIf.put_mapWitness (f : α → γ) {x : α} : {b : Bool} → {xs ys : List α} →
    (i : InsIf x b xs ys) → (c : β) → (e : List β) → (i.map f).put c e = i.put c e
  | _, _, _, .skip, _, _ => rfl
  | _, _, _, .ins i, c, e => Ins.put_mapWitness f i c e

/-- The data over the left part that the image of a separation gives. -/
theorem Sep.left_mapWitness {d : β} (f : α → γ) {ok : Bool → Bool → Bool} :
    {xs ys zs : List α} → (σ : Sep ok xs ys zs) → (e : List β) →
    (σ.map f).left d e = σ.left d e
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ il _ iw s, e => by
    rw [Sep.map, Sep.left, Sep.left, Ins.get_mapWitness, Ins.drop_mapWitness,
      Sep.left_mapWitness f s, InsIf.put_mapWitness]

/-- The data over the right part that the image of a separation gives. -/
theorem Sep.right_mapWitness {d : β} (f : α → γ) {ok : Bool → Bool → Bool} :
    {xs ys zs : List α} → (σ : Sep ok xs ys zs) → (e : List β) →
    (σ.map f).right d e = σ.right d e
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ _ ir iw s, e => by
    rw [Sep.map, Sep.right, Sep.right, Ins.get_mapWitness, Ins.drop_mapWitness,
      Sep.right_mapWitness f s, InsIf.put_mapWitness]

/-- The data over the whole that the image of a separation gives. -/
theorem Sep.join_mapWitness {d : β} (f : α → γ) {ok : Bool → Bool → Bool} :
    {xs ys zs : List α} → (σ : Sep ok xs ys zs) → (e₁ e₂ : List β) →
    (σ.map f).join d e₁ e₂ = σ.join d e₁ e₂
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons _ il ir iw s, e₁, e₂ => by
    rw [Sep.map, Sep.join, Sep.join, InsIf.get_mapWitness, InsIf.get_mapWitness,
      InsIf.drop_mapWitness, InsIf.drop_mapWitness, Sep.join_mapWitness f s,
      Ins.put_mapWitness]

/-- The data over the exports of the composite that the image of a composition gives. -/
theorem Comp.exports_mapWitness {d : β} (f : α → γ) {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K)
    (e₁ e₂ : List β) : (σ.map f).exports d e₁ e₂ = σ.exports d e₁ e₂ := by
  rw [Comp.exports, Comp.exports]
  show (σ.exp.map f).join d ((σ.b₁.exp.map f).left d e₁) ((σ.b₂.exp.map f).left d e₂) = _
  rw [Sep.join_mapWitness, Sep.left_mapWitness, Sep.left_mapWitness]

/-- The data over the imports of the first part that the image of a composition gives. -/
theorem Comp.importsLeft_mapWitness {d : β} (f : α → γ) {K₁ K₂ K : Intf α}
    (σ : Comp K₁ K₂ K) (e₂ imp : List β) :
    (σ.map f).importsLeft d e₂ imp = σ.importsLeft d e₂ imp := by
  rw [Comp.importsLeft, Comp.importsLeft]
  show (σ.b₂.imp.map f).join d ((σ.imp.map f).left d imp) ((σ.b₂.exp.map f).right d e₂) = _
  rw [Sep.join_mapWitness, Sep.left_mapWitness, Sep.right_mapWitness]

/-- The data over the imports of the second part that the image of a composition gives. -/
theorem Comp.importsRight_mapWitness {d : β} (f : α → γ) {K₁ K₂ K : Intf α}
    (σ : Comp K₁ K₂ K) (e₁ imp : List β) :
    (σ.map f).importsRight d e₁ imp = σ.importsRight d e₁ imp := by
  rw [Comp.importsRight, Comp.importsRight]
  show (σ.b₁.imp.map f).join d ((σ.imp.map f).right d imp) ((σ.b₁.exp.map f).right d e₁) = _
  rw [Sep.join_mapWitness, Sep.right_mapWitness, Sep.right_mapWitness]

/-! ### The data of a composition in the other order -/

/-- The data over the left part of a separation with its parts in the other order are the data
over the right part. -/
theorem Sep.left_swap {d : β} {ok ok' : Bool → Bool → Bool}
    (h : ∀ l r, ok l r = true → ok' r l = true) : {xs ys zs : List α} →
    (σ : Sep ok xs ys zs) → (e : List β) → (σ.swap h).left d e = σ.right d e
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ _ ir iw s, e =>
    congrArg (ir.put (iw.get d e)) (Sep.left_swap h s (iw.drop e))

/-- The data over the right part of a separation with its parts in the other order are the
data over the left part. -/
theorem Sep.right_swap {d : β} {ok ok' : Bool → Bool → Bool}
    (h : ∀ l r, ok l r = true → ok' r l = true) : {xs ys zs : List α} →
    (σ : Sep ok xs ys zs) → (e : List β) → (σ.swap h).right d e = σ.left d e
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ il _ iw s, e =>
    congrArg (il.put (iw.get d e)) (Sep.right_swap h s (iw.drop e))

/-- The data over the whole of a separation with its parts in the other order, when no element
is in the two parts. -/
theorem Sep.join_swap {d : β} {ok ok' : Bool → Bool → Bool}
    (h : ∀ l r, ok l r = true → ok' r l = true) (hd : ok true true = false) :
    {xs ys zs : List α} → (σ : Sep ok xs ys zs) → (e₁ e₂ : List β) →
    (σ.swap h).join d e₂ e₁ = σ.join d e₁ e₂
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .cons k il ir iw s, e₁, e₂ => by
    have hx : ir.get (il.get d e₁) e₂ = il.get (ir.get d e₂) e₁ := by
      cases il <;> cases ir <;> first | rfl | exact absurd k (by rw [hd]; decide)
    rw [Sep.swap, Sep.join, Sep.join, Sep.join_swap h hd s, hx]

/-- The data over the exports of the composite are the same for a composition in the other
order. -/
theorem Comp.exports_comm {d : β} {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K) (e₁ e₂ : List β) :
    (Comp.comm σ).exports d e₂ e₁ = σ.exports d e₁ e₂ :=
  Sep.join_swap _ rfl σ.exp _ _

/-- The data over the imports of the first part of a composition in the other order are the
data over the imports of the second part. -/
theorem Comp.importsLeft_comm {d : β} {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K)
    (e imp : List β) : (Comp.comm σ).importsLeft d e imp = σ.importsRight d e imp :=
  congrArg (fun t => σ.b₁.imp.join d t (σ.b₁.exp.right d e)) (Sep.left_swap _ σ.imp imp)

/-- The data over the imports of the second part of a composition in the other order are the
data over the imports of the first part. -/
theorem Comp.importsRight_comm {d : β} {K₁ K₂ K : Intf α} (σ : Comp K₁ K₂ K)
    (e imp : List β) : (Comp.comm σ).importsRight d e imp = σ.importsLeft d e imp :=
  congrArg (fun t => σ.b₂.imp.join d t (σ.b₂.exp.right d e)) (Sep.right_swap _ σ.imp imp)

/-! ### Decision of a separation and linking -/

section Link

variable [DecidableEq α]

/-- The first occurrence of `x` in a list, as an insertion. -/
def Ins.find? (x : α) : (ys : List α) → Option ((xs : List α) × Ins x xs ys)
  | [] => none
  | y :: ys =>
    match decEq y x with
    | isTrue h => some ⟨ys, h ▸ Ins.here⟩
    | isFalse _ =>
      match Ins.find? x ys with
      | some ⟨xs, i⟩ => some ⟨y :: xs, .there i⟩
      | none => none

/-- The first occurrence of `x` in a list, as an insertion under a flag: the flag is not set
when `x` is not in the list. -/
def InsIf.first (x : α) (ys : List α) : (b : Bool) × (xs : List α) × InsIf x b xs ys :=
  match Ins.find? x ys with
  | some ⟨xs, i⟩ => ⟨true, xs, .ins i⟩
  | none => ⟨false, ys, .skip⟩

/-- A separation of `zs` into `xs` and `ys`, when the search finds one: each element of `zs`,
from the head, is at its first occurrence in `xs` and at its first occurrence in `ys`, and
its flags satisfy `ok`. -/
def Sep.find? (ok : Bool → Bool → Bool) : (xs ys zs : List α) → Option (Sep ok xs ys zs)
  | [], [], [] => some .nil
  | _ :: _, _, [] => none
  | [], _ :: _, [] => none
  | xs, ys, z :: zs =>
    match InsIf.first z xs, InsIf.first z ys with
    | ⟨l, xs', il⟩, ⟨r, ys', ir⟩ =>
      match decEq (ok l r) true with
      | isTrue h => (Sep.find? ok xs' ys' zs).map fun s => .cons h il ir .here s
      | isFalse _ => none
termination_by structural _ _ zs => zs

/-- The imports `I` with the name of an export in `E`. -/
def Binds.bound (E I : List α) : List α :=
  I.filter fun x => E.contains x

/-- The imports `I` with the name of no export in `E`. -/
def Binds.free (E I : List α) : List α :=
  I.filter fun x => !E.contains x

/-- The exports `E` that `keep` selects, and the exports with the name of no import in `I`. -/
def Binds.kept (keep : α → Bool) (E I : List α) : List α :=
  E.filter fun x => keep x || !I.contains x

/-- The binding of each import with the name of an export. A bound export stays an export when
`keep` selects it. -/
def Binds.link (keep : α → Bool) (E I : List α) :
    Option (Binds E I (Binds.kept keep E I) (Binds.free E I)) :=
  (Sep.find? inOne (Binds.free E I) (Binds.bound E I) I).bind fun imp =>
    (Sep.find? inSome (Binds.kept keep E I) (Binds.bound E I) E).bind fun exp =>
      some { imp := imp, exp := exp }

/-- The interface of the composition that `Comp.link` gives: the exports that remain of the
two parts, and the imports that remain of the first part with those of the second part that
are not among them. -/
def Intf.link (keep : α → Bool) (K₁ K₂ : Intf α) : Intf α :=
  ⟨Binds.kept keep K₁.exp K₂.imp ++ Binds.kept keep K₂.exp K₁.imp,
    Binds.free K₂.exp K₁.imp ++
      (Binds.free K₁.exp K₂.imp).filter fun x => !(Binds.free K₂.exp K₁.imp).contains x⟩

/-- The composition of two interfaces that binds each import of one part with the name of an
export of the other part, when the search of `Sep.find?` finds its separations. A bound export
stays an export of the composite when `keep` selects it. -/
def Comp.link (keep : α → Bool) (K₁ K₂ : Intf α) : Option ((K : Intf α) × Comp K₁ K₂ K) :=
  (Binds.link keep K₁.exp K₂.imp).bind fun b₁ =>
    (Binds.link keep K₂.exp K₁.imp).bind fun b₂ =>
      (Sep.find? inOne (Binds.kept keep K₁.exp K₂.imp) (Binds.kept keep K₂.exp K₁.imp)
        (Intf.link keep K₁ K₂).exp).bind fun exp =>
        (Sep.find? inSome (Binds.free K₂.exp K₁.imp) (Binds.free K₁.exp K₂.imp)
          (Intf.link keep K₁ K₂).imp).bind fun imp =>
          some ⟨Intf.link keep K₁ K₂, { b₁ := b₁, b₂ := b₂, exp := exp, imp := imp }⟩

end Link

end Sonatina
