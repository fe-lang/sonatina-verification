import Prelude.Iso
import Prelude.Decision

/-!
# Positions and environments over lists

Type-valued positions and dependent environments over ordinary Lean lists. `Elem a xs` is a
position of `a` in the list `xs`, and `All P xs` is an environment: one value of `P x` for each
element `x` of `xs`.

## Implementation notes

Single-index functions on a position eliminate `Elem` by `casesOn` or `consCases` with an explicit
motive. `map`, `left`, `right`, `ofFilterMap`, and `ofFlatMap` build list suffixes bottom-up via
`ListElem` with an erased `Prop` equality field for linear runtime and zero proof-allocation
overhead, trading open-spine `.there` definitional reduction for explicit step equations
(`mapThere`, `leftThere`, `rightCons`). `All P xs` is defined recursively on `xs` as nested
products so indexing, mapping, and appending operate in linear time without retaining index fields.
-/

set_option autoImplicit false
set_option genInjectivity false

universe u v w z

namespace Prelude

/-- A position occupied by `a`; repeated occurrences have distinct witnesses. -/
inductive Elem {α : Type u} (a : α) : List α → Type u where
  /-- The first position. -/
  | here {xs : List α} : Elem a (a :: xs)
  /-- A position of the tail. -/
  | there {b : α} {xs : List α} : Elem a xs → Elem a (b :: xs)

namespace Elem

variable {α : Type u} {β : Type v} {a : α}

/-- The number of a position. -/
def toFin {xs : List α} (i : Elem a xs) : Fin xs.length :=
  Elem.casesOn (motive := fun xs _ => Fin xs.length) i ⟨0, Nat.zero_lt_succ _⟩
    (fun j => (toFin j).succ)

/-- Bottom-up position builder carrying an erased equality to the target list. -/
private structure ListElem {β : Type v} (y : β) (target : List β) where
  zs : List β
  eq : zs = target
  elem : Elem y zs

private theorem transportThere {b : α} {xs : List α} (i : Elem a xs) :
    {ys : List α} → (e : xs = ys) →
    (congrArg (b :: ·) e ▸ (Elem.there i : Elem a (b :: xs))) = .there (e ▸ i)
  | _, rfl => rfl

private def mapAux (f : α → β) : {xs : List α} → Elem a xs → ListElem (f a) (xs.map f)
  | _, i =>
      Elem.casesOn (motive := fun xs _ => ListElem (f a) (xs.map f)) i
        (fun {l} => ⟨f a :: l.map f, rfl, .here⟩)
        (fun {b _} j =>
          let res := mapAux f j
          ⟨f b :: res.zs, congrArg (f b :: ·) res.eq, .there res.elem⟩)

/-- The position of the value of a function, in the list of the values. -/
def map (f : α → β) {xs : List α} (i : Elem a xs) : Elem (f a) (xs.map f) :=
  let res := mapAux f i
  res.eq ▸ res.elem

/-- Stepping `map` over a tail position commutes with `.there`. -/
theorem mapThere {b : α} {xs : List α} (f : α → β) (j : Elem a xs) :
    map f (.there (b := b) j) = .there (map f j) :=
  let res := mapAux f j
  transportThere res.elem res.eq

/-- A position gives Lean's membership. -/
theorem toMem {xs : List α} (i : Elem a xs) : a ∈ xs := by
  induction i with
  | here => exact List.mem_cons_self
  | there _ ih => exact List.mem_cons_of_mem _ ih

private def leftAux (ys : List α) : {xs : List α} → Elem a xs → ListElem a (xs ++ ys)
  | _, i =>
      Elem.casesOn (motive := fun xs _ => ListElem a (xs ++ ys)) i
        (fun {l} => ⟨a :: (l ++ ys), rfl, .here⟩)
        (fun {b _} j =>
          let res := leftAux ys j
          ⟨b :: res.zs, congrArg (b :: ·) res.eq, .there res.elem⟩)

/-- A position of the first part of a concatenation. -/
def left {xs ys : List α} (i : Elem a xs) : Elem a (xs ++ ys) :=
  let res := leftAux ys i
  res.eq ▸ res.elem

/-- Stepping `left` over a tail position commutes with `.there`. -/
theorem leftThere {b : α} {xs ys : List α} (j : Elem a xs) :
    left (ys := ys) (.there (b := b) j) = .there (left j) :=
  let res := leftAux ys j
  transportThere res.elem res.eq

private def rightAux : (xs : List α) → {ys : List α} → Elem a ys → ListElem a (xs ++ ys)
  | [], ys, i => ⟨ys, rfl, i⟩
  | b :: xs, _, i =>
      let res := rightAux xs i
      ⟨b :: res.zs, congrArg (b :: ·) res.eq, .there res.elem⟩

/-- A position of the second part of a concatenation. -/
def right (xs : List α) {ys : List α} (i : Elem a ys) : Elem a (xs ++ ys) :=
  let res := rightAux xs i
  res.eq ▸ res.elem

/-- Stepping `right` over a prepended element commutes with `.there`. -/
theorem rightCons (b : α) (xs : List α) {ys : List α} (i : Elem a ys) :
    right (b :: xs) i = .there (right xs i) :=
  let res := rightAux xs i
  transportThere res.elem res.eq

/-- The type of the case analysis of a position, as a function of its list. -/
def ConsCases (a : α) (zs : List α) : Elem a zs → Type (max u (w + 1)) :=
  List.casesOn (motive := fun zs => Elem a zs → Type (max u (w + 1))) zs (fun _ => PUnit)
    (fun b xs i => (motive : (c : α) → Elem c (b :: xs) → Type w) → motive b .here →
      ((c : α) → (j : Elem c xs) → motive c (.there j)) → motive a i)

def consCasesOn {zs : List α} (i : Elem a zs) : ConsCases.{u, w} a zs i :=
  Elem.casesOn (motive := fun zs i => ConsCases.{u, w} a zs i) i
    (fun _ here _ => here) (fun j _ _ there => there a j)

/-- The case analysis of a position of a nonempty list. -/
def consCases {b : α} {xs : List α} {motive : (c : α) → Elem c (b :: xs) → Type w}
    (i : Elem a (b :: xs)) (here : motive b .here)
    (there : (c : α) → (j : Elem c xs) → motive c (.there j)) : motive a i :=
  consCasesOn.{u, w} i motive here there

/-- A position in the left part of `xs ++ ys`, carrying an erased equality to `i`. -/
structure InLeft (xs ys : List α) (i : Elem a (xs ++ ys)) where
  index : Elem a xs
  eq : i = index.left

/-- A position in the right part of `xs ++ ys`, carrying an erased equality to `i`. -/
structure InRight (xs ys : List α) (i : Elem a (xs ++ ys)) where
  index : Elem a ys
  eq : i = index.right xs

/-- A position of a concatenation is a position of the first part or a position of the second
part, with an erased equality to its image in the concatenation. -/
def split : (xs : List α) → {ys : List α} → {a : α} → (i : Elem a (xs ++ ys)) →
    InLeft xs ys i ⊕ InRight xs ys i
  | [], _, _, i => .inr ⟨i, rfl⟩
  | b :: xs, ys, _, i =>
      consCases
        (motive := fun c (i : Elem c ((b :: xs) ++ ys)) => InLeft (b :: xs) ys i ⊕ InRight (b :: xs) ys i)
        i (.inl ⟨.here, rfl⟩)
        (fun c j =>
          Sum.casesOn
            (motive := fun _ =>
              InLeft (b :: xs) ys (Elem.there (b := b) j : Elem c ((b :: xs) ++ ys)) ⊕
                InRight (b :: xs) ys (Elem.there (b := b) j : Elem c ((b :: xs) ++ ys)))
            (split xs j)
            (fun found =>
              .inl ⟨.there found.index, (congrArg Elem.there found.eq).trans (leftThere found.index).symm⟩)
            (fun found =>
              .inr ⟨found.index, (congrArg Elem.there found.eq).trans (rightCons b xs found.index).symm⟩))

/-- A position of a nonempty list is the first position (with equality of the elements)
or a position of the tail. -/
def uncons {b : α} {xs : List α} (i : Elem a (b :: xs)) : PLift (a = b) ⊕ Elem a xs :=
  consCases (motive := fun c (_ : Elem c (b :: xs)) => PLift (c = b) ⊕ Elem c xs) i (.inl ⟨rfl⟩)
    (fun _ j => .inr j)

/-- A value of each type or proposition from a position of the empty list. -/
def ofNil {β : Sort w} (i : Elem a ([] : List α)) : β :=
  nomatch i

private theorem transportSplitInr {b : α} {xs ys : List α} (i : Elem a ys) :
    {v : Elem a ((b :: xs) ++ ys)} → (p : i.right (b :: xs) = v) →
    Eq.rec (motive := fun z _ => InLeft (b :: xs) ys z ⊕ InRight (b :: xs) ys z)
      (Sum.inr ⟨i, p.symm⟩ : InLeft (b :: xs) ys v ⊕ InRight (b :: xs) ys v) p.symm =
      (Sum.inr ⟨i, rfl⟩ : InLeft (b :: xs) ys (i.right (b :: xs)) ⊕ InRight (b :: xs) ys (i.right (b :: xs)))
  | _, rfl => rfl

/-- The part of a position of the second part of a concatenation is that position. -/
theorem splitRight : (xs : List α) → {ys : List α} → {a : α} → (i : Elem a ys) →
    split xs (i.right xs) = .inr ⟨i, rfl⟩
  | [], _, _, _ => rfl
  | b :: xs, ys, a, i => by
      let F (k : Elem a ((b :: xs) ++ ys)) := InLeft (b :: xs) ys k ⊕ InRight (b :: xs) ys k
      have e : i.right (b :: xs) = .there (i.right xs) := rightCons b xs i
      have step1 : split (b :: xs) (i.right (b :: xs)) =
          Eq.rec (motive := fun z _ => F z) (split (b :: xs) (.there (i.right xs))) e.symm :=
        Eq.rec (motive := fun k q =>
          split (b :: xs) (i.right (b :: xs)) = Eq.rec (motive := fun z _ => F z) (split (b :: xs) k) q.symm)
          rfl e
      have step2 : split (b :: xs) (.there (i.right xs)) = .inr ⟨i, e.symm⟩ := by
        change Sum.casesOn (motive := fun _ => F (.there (i.right xs))) (split xs (i.right xs)) _ _ = _
        rw [splitRight xs i]
      exact step1.trans ((congrArg (fun z => Eq.rec (motive := fun w _ => F w) z e.symm) step2).trans
        (transportSplitInr i e))

private def ofFilterMapBranch {f : α → Option β} {y : β} (l : List α)
    {ys : List β} (e : ys = l.filterMap f) (elem : Elem y ys) :
    (o : Option β) →
      ListElem y (match o with | none => l.filterMap f | some b' => b' :: l.filterMap f)
  | none => ⟨ys, e, elem⟩
  | some b' => ⟨b' :: ys, congrArg (b' :: ·) e, .there elem⟩

private def ofFilterMapEq {f : α → Option β} {y : β} (a : α) (l : List α)
    (res : ListElem y (match f a with | none => l.filterMap f | some b => b :: l.filterMap f)) :
    ListElem y ((a :: l).filterMap f) :=
  res

private def ofFilterMapAux {f : α → Option β} {x : α} {y : β} :
    {xs : List α} → Elem x xs → f x = some y → ListElem y (xs.filterMap f)
  | _, i, q =>
      Elem.casesOn
        (motive := fun xs _ => f x = some y → ListElem y (xs.filterMap f))
        i
        (fun {l} q =>
          let tail := l.filterMap f
          ofFilterMapEq x l
            ⟨y :: tail,
              by rw [q],
              .here⟩)
        (fun {b l} j q =>
          let res := ofFilterMapAux j q
          ofFilterMapEq b l (ofFilterMapBranch l res.eq res.elem (f b)))
        q

/-- A position of an element `x` of a list gives a position of its value in the list of the
values of a partial function, from `f x = some y`. -/
def ofFilterMap {f : α → Option β} {x : α} {y : β} {xs : List α} (i : Elem x xs)
    (q : f x = some y) : Elem y (xs.filterMap f) :=
  let res := ofFilterMapAux i q
  res.eq ▸ res.elem

private def ofFlatMapAux {f : α → List β} {x : α} {y : β} :
    {xs : List α} → Elem x xs → Elem y (f x) → ListElem y (xs.flatMap f)
  | _, i, j =>
      Elem.casesOn
        (motive := fun xs _ => Elem y (f x) → ListElem y (xs.flatMap f))
        i
        (fun {l} j => leftAux (l.flatMap f) j)
        (fun {b _} k j =>
          let res := ofFlatMapAux k j
          let ext := rightAux (f b) res.elem
          ⟨ext.zs, ext.eq.trans (congrArg (f b ++ ·) res.eq), ext.elem⟩)
        j

/-- A position of an element of a list and a position in its list of values give a position in
the concatenation of the lists of values. -/
def ofFlatMap {f : α → List β} {x : α} {y : β} {xs : List α} (i : Elem x xs)
    (j : Elem y (f x)) : Elem y (xs.flatMap f) :=
  let res := ofFlatMapAux i j
  res.eq ▸ res.elem

/-- Two lists have the same elements, each the same number of times: the positions of each
element in the two lists correspond, with the two round trips. -/
abbrev Same (xs ys : List α) : Type u := (x : α) → Iso (Elem x xs) (Elem x ys)

namespace Same

protected def refl (xs : List α) : Same xs xs := fun _ => Iso.refl _

def symm {xs ys : List α} (s : Same xs ys) : Same ys xs := fun x => (s x).symm

def trans {xs ys zs : List α} (s : Same xs ys) (t : Same ys zs) : Same xs zs :=
  fun x => (s x).trans (t x)

def ofEq {xs ys : List α} (p : xs = ys) : Same xs ys :=
  p ▸ Same.refl xs

/-- A map of the positions of the tails, as a map of the positions of the lists with one more
element at the front. -/
def consTo {xs ys : List α} (p : α) (f : (x : α) → Elem x xs → Elem x ys) {x : α}
    (i : Elem x (p :: xs)) : Elem x (p :: ys) :=
  consCases (motive := fun c _ => Elem c (p :: ys)) i .here (fun c j => .there (f c j))

theorem consRound {xs ys : List α} (p : α) (f : (x : α) → Elem x xs → Elem x ys)
    (g : (x : α) → Elem x ys → Elem x xs) (round : ∀ (x : α) (i : Elem x xs), g x (f x i) = i)
    {x : α} (i : Elem x (p :: xs)) : consTo p g (consTo p f i) = i := by
  cases i with
  | here => rfl
  | there j => exact congrArg Elem.there (round _ j)

/-- One more element at the front of the two lists. -/
def cons {xs ys : List α} (p : α) (s : Same xs ys) : Same (p :: xs) (p :: ys) := fun _ =>
  ⟨consTo p (fun x => (s x).to), consTo p (fun x => (s x).inv),
    consRound p (fun x => (s x).to) (fun x => (s x).inv) (fun x => (s x).invTo),
    consRound p (fun x => (s x).inv) (fun x => (s x).to) (fun x => (s x).toInv)⟩

/-- A position of a list, in the list with its first two elements in the other order. -/
def swapTo (p q : α) (t : List α) {x : α} (i : Elem x (p :: q :: t)) : Elem x (q :: p :: t) :=
  consCases (motive := fun c _ => Elem c (q :: p :: t)) i (.there .here)
    (fun _ j =>
      consCases (motive := fun c _ => Elem c (q :: p :: t)) j .here (fun _ k => .there (.there k)))

theorem swapRound (p q : α) (t : List α) {x : α} (i : Elem x (p :: q :: t)) :
    swapTo q p t (swapTo p q t i) = i := by
  cases i with
  | here => rfl
  | there j =>
      cases j with
      | here => rfl
      | there _ => rfl

/-- The first two elements in the other order. -/
def swap (p q : α) (t : List α) : Same (p :: q :: t) (q :: p :: t) := fun _ =>
  ⟨swapTo p q t, swapTo q p t, swapRound p q t, swapRound q p t⟩

end Same

/-- A position of an element in a list, or the evidence that the list has no such position. -/
def find [DecidableEq α] (a : α) : (xs : List α) → Dec (Elem a xs)
  | [] => .no (fun i => ofNil i)
  | b :: xs =>
      if same : a = b then
        .yes (same ▸ .here)
      else
        match find a xs with
        | .yes i => .yes (.there i)
        | .no absent =>
            .no (fun i =>
              match uncons i with
              | .inl eq => (same eq.down).elim
              | .inr j => absent j)

/-- The type with a value at the first position only. -/
def IsHere {b : α} {xs : List α} (i : Elem a (b :: xs)) : Type :=
  consCases (motive := fun _ _ => Type) i Unit (fun _ _ => Empty)

/-- The position of the tail, for each position after the first position. -/
def back {b : α} {xs : List α} (i : Elem a (b :: xs)) : Option (Elem a xs) :=
  consCases (motive := fun c _ => Option (Elem c xs)) i none (fun _ j => some j)

private theorem hereNeThere {xs : List α} {j : Elem a xs} (p : Elem.here = Elem.there j) : False :=
  nomatch (@Eq.rec (Elem a (a :: xs)) Elem.here (fun k _ => IsHere k) () (Elem.there j) p)

/-- Decidable equality of two positions of one element. -/
def decide : {xs : List α} → (i j : Elem a xs) → Decidable (i = j)
  | _, .here, .here => isTrue rfl
  | _, .here, .there _ => isFalse hereNeThere
  | _, .there _, .here => isFalse (fun p => hereNeThere p.symm)
  | _, .there i, .there j =>
      match decide i j with
      | isTrue h => isTrue (congrArg Elem.there h)
      | isFalse ne => isFalse (fun p => ne (Option.some.inj (congrArg back p)))

instance {xs : List α} : DecidableEq (Elem a xs) := decide

/-- Two positions of one element with one number are one position. -/
theorem sameNumber : {xs : List α} → (i j : Elem a xs) → i.toFin.val = j.toFin.val → i = j
  | _, .here, .here, _ => rfl
  | _, .here, .there _, p => nomatch p
  | _, .there _, .here, p => nomatch p
  | _, .there i, .there j, p => congrArg Elem.there (sameNumber i j (Nat.succ.inj p))

/-- No element of a list has two positions. -/
def Distinct (xs : List α) : Prop := ∀ (x : α) (i j : Elem x xs), i = j

/-- The empty list has no element at two positions. -/
theorem Distinct.nil : Distinct ([] : List α) :=
  fun _ i => i.ofNil

/-- The tail of a list with no element at two positions has no element at two positions. -/
theorem Distinct.tail {b : α} {xs : List α} (d : Distinct (b :: xs)) : Distinct xs :=
  fun x i j => Option.some.inj (congrArg back (d x (.there i) (.there j)))

/-- The first element of a list with no element at two positions has no position in the
tail. -/
theorem Distinct.fresh {b : α} {xs : List α} (d : Distinct (b :: xs)) (i : Elem b xs) : False :=
  hereNeThere (d b .here (.there i))

/-- A list with one more first element has no element at two positions, when its tail has none
and the first element has no position in the tail. -/
theorem Distinct.cons {b : α} {xs : List α} (tail : Distinct xs) (fresh : Elem b xs → False) :
    Distinct (b :: xs) :=
  fun x i j =>
    match x, i, j with
    | _, .here, .here => rfl
    | _, .here, .there j => (fresh j).elim
    | _, .there i, .here => (fresh i).elim
    | _, .there i, .there j => congrArg Elem.there (tail _ i j)

end Elem

/-- One value of `P a` for each element `a` of a list, stored as right-nested products without
retaining runtime index fields. -/
def All {α : Type u} (P : α → Type v) : List α → Type v
  | [] => PUnit.{v + 1}
  | a :: xs => P a × All P xs

namespace All

variable {α : Type u} {P : α → Type v} {Q : α → Type w} {R : α → Type z}

/-- The empty environment. -/
abbrev nil : All P [] := PUnit.unit

/-- Prepend a value to an environment. -/
abbrev cons {a : α} {xs : List α} (x : P a) (rest : All P xs) : All P (a :: xs) :=
  (x, rest)

/-- The first value of an environment of a nonempty list. -/
def head {a : α} {xs : List α} (env : All P (a :: xs)) : P a :=
  env.1

/-- The other values of an environment of a nonempty list. -/
def tail {a : α} {xs : List α} (env : All P (a :: xs)) : All P xs :=
  env.2

/-- The value at a position. -/
def lookup {a : α} {xs : List α} (env : All P xs) (i : Elem a xs) : P a :=
  Elem.casesOn (motive := fun xs _ => All P xs → P a) i (fun env => env.1)
    (fun j env => lookup env.2 j) env

/-- The environment with the value of a function at each value. -/
def map (f : (a : α) → P a → Q a) : {xs : List α} → All P xs → All Q xs
  | [], _ => .nil
  | _ :: _, env => (f _ env.1, map f env.2)

/-- The concatenation of two environments. -/
def append : {xs ys : List α} → All P xs → All P ys → All P (xs ++ ys)
  | [], _, _, y => y
  | _ :: _, _, x, y => (x.1, append x.2 y)

/-- Split an environment over a concatenated list. -/
def split : (xs : List α) → {ys : List α} → All P (xs ++ ys) → All P xs × All P ys
  | [], _, env => (.nil, env)
  | _ :: xs, _, env =>
      let rest := split xs env.2
      ((env.1, rest.1), rest.2)

/-- The concatenation of an environment of one value and an environment. -/
theorem appendOne {a : α} {xs : List α} (x : All P [a]) (env : All P xs) :
    (x.append env : All P (a :: xs)) = .cons x.head env :=
  rfl

/-- The environment with a new value at one position. -/
def set {a : α} {xs : List α} (env : All P xs) (i : Elem a xs) (x : P a) : All P xs :=
  Elem.casesOn (motive := fun xs _ => All P xs → All P xs) i (fun env => (x, env.2))
    (fun j env => (env.1, set env.2 j x)) env

/-- Splitting a concatenated environment recovers its two halves. -/
theorem splitAppend : {xs ys : List α} → (x : All P xs) → (y : All P ys) →
    (x.append y).split xs = (x, y)
  | [], _, PUnit.unit, _ => rfl
  | _ :: xs, ys, x, y =>
      congrArg (fun rest : All P xs × All P ys => ((x.1, rest.1), rest.2))
        (splitAppend x.2 y)

/-- Concatenating the two halves of a split environment recovers the original environment. -/
theorem appendSplit : {xs ys : List α} → (z : All P (xs ++ ys)) →
    (z.split xs).1.append (z.split xs).2 = z
  | [], _, _ => rfl
  | _ :: _, _, z => congrArg (All.cons z.1) (appendSplit z.2)

/-- Looking up at the updated position returns the new value. -/
theorem lookupSetSame {a : α} {xs : List α} (x : All P xs) (i : Elem a xs) (v : P a) :
    (x.set i v).lookup i = v := by
  induction i with
  | here => rfl
  | there j ih => exact ih x.2

/-- The table of a function of the positions: the environment with its value at each
position. -/
def tabulate : (xs : List α) → ((a : α) → Elem a xs → P a) → All P xs
  | [], _ => .nil
  | a :: xs, f => (f a .here, tabulate xs (fun b i => f b (.there i)))

/-- The value of a table at a position is the value of its function. -/
theorem lookupTabulate {a : α} {xs : List α} (f : (a : α) → Elem a xs → P a) (i : Elem a xs) :
    (tabulate xs f).lookup i = f a i := by
  induction i with
  | here => rfl
  | there j ih => exact ih (fun b k => f b (.there k))

/-- The value of a map at a position. -/
theorem lookupMap (f : (a : α) → P a → Q a) {a : α} {xs : List α} (x : All P xs)
    (i : Elem a xs) : (x.map f).lookup i = f a (x.lookup i) := by
  induction i with
  | here => rfl
  | there j ih => exact ih x.2

/-- The value at a position of the first part of a concatenation. -/
theorem lookupLeft {a : α} {xs ys : List α} (x : All P xs) (y : All P ys) (i : Elem a xs) :
    (x.append y).lookup i.left = x.lookup i := by
  induction i with
  | here => rfl
  | there j ih =>
      exact (congrArg (x.append y).lookup (Elem.leftThere j)).trans (ih x.2)

/-- The value at a position of the second part of a concatenation. -/
theorem lookupRight : {xs ys : List α} → (x : All P xs) → (y : All P ys) → {a : α} →
    (i : Elem a ys) → (x.append y).lookup (i.right xs) = y.lookup i
  | [], _, _, _, _, _ => rfl
  | b :: xs, _, x, y, _, i =>
      (congrArg (x.append y).lookup (Elem.rightCons b xs i)).trans (lookupRight x.2 y i)

/-- Two functions that agree at each value give the same map. -/
theorem mapCongr {f g : (a : α) → P a → Q a} (same : ∀ (a : α) (x : P a), f a x = g a x) :
    {xs : List α} → (x : All P xs) → x.map f = x.map g
  | [], _ => rfl
  | _ :: _, x => by
      show (f _ x.1, x.2.map f) = (g _ x.1, x.2.map g)
      rw [same _ x.1, mapCongr same x.2]

/-- The map of a map is the map by the composite of the two functions. -/
theorem mapMap (f : (a : α) → P a → Q a) (g : (a : α) → Q a → R a) :
    {xs : List α} → (x : All P xs) → (x.map f).map g = x.map (fun a p => g a (f a p))
  | [], _ => rfl
  | _ :: _, x => congrArg (All.cons _) (mapMap f g x.2)

/-- The map by the function that returns each value. -/
theorem mapId : {xs : List α} → (x : All P xs) → x.map (fun _ v => v) = x
  | [], PUnit.unit => rfl
  | _ :: _, x => congrArg (All.cons _) (mapId x.2)

/-- Two functions that agree at each position give the same table. -/
theorem tabulateCongr : (xs : List α) → {f g : (a : α) → Elem a xs → P a} →
    (∀ (a : α) (i : Elem a xs), f a i = g a i) → tabulate xs f = tabulate xs g
  | [], _, _, _ => rfl
  | b :: xs, _, _, same => by
      show ( _ , tabulate xs _) = ( _ , tabulate xs _)
      rw [same b .here, tabulateCongr xs (fun c i => same c (.there i))]

/-- The map of a table. -/
theorem mapTabulate (g : (a : α) → P a → Q a) :
    (xs : List α) → (f : (a : α) → Elem a xs → P a) →
      (tabulate xs f).map g = tabulate xs (fun a i => g a (f a i))
  | [], _ => rfl
  | _ :: xs, f => congrArg (All.cons _) (mapTabulate g xs (fun b i => f b (.there i)))

/-- The table of a concatenation has the table of each part. -/
theorem tabulateAppend : (xs : List α) → {ys : List α} → (f : (a : α) → Elem a (xs ++ ys) → P a) →
    tabulate (xs ++ ys) f =
      (tabulate xs (fun a i => f a i.left)).append (tabulate ys (fun a i => f a (i.right xs)))
  | [], _, _ => rfl
  | b :: xs, ys, f => by
      have ih := tabulateAppend xs (ys := ys) (fun c i => f c (.there i))
      have tailLeft :=
        tabulateCongr xs (fun c j => congrArg (f c) (Elem.leftThere (b := b) j).symm)
      have tailRight :=
        tabulateCongr ys (fun c j => congrArg (f c) (Elem.rightCons b xs j).symm)
      show (f b .here, tabulate (xs ++ ys) (fun c i => f c (.there i))) =
        (f b .here, (tabulate xs (fun c i => f c i.there.left)).append
          (tabulate ys (fun c i => f c (i.right (b :: xs)))))
      rw [ih, tailLeft, tailRight]

/-- The map of a concatenation is the concatenation of the maps. -/
theorem mapAppend (f : (a : α) → P a → Q a) : {xs ys : List α} → (x : All P xs) → (y : All P ys) →
    (x.append y).map f = (x.map f).append (y.map f)
  | [], _, _, _ => rfl
  | _ :: _, _, x, y => congrArg (All.cons _) (mapAppend f x.2 y)

/-- The values at a list of positions. A position can occur more than once, and a position
can be absent. -/
def select {xs ys : List α} (env : All P xs) (positions : All (fun a => Elem a xs) ys) :
    All P ys :=
  positions.map (fun _ i => env.lookup i)

/-- The selection at a concatenation of two lists of positions. -/
theorem selectAppend {xs ys zs : List α} (env : All P xs) (first : All (fun a => Elem a xs) ys)
    (second : All (fun a => Elem a xs) zs) :
    env.select (first.append second) = (env.select first).append (env.select second) :=
  mapAppend _ first second

/-- The selection at selected positions is the selection of the selection. -/
theorem selectSelect {xs ys zs : List α} (env : All P xs) (first : All (fun a => Elem a xs) ys)
    (second : All (fun a => Elem a ys) zs) :
    env.select (first.select second) = (env.select first).select second :=
  (mapMap _ _ second).trans
    (mapCongr (fun _ i => (lookupMap (fun _ j => env.lookup j) first i).symm) second)

/-- A table of positions selects `y` when the value at each of its positions is the value of
`y`. -/
theorem selectTabulate {xs : List α} (env : All P xs) : {ys : List α} → (y : All P ys) →
    (f : (a : α) → Elem a ys → Elem a xs) →
    (∀ (a : α) (i : Elem a ys), env.lookup (f a i) = y.lookup i) →
    env.select (tabulate ys f) = y
  | [], PUnit.unit, _, _ => rfl
  | _ :: _, y, f, same => by
      show (env.lookup (f _ .here), env.select (tabulate _ _)) = (y.lookup .here, y.2)
      rw [same _ .here, selectTabulate env y.2 (fun b i => f b (.there i)) (fun b i => same b (.there i))]

/-- A selection is a table, when the value at each of its positions is the value of the
table. -/
theorem selectValues {xs : List α} (env : All P xs) : {ys : List α} →
    (positions : All (fun a => Elem a xs) ys) → (f : (a : α) → Elem a ys → P a) →
    (∀ (a : α) (i : Elem a ys), env.lookup (positions.lookup i) = f a i) →
    env.select positions = tabulate ys f
  | [], _, _, _ => rfl
  | _ :: _, positions, f, same => by
      show (env.lookup (positions.lookup .here), env.select positions.2) = (f _ .here, tabulate _ _)
      rw [same _ .here, selectValues env positions.2 (fun b i => f b (.there i)) (fun b i => same b (.there i))]

/-- The values at the image of a list, from a function of the values over the function of the
elements. -/
def image {β : Type w} {T : β → Type z} (f : α → β) (g : (a : α) → P a → T (f a)) :
    {xs : List α} → All P xs → All T (xs.map f)
  | [], _ => .nil
  | _ :: _, x => (g _ x.1, image f g x.2)

/-- Short-circuiting decision of the equality of two environments, from the decision at each
element. -/
def decide (dec : (a : α) → DecidableEq (P a)) :
    {xs : List α} → (x y : All P xs) → Decidable (x = y)
  | [], PUnit.unit, PUnit.unit => isTrue rfl
  | _ :: _, x, y =>
      match dec _ x.1 y.1 with
      | isFalse ne => isFalse (fun p => ne (congrArg Prod.fst p))
      | isTrue px =>
          match decide dec x.2 y.2 with
          | isFalse ne => isFalse (fun p => ne (congrArg Prod.snd p))
          | isTrue pxs => isTrue (congr (congrArg Prod.mk px) pxs)

end All

end Prelude
