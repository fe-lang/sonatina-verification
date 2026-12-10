import Sonatina.EvmLayout
import Sonatina.EvmSeparation
import Sonatina.EvmStructuralSound

/-!
# The storage of a layout and the heap of a storage

The relation of a layout to a storage (`Layout.Rel`) and the storage of a layout as a separating
conjunction (`Layout.Holds`) agree on a heap that has each key.

- `Layout.holds_of_rel`: for a checked layout, the heap of a storage in the relation of the
  layout to a state is a composition of the storage of the layout at the state and a frame.
- `Layout.rel_of_holds`: a heap with each key that is a composition of the storage of the layout
  at a state and a frame is in the relation of the layout to the state.
- `Layout.frame_of_holds`: two such heaps with one frame have the same word at each key that the
  layout does not own.

The heap of a conjunction over a list is a composition of the heaps of the elements
(`Heap.stars_of_parts`). The relation of the cells of the heap is the union of the relations of
the cells of the elements, so the statement composes: the cells of an array, the arrays, and the
slots are three uses of it.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-! ### Environments from membership -/

/-- A list has an environment of a family when the family has a value at each member. -/
theorem all_of_forall {α : Type} {P : α → Type} : ∀ (xs : List α),
    (∀ x ∈ xs, Nonempty (P x)) → Nonempty (All P xs)
  | [], _ => ⟨.nil⟩
  | x :: xs, h => by
      obtain ⟨px⟩ := h x List.mem_cons_self
      obtain ⟨rest⟩ := all_of_forall xs fun y hy => h y (List.mem_cons_of_mem _ hy)
      exact ⟨.cons px rest⟩

/-! ### Compositions of heaps by their cells -/

/-- A composition of two cells is the left cell when the left cell has an owner. -/
theorem join_of_left {α : Type} : ∀ {a b c : Option α}, PRSA.Join a b c → ∀ {v : α},
    a = some v → c = some v
  | none, _, _, _, _, h => nomatch h
  | some _, none, _, j, _, h => (Identity.toEq j).symm.trans h
  | some _, some _, _, j, _, _ => Empty.elim j

namespace Heap

/-- Two heaps compose into a third when, at each key, one of the two has no cell and the other
has the cell of the third. -/
theorem sep_of_cells {a b p : Heap Nat Nat}
    (h : ∀ k, (a k = none ∧ b k = p k) ∨ (b k = none ∧ a k = p k)) :
    Nonempty (PRSA.Sep a b p) :=
  ⟨fun k =>
    match a k, b k, p k, h k with
    | none, _, _, h => Identity.ofEq (h.elim (fun h => h.2) (fun h => h.1.trans h.2))
    | some _, none, _, h => Identity.ofEq (h.elim (fun h => nomatch h.1) (fun h => h.2))
    | some _, some _, _, h =>
        (h.elim (fun h => nomatch h.1) (fun h => nomatch h.1) : False).elim⟩

/-- Two heaps with no key in common compose into a heap that has the cells of the two. -/
theorem sep_of_disjoint (a b : Heap Nat Nat)
    (hdis : ∀ k c c', a k = some c → b k = some c' → False) :
    ∃ p : Heap Nat Nat, Nonempty (PRSA.Sep a b p) ∧
      ∀ k c, p k = some c ↔ a k = some c ∨ b k = some c := by
  refine ⟨fun k => (a k).or (b k), sep_of_cells fun k => ?_, fun k c => ?_⟩
  · show (a k = none ∧ b k = (a k).or (b k)) ∨ (b k = none ∧ a k = (a k).or (b k))
    cases ha : a k with
    | none => exact .inl ⟨rfl, by simp⟩
    | some c =>
      cases hb : b k with
      | none => exact .inr ⟨rfl, by simp⟩
      | some c' => exact (hdis k c c' ha hb).elim
  · show (a k).or (b k) = some c ↔ a k = some c ∨ b k = some c
    cases ha : a k with
    | none => simp
    | some c' =>
      cases hb : b k with
      | none => simp
      | some c'' => exact (hdis k c' c'' ha hb).elim

/-- The separating conjunction over a list has a heap when each element has a heap with its
condition, and no two elements at different positions have a key in common. The relation
`C x k c` is the cells of the heap of the element `x`: the key `k` has the word `c`. The cells
of the heap of the conjunction are the cells of the elements. -/
theorem stars_of_parts {X : Type} (P : X → Heap Nat Nat → Type) (C : X → Nat → Nat → Prop) :
    ∀ (xs : List X),
      (∀ x ∈ xs, ∃ q : Heap Nat Nat, Nonempty (P x q) ∧ ∀ k c, q k = some c ↔ C x k c) →
      xs.Pairwise (fun x y => ∀ k c c', C x k c → C y k c' → False) →
      ∃ p : Heap Nat Nat, Nonempty (Stars P xs p) ∧ ∀ k c, p k = some c ↔ ∃ x ∈ xs, C x k c
  | [], _, _ => ⟨fun _ => none, ⟨fun _ => .refl⟩, fun k c => by simp⟩
  | x :: xs, hP, hdis => by
      obtain ⟨q, ⟨px⟩, hq⟩ := hP x List.mem_cons_self
      obtain ⟨hx, hrest⟩ := List.pairwise_cons.mp hdis
      obtain ⟨p, ⟨rest⟩, hp⟩ :=
        stars_of_parts P C xs (fun y hy => hP y (List.mem_cons_of_mem _ hy)) hrest
      obtain ⟨r, ⟨σ⟩, hr⟩ := sep_of_disjoint q p fun k c c' hc hc' => by
        obtain ⟨y, hy, hyc⟩ := (hp k c').mp hc'
        exact hx y hy k c c' ((hq k c).mp hc) hyc
      refine ⟨r,
        ⟨(show PRSA.Star (P x) (Stars P xs) r from { px := px, sep := σ, qx := rest })⟩,
        fun k c => ?_⟩
      rw [hr, hq, hp]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- The heap with one key has the word of the key at the key, and no other cell. -/
theorem single_cell (i v k c : Nat) :
    PMap.single (A := fun _ : Nat => Nat) i v k = some c ↔ k = i ∧ c = v := by
  unfold PMap.single
  by_cases h : k = i
  · subst h
    simp [eq_comm]
  · simp [h]

end Heap

namespace Layout

/-! ### The keys of a checked layout -/

/-- A number is in the list of the numbers below a bound when it is below the bound. -/
theorem mem_indices {j : Nat} : ∀ {n : Nat}, j ∈ indices n ↔ j < n
  | 0 => by simp [indices]
  | n + 1 => by
      rw [indices, List.mem_cons, mem_indices (n := n)]
      constructor
      · rintro (rfl | h)
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt h
      · intro h
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
        · exact .inr h
        · exact .inl rfl

/-- No number is at two positions of the list of the numbers below a bound. -/
theorem indices_pairwise : ∀ (n : Nat), (indices n).Pairwise (fun a b => a ≠ b)
  | 0 => List.Pairwise.nil
  | n + 1 =>
      List.pairwise_cons.mpr
        ⟨fun _ hb => Nat.ne_of_gt (mem_indices.mp hb), indices_pairwise n⟩

/-- Two regions at different positions of a pairwise apart list have no key in common. -/
theorem pairwiseApart_pairwise : ∀ {xs : List (Nat × Nat)}, pairwiseApart xs = true →
    xs.Pairwise (fun a b => ∀ i j, i < a.2 → j < b.2 → a.1 + i ≠ b.1 + j)
  | [], _ => List.Pairwise.nil
  | a :: rest, h => by
      simp only [pairwiseApart, Bool.and_eq_true, List.all_eq_true] at h
      exact List.pairwise_cons.mpr
        ⟨fun b hb i j hi hj => apart_keys (h.1 b hb) hi hj, pairwiseApart_pairwise h.2⟩

/-- Two regions at different positions of the regions of a checked layout have no key in
common. -/
theorem ok_pairwise {L : Layout} (hok : L.ok = true) :
    (L.slots.map (fun k => (k, 1)) ++ L.arrays).Pairwise
      (fun a b : Nat × Nat => ∀ i j, i < a.2 → j < b.2 → a.1 + i ≠ b.1 + j) := by
  simp only [ok, Bool.and_eq_true] at hok
  exact pairwiseApart_pairwise hok.2

/-- No key is at two positions of the slots of a checked layout. -/
theorem ok_slots_pairwise {L : Layout} (hok : L.ok = true) :
    L.slots.Pairwise (fun a b => a ≠ b) := by
  have h := (List.pairwise_append.mp (ok_pairwise hok)).1
  rw [List.pairwise_map] at h
  exact h.imp fun hab e => hab 0 0 Nat.one_pos Nat.one_pos (by rw [e])

/-- Two arrays at different positions of a checked layout have no key in common. -/
theorem ok_arrays_pairwise {L : Layout} (hok : L.ok = true) :
    L.arrays.Pairwise (fun a b => ∀ i j, i < a.2 → j < b.2 → a.1 + i ≠ b.1 + j) :=
  (List.pairwise_append.mp (ok_pairwise hok)).2.1

/-! ### The heap of the storage of a layout -/

/-- An array has a heap with the words of its token: the key of each index below the length has
the word at the index, and the heap has no other cell. -/
theorem arrayAt_exists (s : State EvmPart) (bl : Nat × Nat) :
    ∃ p : Heap Nat Nat, Nonempty (ArrayAt s bl p) ∧
      ∀ k c, p k = some c ↔ ∃ j, j < bl.2 ∧ k = bl.1 + j ∧ c = s (.array bl.1 bl.2) j := by
  obtain ⟨p, hp, hc⟩ :=
    Heap.stars_of_parts (CellAt bl.1 (s (.array bl.1 bl.2)))
      (fun j k c => k = bl.1 + j ∧ c = s (.array bl.1 bl.2) j) (indices bl.2)
      (fun j _ =>
        ⟨PMap.single (A := fun _ : Nat => Nat) (bl.1 + j) (s (.array bl.1 bl.2) j),
          ⟨fun _ => .refl⟩, fun k c => Heap.single_cell _ _ k c⟩)
      ((indices_pairwise bl.2).imp fun hne _ _ _ h h' =>
        hne (Nat.add_left_cancel (h.1.symm.trans h'.1)))
  refine ⟨p, hp, fun k c => ?_⟩
  rw [hc]
  simp only [mem_indices]

/-- The arrays of a checked layout have a heap with the words of their tokens: the cells of the
heap are the cells of the arrays. -/
theorem arrays_exist {L : Layout} (hok : L.ok = true) (s : State EvmPart) :
    ∃ p : Heap Nat Nat, Nonempty (Stars (ArrayAt s) L.arrays p) ∧
      ∀ k c, p k = some c ↔
        ∃ bl ∈ L.arrays, ∃ j, j < bl.2 ∧ k = bl.1 + j ∧ c = s (.array bl.1 bl.2) j :=
  Heap.stars_of_parts (ArrayAt s)
    (fun bl k c => ∃ j, j < bl.2 ∧ k = bl.1 + j ∧ c = s (.array bl.1 bl.2) j) L.arrays
    (fun bl _ => arrayAt_exists s bl)
    ((ok_arrays_pairwise hok).imp fun hab _ _ _ ⟨i, hi, hki, _⟩ ⟨j, hj, hkj, _⟩ =>
      hab i j hi hj (hki.symm.trans hkj))

/-- The slots of a checked layout have a heap with the words of their tokens: the key of each
slot has the word of its token, and the heap has no other cell. -/
theorem slots_exist {L : Layout} (hok : L.ok = true) (s : State EvmPart) :
    ∃ p : Heap Nat Nat, Nonempty (Stars (SlotAt s) L.slots p) ∧
      ∀ k c, p k = some c ↔ k ∈ L.slots ∧ c = s (.slot k) := by
  obtain ⟨p, hp, hc⟩ :=
    Heap.stars_of_parts (SlotAt s) (fun x k c => k = x ∧ c = s (.slot x)) L.slots
      (fun x _ =>
        ⟨PMap.single (A := fun _ : Nat => Nat) x (s (.slot x)), ⟨fun _ => .refl⟩,
          fun k c => Heap.single_cell _ _ k c⟩)
      ((ok_slots_pairwise hok).imp fun hne _ _ _ h h' => hne (h.1.symm.trans h'.1))
  refine ⟨p, hp, fun k c => ?_⟩
  rw [hc]
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hk, rfl⟩
    exact ⟨k, hk, rfl, rfl⟩

/-- A checked layout has a heap with its storage at a state: the key of each slot and the key
of each index of each array have the word of the token, and the heap has no other cell. -/
theorem holds_exists {L : Layout} (hok : L.ok = true) (s : State EvmPart) :
    ∃ p : Heap Nat Nat, Nonempty (Holds L s p) ∧
      ∀ k c, p k = some c ↔
        (k ∈ L.slots ∧ c = s (.slot k)) ∨
          ∃ bl ∈ L.arrays, ∃ j, j < bl.2 ∧ k = bl.1 + j ∧ c = s (.array bl.1 bl.2) j := by
  obtain ⟨ps, ⟨slots⟩, hs⟩ := slots_exist hok s
  obtain ⟨pa, ⟨arrays⟩, ha⟩ := arrays_exist hok s
  obtain ⟨p, ⟨σ⟩, hp⟩ := Heap.sep_of_disjoint ps pa fun k c c' hc hc' => by
    obtain ⟨hk, _⟩ := (hs k c).mp hc
    obtain ⟨bl, hbl, j, hj, hkj, _⟩ := (ha k c').mp hc'
    exact ok_slot_array hok hk hbl hj hkj.symm
  refine ⟨p, ⟨(show PRSA.Star (Stars (SlotAt s) L.slots) (Stars (ArrayAt s) L.arrays) p from
    { px := slots, sep := σ, qx := arrays })⟩, fun k c => ?_⟩
  rw [hp, hs, ha]

/-! ### The cells of a heap with the storage of a layout -/

/-- A heap with the storage of a layout at a state has the word of the token at the key of each
slot. -/
theorem holds_slot {L : Layout} {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p)
    {k : Nat} (hk : k ∈ L.slots) : p k = some (s (.slot k)) := by
  obtain ⟨i⟩ := elem_of_mem hk
  exact join_of_left ((slotFocus i h).sep k) (Identity.toEq (slotFocus i h).px.cell)

/-- A heap with the storage of a layout at a state has the word of the token at the key of each
index of each array. -/
theorem holds_index {L : Layout} {s : State EvmPart} {p : Heap Nat Nat} (h : Holds L s p)
    {bl : Nat × Nat} (hbl : bl ∈ L.arrays) {j : Nat} (hj : j < bl.2) :
    p (bl.1 + j) = some (s (.array bl.1 bl.2) j) := by
  obtain ⟨base, len⟩ := bl
  obtain ⟨a⟩ := elem_of_mem hbl
  obtain ⟨e⟩ := elem_of_mem (mem_indices.mpr hj)
  exact join_of_left ((indexFocus a e h).sep (base + j))
    (Identity.toEq (indexFocus a e h).px.cell)

/-- A key that the layout does not own differs from the key of each slot and from each key of
each array. -/
theorem unowned_of_not_owns {L : Layout} {k : Nat} (h : ¬ L.Owns k) : Nonempty (Unowned L k) := by
  obtain ⟨slots⟩ := all_of_forall (P := fun x => Refute (k ≡ x)) L.slots fun x hx =>
    ⟨fun e => (h (.inl (Identity.toEq e ▸ hx))).elim⟩
  obtain ⟨arrays⟩ :=
    all_of_forall
      (P := fun bl : Nat × Nat => All (fun j => Refute (k ≡ bl.1 + j)) (indices bl.2)) L.arrays
      fun bl hbl =>
        all_of_forall (P := fun j => Refute (k ≡ bl.1 + j)) (indices bl.2) fun j hj =>
          ⟨fun e => (h (.inr ⟨bl, hbl, by
            rw [Identity.toEq e]
            exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (mem_indices.mp hj) _⟩⟩)).elim⟩
  exact ⟨(slots, arrays)⟩

/-! ### The relation of a layout and the storage of a layout -/

/-- For a checked layout, the heap of a storage in the relation of the layout to a state is a
composition of a heap with the storage of the layout at the state and a frame. -/
theorem holds_of_rel {L : Layout} (hok : L.ok = true) {s : State EvmPart} {σ : Nat → Nat}
    (h : L.Rel s σ) :
    ∃ f₀ : Heap Nat Nat,
      Nonempty (PRSA.Star (Layout.Holds L s) (fun r : Heap Nat Nat => r ≡ f₀) (Heap.total σ)) := by
  obtain ⟨p, ⟨holds⟩, hp⟩ := holds_exists hok s
  have word : ∀ k c, p k = some c → c = σ k := by
    intro k c hc
    rcases (hp k c).mp hc with ⟨hk, rfl⟩ | ⟨bl, hbl, j, hj, rfl, rfl⟩
    · exact h.1 k hk
    · exact h.2 bl hbl j hj
  obtain ⟨sep⟩ :=
    Heap.sep_of_cells (a := p)
      (b := fun k => match p k with
        | some _ => none
        | none => some (σ k))
      (p := Heap.total σ) fun k => by
        show (p k = none ∧ (match p k with
            | some _ => none
            | none => some (σ k)) = some (σ k)) ∨
          ((match p k with
            | some _ => none
            | none => some (σ k)) = none ∧ p k = some (σ k))
        cases hc : p k with
        | none => exact .inl ⟨rfl, rfl⟩
        | some c => exact .inr ⟨rfl, by rw [word k c hc]⟩
  exact ⟨_, ⟨{ px := holds, sep := sep, qx := .refl }⟩⟩

/-- A heap that is a composition of a heap with the storage of a layout at a state and a frame,
and that has each key with the word of a storage, gives the relation of the layout to the state
and the storage. -/
theorem rel_of_holds {L : Layout} {s : State EvmPart} {f₀ h : Heap Nat Nat} {σ : Nat → Nat}
    (hs : Nonempty (PRSA.Star (Layout.Holds L s) (fun r : Heap Nat Nat => r ≡ f₀) h))
    (ht : Heap.Total h σ) : L.Rel s σ := by
  obtain ⟨st⟩ := hs
  refine ⟨fun k hk => ?_, fun p hp i hi => ?_⟩
  · have cell := join_of_left (st.sep k) (holds_slot st.px hk)
    exact Option.some.inj (cell.symm.trans (ht k))
  · have cell := join_of_left (st.sep (p.1 + i)) (holds_index st.px hp hi)
    exact Option.some.inj (cell.symm.trans (ht (p.1 + i)))

/-- Two heaps that are compositions of a heap with the storage of a layout, at two states, and
one frame, and that have each key with the word of a storage, have the same word at each key
that the layout does not own. -/
theorem frame_of_holds {L : Layout} {s s' : State EvmPart} {f₀ h h' : Heap Nat Nat}
    {σ σ' : Nat → Nat}
    (hs : Nonempty (PRSA.Star (Layout.Holds L s) (fun r : Heap Nat Nat => r ≡ f₀) h))
    (ht : Heap.Total h σ)
    (hs' : Nonempty (PRSA.Star (Layout.Holds L s') (fun r : Heap Nat Nat => r ≡ f₀) h'))
    (ht' : Heap.Total h' σ') : ∀ k, ¬ L.Owns k → σ' k = σ k := by
  intro k hk
  obtain ⟨st⟩ := hs
  obtain ⟨st'⟩ := hs'
  obtain ⟨u⟩ := unowned_of_not_owns hk
  have cell : h k = f₀ k :=
    (Identity.toEq (Heap.frameCell st.sep (holdsFree st.px u))).trans
      (congrFun (Identity.toEq st.qx) k)
  have cell' : h' k = f₀ k :=
    (Identity.toEq (Heap.frameCell st'.sep (holdsFree st'.px u))).trans
      (congrFun (Identity.toEq st'.qx) k)
  exact Option.some.inj ((ht' k).symm.trans (cell'.trans (cell.symm.trans (ht k))))

end Layout

end Sonatina
