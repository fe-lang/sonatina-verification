import Sonatina.EvmOps
import Sonatina.Wiring

/-!
# The storage layout of a program of the EVM signature

A `Layout` is the list of the storage slots and of the storage arrays of a program.
`Layout.ok` is the check of a layout: each key is a word, and no two regions have a key in
common. `Layout.covers` says that the layout has the slot or the array of an operation, and
`Layout.coversDiagram` says this for each operation of a diagram.

`Layout.Rel` relates a state of the tokens to a storage: the token of a slot has the word of
the storage at its key, and the token of an array has the words of the storage from its base.
`Layout.Owns` is the keys of a layout: the keys of its slots and the keys of its arrays.
-/

set_option autoImplicit false

namespace Sonatina

/-- The storage layout of a program: the keys of its slots, and the base and the length of
each of its arrays. -/
structure Layout where
  /-- The keys of the slots. -/
  slots : List Nat
  /-- The base and the length of each array. -/
  arrays : List (Nat × Nat)

namespace Layout

/-- Two regions of the storage, each with a first key and a length, have no key in common. -/
def apart (a b : Nat × Nat) : Bool :=
  decide (a.2 = 0 ∨ b.2 = 0 ∨ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1)

/-- Each two regions at different positions of a list have no key in common. -/
def pairwiseApart : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => rest.all (apart a) && pairwiseApart rest

/-- The regions of a layout: the key of each slot, and the keys of each array from its base. -/
def regions (L : Layout) : List (Nat × Nat) :=
  L.slots.map (fun k => (k, 1)) ++ L.arrays

/-- The check of a layout: the key of each slot is a word, each array ends at a key that is at
most `2 ^ 256` and has a length that is a word, and the regions are pairwise apart. -/
def ok (L : Layout) : Bool :=
  L.slots.all (fun k => decide (k < wordMod))
    && L.arrays.all (fun p => decide (p.1 + p.2 ≤ wordMod) && decide (p.2 < wordMod))
    && pairwiseApart L.regions

/-- The layout has the slot or the array of the operation. An operation that is not on the
storage has no condition. -/
def covers (L : Layout) : EvmOp → Bool
  | .const _ => true
  | .add => true
  | .sub => true
  | .mul => true
  | .div => true
  | .mod => true
  | .eq => true
  | .lt => true
  | .gt => true
  | .isZero => true
  | .callvalue => true
  | .sload k => L.slots.contains k
  | .sstore k => L.slots.contains k
  | .aload base len => L.arrays.contains (base, len)
  | .astore base len => L.arrays.contains (base, len)
  | .assertNonZero => true

/-- The layout has the slot or the array of the operation of a box. -/
def coversKind (L : Layout) : BoxKind evmSig → Bool
  | .op o => L.covers o
  | .branch _ => true

/-- The layout has the slot or the array of each storage operation of the boxes of a
diagram. -/
def coversDiagram (L : Layout) (w : WiringDiagram evmSig) : Bool :=
  w.boxes.all fun bspec => L.coversKind bspec.kind

/-- The relation of a state and a storage of the machine: the token of each slot of the layout
has the word of the storage at its key, and the token of each array of the layout has, at each
index below its length, the word of the storage at the key `base + index`. -/
def Rel (L : Layout) (s : State EvmPart) (σ : Nat → Nat) : Prop :=
  (∀ k ∈ L.slots, s (.slot k) = σ k) ∧
    ∀ p ∈ L.arrays, ∀ i, i < p.2 → s (.array p.1 p.2) i = σ (p.1 + i)

/-- The layout owns a key of the storage: the key of one of its slots, or a key of one of its
arrays, from the base of the array to the key before its end. -/
def Owns (L : Layout) (k : Nat) : Prop :=
  k ∈ L.slots ∨ ∃ p ∈ L.arrays, p.1 ≤ k ∧ k < p.1 + p.2

/-- Two regions that are apart have no key in common. -/
theorem apart_keys {a b : Nat × Nat} (h : apart a b = true) {i j : Nat} (hi : i < a.2)
    (hj : j < b.2) : a.1 + i ≠ b.1 + j := by
  have h' : a.2 = 0 ∨ b.2 = 0 ∨ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 := of_decide_eq_true h
  omega

/-- Two different regions of a pairwise apart list have no key in common. -/
theorem pairwiseApart_keys : ∀ {xs : List (Nat × Nat)}, pairwiseApart xs = true →
    ∀ {a b : Nat × Nat}, a ∈ xs → b ∈ xs → a ≠ b → ∀ {i j : Nat}, i < a.2 → j < b.2 →
      a.1 + i ≠ b.1 + j
  | [], _, _, _, ha, _, _, _, _, _, _ => by cases ha
  | x :: xs, h, a, b, ha, hb, hne, i, j, hi, hj => by
      simp only [pairwiseApart, Bool.and_eq_true, List.all_eq_true] at h
      cases List.mem_cons.mp ha with
      | inl hax =>
        cases List.mem_cons.mp hb with
        | inl hbx => exact absurd (hax.trans hbx.symm) hne
        | inr hbxs =>
          subst hax
          exact apart_keys (h.1 b hbxs) hi hj
      | inr haxs =>
        cases List.mem_cons.mp hb with
        | inl hbx =>
          subst hbx
          exact fun heq => apart_keys (h.1 a haxs) hj hi heq.symm
        | inr hbxs => exact pairwiseApart_keys h.2 haxs hbxs hne hi hj

/-- A region of the first part and a region of the second part of a pairwise apart list have
no key in common. -/
theorem pairwiseApart_append_keys : ∀ {xs ys : List (Nat × Nat)},
    pairwiseApart (xs ++ ys) = true → ∀ {a b : Nat × Nat}, a ∈ xs → b ∈ ys →
      ∀ {i j : Nat}, i < a.2 → j < b.2 → a.1 + i ≠ b.1 + j
  | [], _, _, _, _, ha, _, _, _, _, _ => by cases ha
  | x :: xs, ys, h, a, b, ha, hb, i, j, hi, hj => by
      simp only [List.cons_append, pairwiseApart, Bool.and_eq_true, List.all_eq_true] at h
      cases List.mem_cons.mp ha with
      | inl hax =>
        subst hax
        exact apart_keys (h.1 b (List.mem_append_right _ hb)) hi hj
      | inr haxs => exact pairwiseApart_append_keys h.2 haxs hb hi hj

/-- The second part of a pairwise apart list is pairwise apart. -/
theorem pairwiseApart_right : ∀ {xs ys : List (Nat × Nat)},
    pairwiseApart (xs ++ ys) = true → pairwiseApart ys = true
  | [], _, h => h
  | _ :: xs, ys, h => by
      simp only [List.cons_append, pairwiseApart, Bool.and_eq_true] at h
      exact pairwiseApart_right (xs := xs) h.2

section Checks

variable {L : Layout}

/-- The key of a slot of a checked layout is a word. -/
theorem ok_slot (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) : k < wordMod := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  exact hok.1.1 k hk

/-- An array of a checked layout ends at a key that is at most `2 ^ 256`, and its length is a
word. -/
theorem ok_array (hok : L.ok = true) {p : Nat × Nat} (hp : p ∈ L.arrays) :
    p.1 + p.2 ≤ wordMod ∧ p.2 < wordMod := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hok
  exact hok.1.2 p hp

/-- No key of an array of a checked layout is the key of a slot. -/
theorem ok_slot_array (hok : L.ok = true) {k : Nat} (hk : k ∈ L.slots) {p : Nat × Nat}
    (hp : p ∈ L.arrays) {i : Nat} (hi : i < p.2) : p.1 + i ≠ k := by
  simp only [ok, Bool.and_eq_true] at hok
  have h := pairwiseApart_append_keys (a := (k, 1)) (b := p) (i := 0) (j := i) hok.2
    (List.mem_map.mpr ⟨k, hk, rfl⟩) hp Nat.one_pos hi
  exact fun heq => h heq.symm

/-- Two different arrays of a checked layout have no key in common. -/
theorem ok_array_array (hok : L.ok = true) {p q : Nat × Nat} (hp : p ∈ L.arrays)
    (hq : q ∈ L.arrays) (hne : p ≠ q) {i j : Nat} (hi : i < p.2) (hj : j < q.2) :
    p.1 + i ≠ q.1 + j := by
  simp only [ok, Bool.and_eq_true] at hok
  exact pairwiseApart_keys (pairwiseApart_right hok.2) hp hq hne hi hj

end Checks

end Layout

end Sonatina
