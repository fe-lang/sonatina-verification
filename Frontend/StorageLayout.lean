import Frontend.Stele
import Sonatina.EvmLowerSound

/-!
# The storage layout of a Stele contract

`layoutOf places` is the `Layout` of the places of the storage variables of a contract: the
key of each slot, and the base and the length of each array. `placesSize places` is the number
of the storage keys of the places.

The places of `elabLayout k` follow one another from the key `k`, as in the storage layout of
Solidity for the types `uint256` and `uint256[n]`: each region of the layout is between `k`
and the end of the storage, and two regions have no key in common (`elabLayout_sequential`).
So the layout passes the check `Layout.ok` of the backend when the storage ends below the key
`2 ^ 256` (`elabLayout_ok`).

Reference: the Solidity documentation, "Layout of State Variables in Storage and Transient
Storage".
-/

set_option autoImplicit false

namespace Frontend

open Sonatina

/-- The layout of the places of the storage variables of a contract. -/
def layoutOf : List (String × Place) → Layout
  | [] => { slots := [], arrays := [] }
  | (_, .slot k) :: rest =>
      { slots := k :: (layoutOf rest).slots, arrays := (layoutOf rest).arrays }
  | (_, .array base len) :: rest =>
      { slots := (layoutOf rest).slots, arrays := (base, len) :: (layoutOf rest).arrays }

/-- The number of the storage keys of the places. -/
def placesSize : List (String × Place) → Nat
  | [] => 0
  | (_, .slot _) :: rest => 1 + placesSize rest
  | (_, .array _ len) :: rest => len + placesSize rest

/-- The regions of the layout of the places are between the key `k` and the key
`k + placesSize places`, and each two of them have no key in common. -/
structure Sequential (k : Nat) (places : List (String × Place)) : Prop where
  slot : ∀ s ∈ (layoutOf places).slots, k ≤ s ∧ s + 1 ≤ k + placesSize places
  array : ∀ a ∈ (layoutOf places).arrays, k ≤ a.1 ∧ a.1 + a.2 ≤ k + placesSize places
  apart : Layout.pairwiseApart (layoutOf places).regions = true

theorem apart_symm {a b : Nat × Nat} (h : Layout.apart a b = true) : Layout.apart b a = true := by
  have h' : a.2 = 0 ∨ b.2 = 0 ∨ a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1 := of_decide_eq_true h
  exact decide_eq_true (by omega)

theorem apart_of_le {a b : Nat × Nat} (h : a.1 + a.2 ≤ b.1) : Layout.apart a b = true :=
  decide_eq_true (.inr (.inr (.inl h)))

/-- A region that is apart from each region of a list of regions that are pairwise apart can
take a place in the list. -/
theorem pairwiseApart_insert : ∀ (xs : List (Nat × Nat)) (a : Nat × Nat) (ys : List (Nat × Nat)),
    (∀ x ∈ xs, Layout.apart x a = true) → (∀ y ∈ ys, Layout.apart a y = true) →
    Layout.pairwiseApart (xs ++ ys) = true → Layout.pairwiseApart (xs ++ a :: ys) = true
  | [], a, ys, _, hy, h => by
      simp only [List.nil_append, Layout.pairwiseApart, Bool.and_eq_true, List.all_eq_true]
      exact ⟨hy, h⟩
  | x :: xs, a, ys, hx, hy, h => by
      simp only [List.cons_append, Layout.pairwiseApart, Bool.and_eq_true,
        List.all_eq_true] at h ⊢
      refine ⟨fun z hz => ?_, pairwiseApart_insert xs a ys
        (fun z hz => hx z (List.mem_cons_of_mem _ hz)) hy h.2⟩
      rcases List.mem_append.mp hz with hz | hz
      · exact h.1 z (List.mem_append_left _ hz)
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hx x List.mem_cons_self
        · exact h.1 z (List.mem_append_right _ hz)

/-- A region of the layout of sequential places starts at the key `k` or after it. -/
theorem Sequential.region {k : Nat} {places : List (String × Place)} (h : Sequential k places)
    {r : Nat × Nat} (hr : r ∈ (layoutOf places).regions) : k ≤ r.1 := by
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact (h.slot s hs).1
  · exact (h.array r hr).1

/-- A slot at the key `k` before sequential places from the key `k + 1`. -/
theorem Sequential.consSlot {k : Nat} {places : List (String × Place)} (name : String)
    (h : Sequential (k + 1) places) : Sequential k ((name, .slot k) :: places) where
  slot s hs := by
    show k ≤ s ∧ s + 1 ≤ k + (1 + placesSize places)
    rcases List.mem_cons.mp hs with rfl | hs
    · omega
    · have := h.slot s hs
      omega
  array a ha := by
    show k ≤ a.1 ∧ a.1 + a.2 ≤ k + (1 + placesSize places)
    have := h.array a ha
    omega
  apart := by
    show Layout.pairwiseApart ((k, 1) :: (layoutOf places).regions) = true
    simp only [Layout.pairwiseApart, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun r hr => apart_of_le (h.region hr), h.apart⟩

/-- An array of `len` keys from the key `k` before sequential places from the key
`k + len`. -/
theorem Sequential.consArray {k len : Nat} {places : List (String × Place)} (name : String)
    (h : Sequential (k + len) places) : Sequential k ((name, .array k len) :: places) where
  slot s hs := by
    show k ≤ s ∧ s + 1 ≤ k + (len + placesSize places)
    have := h.slot s hs
    omega
  array a ha := by
    show k ≤ a.1 ∧ a.1 + a.2 ≤ k + (len + placesSize places)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨Nat.le_refl _, by show k + len ≤ _; omega⟩
    · have := h.array a ha
      omega
  apart := by
    show Layout.pairwiseApart
      ((layoutOf places).slots.map (fun s => (s, 1)) ++ (k, len) :: (layoutOf places).arrays)
        = true
    refine pairwiseApart_insert _ _ _ (fun x hx => apart_symm (apart_of_le ?_))
      (fun y hy => apart_of_le ?_) h.apart
    · exact h.region (List.mem_append_left _ hx)
    · exact (h.array y hy).1

/-- The places of the storage variables of a contract from the key `k` are sequential. -/
theorem elabLayout_sequential : ∀ (decls : List Stele.StorageDecl) (k : Nat)
    (places : List (String × Place)), elabLayout k decls = .ok places → Sequential k places
  | [], k, places, h => by
      cases h
      exact ⟨fun _ hs => (nomatch hs), fun _ ha => (nomatch ha), rfl⟩
  | d :: rest, k, places, h => by
      unfold elabLayout at h
      split at h
      · split at h
        · cases hr : elabLayout (k + 1) rest with
          | error e => rw [hr] at h; cases h
          | ok r =>
              rw [hr] at h
              cases h
              exact (elabLayout_sequential rest (k + 1) r hr).consSlot d.name
        · cases h
      · split at h
        · rename_i n _ _
          cases hr : elabLayout (k + (n + 1)) rest with
          | error e => rw [hr] at h; cases h
          | ok r =>
              rw [hr] at h
              cases h
              exact (elabLayout_sequential rest (k + (n + 1)) r hr).consArray d.name
        · cases h
      · cases h

/-- The layout of the storage variables of a contract passes the check of the backend when
the storage ends below the key `2 ^ 256`. -/
theorem elabLayout_ok {decls : List Stele.StorageDecl} {k : Nat}
    {places : List (String × Place)} (h : elabLayout k decls = .ok places)
    (hend : k + placesSize places < wordMod) : (layoutOf places).ok = true := by
  have hs := elabLayout_sequential decls k places h
  simp only [Layout.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun s hmem => ?_, fun a hmem => ?_⟩, hs.apart⟩
  · have := hs.slot s hmem
    omega
  · have := hs.array a hmem
    omega

end Frontend

/-- info: 'Frontend.layoutOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.layoutOf

/-- info: 'Frontend.placesSize' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.placesSize
