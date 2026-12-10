import Prelude
import Prelude.Eq
import Sonatina.Signature

/-!
# Constructive facts on lists, natural numbers, Booleans, and options

Shared axiom-free helpers used across the Layer 2 and Layer 3 lowering modules (`BytecodePositions`,
`EvmStackRun`, `EvmLowerEquations`, `EvmPositions`, `EvmLowerSound`, `EvmOpCodeSound`):

- Structural `Identity` builders (`identityOfNatEq`, `identityOfListEq`, `identityOfOptionEq`) that
  reduce to `.refl` on closed values;
- Eliminators and equations for `Decidable` conditionals (`iteElim`, `diteElim`, `iteTrue`,
  `iteFalse`, `of_ite_none_eq_some`, `thenOfSome`, `elseOfSome`);
- Boolean and `BEq` elimination (`falseNotTrue`, `and_true_left`, `and_true_right`,
  `eq_false_of_not_eq_true`, `eq_of_beq_nat`, `eq_of_beq_nat_prod`);
- Arithmetic identities and bounds (`zeroAdd`, `succAdd`, `modSmall`, `zero_ne_succ`,
  `add_sub_eq_of_le`, `add_le_of_le`, `succ_le_two_add`);
- List append, length, map, `take`/`drop`, `nth?`, membership, `Elem`, and `Nodup` facts;
- `Option` decomposition helpers (`optionMapSome`, `optionBindSome`, `valueOfSome`).

Every declaration in this module is axiom-free.
-/

set_option autoImplicit false

namespace Sonatina.ListNat

open Prelude
open scoped Prelude

universe v

/-! ### Structural identity builders -/

/-- The identity of two natural numbers with an equation, by recursion on the two numbers. -/
def identityOfNatEq : (m n : Nat) → m = n → m ≡ n
  | 0, 0, _ => .refl
  | m + 1, n + 1, h => Identity.cong (· + 1) (identityOfNatEq m n (Nat.succ.inj h))
  | 0, _ + 1, h => nomatch h
  | _ + 1, 0, h => nomatch h

/-- The identity of two lists with an equation, from the identity of equal elements. -/
def identityOfListEq {α : Type} (elem : (a b : α) → a = b → a ≡ b) :
    (xs ys : List α) → xs = ys → xs ≡ ys
  | [], [], _ => .refl
  | x :: xs, y :: ys, h =>
    Identity.cong₂ List.cons (elem x y (List.cons.inj h).1)
      (identityOfListEq elem xs ys (List.cons.inj h).2)
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h

/-- The identity of two options with an equation, from the identity of equal values. -/
def identityOfOptionEq {α : Type} (elem : (a b : α) → a = b → a ≡ b) :
    (a b : Option α) → a = b → a ≡ b
  | none, none, _ => .refl
  | some x, some y, h => Identity.cong some (elem x y (Option.some.inj h))
  | none, some _, h => nomatch h
  | some _, none, h => nomatch h

/-! ### Conditionals and Booleans -/

/-- The elimination of a conditional: a value of a family at the conditional, from a value at
the first branch when the condition holds, and a value at the second branch when the condition
does not hold. -/
def iteElim {α : Type} {c : Prop} {a b : α} (M : α → Sort v) :
    (d : Decidable c) → (c → M a) → ((c → False) → M b) → M (@ite α c d a b)
  | isTrue h, t, _ => t h
  | isFalse n, _, e => e n

/-- The elimination of a conditional whose branches use the proof of the condition and the
refutation of the condition. -/
def diteElim {α : Type} {c : Prop} {a : c → α} {b : ¬c → α} (M : α → Sort v) :
    (d : Decidable c) → ((h : c) → M (a h)) → ((n : ¬c) → M (b n)) → M (@dite α c d a b)
  | isTrue h, t, _ => t h
  | isFalse n, _, e => e n

/-- A conditional at a condition that holds is its first branch. -/
def iteTrue {α : Type} {c : Prop} {a b : α} (d : Decidable c) (h : c) :
    @ite α c d a b ≡ a :=
  iteElim (fun x : α => x ≡ a) d (fun _ => .refl) (fun n => (n h).elim)

/-- A conditional at a condition that does not hold is its second branch. -/
def iteFalse {α : Type} {c : Prop} {a b : α} (d : Decidable c) (n : c → False) :
    @ite α c d a b ≡ b :=
  iteElim (fun x : α => x ≡ b) d (fun h => (n h).elim) (fun _ => .refl)

/-- A conditional with no result in its second branch has a result only when its condition
holds, and the result is the result of its first branch. -/
theorem of_ite_none_eq_some {α : Type} {C : Prop} [inst : Decidable C] {a : Option α} {x : α}
    (h : (if C then a else none) = some x) : C ∧ a = some x := by
  cases inst with
  | isTrue hc => exact ⟨hc, h⟩
  | isFalse hc => cases h

/-- A conditional with no value at its second branch has a value: the condition holds, and the
first branch has the value. -/
def thenOfSome {α : Type} {c : Prop} {a : Option α} {r : α} :
    (d : Decidable c) → @ite (Option α) c d a none ≡ some r → (_ : c) ×' (a ≡ some r)
  | isTrue h, e => ⟨h, e⟩
  | isFalse _, e => (Identity.noneNotSome e).elim

/-- A conditional with no value at its first branch has a value: the condition does not hold,
and the second branch has the value. -/
def elseOfSome {α : Type} {c : Prop} {a : Option α} {r : α} :
    (d : Decidable c) → @ite (Option α) c d none a ≡ some r → (_ : c → False) ×' (a ≡ some r)
  | isTrue _, e => (Identity.noneNotSome e).elim
  | isFalse n, e => ⟨n, e⟩

/-- The flag `false` is not the flag `true`. -/
def falseNotTrue (e : false ≡ true) : Empty :=
  Identity.transport
    (fun t : Bool =>
      match t with
      | false => Unit
      | true => Empty)
    e ()

/-- The first flag of a conjunction of two flags that is `true` is `true`. -/
theorem and_true_left : ∀ {a b : Bool}, (a && b) = true → a = true
  | true, _, _ => rfl
  | false, _, h => nomatch h

/-- The second flag of a conjunction of two flags that is `true` is `true`. -/
theorem and_true_right : ∀ {a b : Bool}, (a && b) = true → b = true
  | true, _, h => h
  | false, _, h => nomatch h

/-- A flag is `false` when its negation is `true`. -/
theorem eq_false_of_not_eq_true : ∀ {a : Bool}, (!a) = true → a = false
  | false, _ => rfl
  | true, h => nomatch h

/-- Equality of natural numbers from Boolean equality. -/
theorem eq_of_beq_nat {a b : Nat} (h : (a == b) = true) : a = b :=
  of_decide_eq_true h

/-- Equality of pairs from Boolean equality on each component. -/
theorem eq_of_beq_prod {α β : Type} [BEq α] [BEq β]
    (hα : ∀ {a b : α}, (a == b) = true → a = b)
    (hβ : ∀ {a b : β}, (a == b) = true → a = b) :
    ∀ {a b : α × β}, (a == b) = true → a = b
  | (a₁, a₂), (b₁, b₂), h => by
    have h₁ : a₁ = b₁ := hα (and_true_left h)
    have h₂ : a₂ = b₂ := hβ (and_true_right h)
    rw [h₁, h₂]

/-- Equality of lists from Boolean equality on elements. -/
theorem eq_of_beq_list {α : Type} [BEq α]
    (hα : ∀ {a b : α}, (a == b) = true → a = b) :
    ∀ {xs ys : List α}, (xs == ys) = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | x :: xs, y :: ys, h => by
    have hstep : ((x == y) && (xs == ys)) = true := h
    have hxy : x = y := hα (and_true_left hstep)
    have hxs : xs = ys := eq_of_beq_list hα (and_true_right hstep)
    rw [hxy, hxs]

/-- Equality of pairs of natural numbers from Boolean equality. -/
theorem eq_of_beq_nat_prod {a b : Nat × Nat} (h : (a == b) = true) : a = b :=
  eq_of_beq_prod eq_of_beq_nat eq_of_beq_nat h

/-! ### Arithmetic -/

/-- The sum of zero and a number. -/
def zeroAdd : (n : Nat) → 0 + n ≡ n
  | 0 => .refl
  | n + 1 => Identity.cong (· + 1) (zeroAdd n)

/-- The sum of the successor of a number and a number. -/
def succAdd (n : Nat) : (m : Nat) → n + 1 + m ≡ n + m + 1
  | 0 => .refl
  | m + 1 => Identity.cong (· + 1) (succAdd n m)

/-- A number below a modulus is its remainder. -/
def modSmall : (a b : Nat) → a < b → a % b ≡ a
  | 0, _, _ => .refl
  | _ + 1, _, h => iteFalse _ (Nat.not_le_of_gt h)

/-- Zero is not the successor of a number. -/
theorem zero_ne_succ {k : Nat} (h : 0 = k + 1) : False :=
  nomatch h

/-- A number is the sum of a number that is not above it and of their difference. -/
theorem add_sub_eq_of_le : ∀ {a b : Nat}, b ≤ a → b + (a - b) = a
  | a, 0, _ => Nat.zero_add a
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | a + 1, b + 1, h => by
      rw [Nat.succ_sub_succ, Nat.succ_add]
      exact congrArg Nat.succ (add_sub_eq_of_le (Nat.le_of_succ_le_succ h))

/-- The sum of a number and a number at most `k` is at most each bound of the sum of `k` and
the number. -/
theorem add_le_of_le {j k n m : Nat} (hjk : j ≤ k) (h : k + n ≤ m) : n + j ≤ m :=
  Nat.le_trans (Nat.le_trans (Nat.add_le_add_left hjk n) (Nat.le_of_eq (Nat.add_comm n k))) h

/-- A number and one are at most two and the number. -/
theorem succ_le_two_add : ∀ n : Nat, n + 1 ≤ 2 + n
  | 0 => Nat.le_succ 1
  | n + 1 => Nat.succ_le_succ (succ_le_two_add n)

/-! ### Lists -/

/-- A list with no element after it is the list. -/
def appendNil {α : Type} : (xs : List α) → xs ++ [] ≡ xs
  | [] => .refl
  | x :: xs => Identity.cong (x :: ·) (appendNil xs)

/-- An element between two lists is the last element of the first part or the first element of
the second part. -/
def appendSingleAppend {α : Type} (x : α) (ys : List α) :
    (xs : List α) → xs ++ [x] ++ ys ≡ xs ++ x :: ys
  | [] => .refl
  | y :: xs => Identity.cong (y :: ·) (appendSingleAppend x ys xs)

/-- The length of a list with one more element at its end. -/
def lengthAppendSingle {α : Type} (x : α) :
    (xs : List α) → (xs ++ [x]).length ≡ xs.length + 1
  | [] => .refl
  | _ :: xs => Identity.cong (· + 1) (lengthAppendSingle x xs)

/-- The length of two lists in sequence. -/
def lengthAppend {α : Type} : (xs ys : List α) → (xs ++ ys).length ≡ xs.length + ys.length
  | [], ys => (zeroAdd ys.length).symm
  | _ :: xs, ys =>
    (Identity.cong (· + 1) (lengthAppend xs ys)).trans (succAdd xs.length ys.length).symm

/-- The map of two lists in sequence is the maps of the two lists in sequence. -/
def mapAppend {α β : Type} (f : α → β) :
    (xs ys : List α) → (xs ++ ys).map f ≡ xs.map f ++ ys.map f
  | [], _ => .refl
  | x :: xs, ys => Identity.cong (f x :: ·) (mapAppend f xs ys)

/-- Three lists in sequence, with the first two together and with the last two together. -/
theorem list_append_assoc {α : Type} : ∀ (xs ys zs : List α),
    xs ++ ys ++ zs = xs ++ (ys ++ zs)
  | [], _, _ => rfl
  | x :: xs, ys, zs => congrArg (x :: ·) (list_append_assoc xs ys zs)

/-- The empty list has no element after a list. -/
theorem nil_ne_append_cons {α : Type} {x : α} {xs ys : List α}
    (h : [] = xs ++ x :: ys) : False := by
  cases xs <;> cases h

/-- The length of two lists in sequence is the sum of their lengths. -/
theorem length_append_add {α : Type} :
    ∀ (xs ys : List α), (xs ++ ys).length = xs.length + ys.length
  | [], _ => (Nat.zero_add _).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (length_append_add xs ys)).trans (Nat.succ_add xs.length ys.length).symm

/-- The length of two lists in sequence with one more element between them. -/
theorem length_append_cons_eq {α : Type} (x : α) (ys : List α) : ∀ (t : List α),
    (t ++ x :: ys).length = (t ++ ys).length + 1
  | [] => rfl
  | _ :: t => congrArg (· + 1) (length_append_cons_eq x ys t)

/-- The length of a list does not depend on the element after its first part. -/
theorem length_append_cons_swap {α : Type} (x s : α) (u : List α) :
    ∀ t : List α, (t ++ x :: u).length = (t ++ s :: u).length
  | [] => rfl
  | _ :: t => congrArg Nat.succ (length_append_cons_swap x s u t)

/-- The map of a list has the length of the list. -/
theorem length_map_eq {α β : Type} (f : α → β) : ∀ (xs : List α),
    (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg (· + 1) (length_map_eq f xs)

/-- The lengths of the two parts of a list at an index add up to the length of the list. -/
theorem length_drop_add_length_take {α : Type} : ∀ (k : Nat) (xs : List α),
    (xs.drop k).length + (xs.take k).length = xs.length
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => congrArg Nat.succ (length_drop_add_length_take k xs)

/-- A list of `k + n` elements without its first `k` elements has `n` elements. -/
theorem length_drop_of_add {α : Type} : ∀ (k : Nat) (xs : List α) {n : Nat},
    xs.length = k + n → (xs.drop k).length = n
  | 0, _, n, h => h.trans (Nat.zero_add n)
  | k + 1, [], n, h => nomatch h.trans (Nat.succ_add k n)
  | k + 1, _ :: xs, n, h =>
    length_drop_of_add k xs (Nat.succ.inj (h.trans (Nat.succ_add k n)))

/-- The first `k` elements of a list of `k + n` elements have length `k`. -/
theorem length_take_of_add {α : Type} : ∀ (k : Nat) (xs : List α) {n : Nat},
    xs.length = k + n → (xs.take k).length = k
  | 0, _, _, _ => rfl
  | k + 1, [], n, h => nomatch h.trans (Nat.succ_add k n)
  | k + 1, _ :: xs, n, h =>
    congrArg Nat.succ (length_take_of_add k xs (Nat.succ.inj (h.trans (Nat.succ_add k n))))

/-- The map of two lists in sequence. -/
theorem map_append_eq {α β : Type} (f : α → β) : ∀ (xs ys : List α),
    (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | x :: xs, ys => congrArg (f x :: ·) (map_append_eq f xs ys)

/-- The map of a list without its first `k` elements. -/
theorem map_drop_eq {α β : Type} (f : α → β) : ∀ (k : Nat) (xs : List α),
    (xs.drop k).map f = (xs.map f).drop k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => map_drop_eq f k xs

/-- The map of the first `k` elements of a list. -/
theorem map_take_eq {α β : Type} (f : α → β) : ∀ (k : Nat) (xs : List α),
    (xs.take k).map f = (xs.map f).take k
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | k + 1, x :: xs => congrArg (f x :: ·) (map_take_eq f k xs)

/-- The element of a mapped list is the map of the element. -/
theorem nth?_map_eq {α β : Type} (f : α → β) : ∀ (xs : List α) (i : Nat),
    nth? (xs.map f) i = (nth? xs i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => nth?_map_eq f xs i

/-- An index with an element is below the length. -/
theorem nth?_lt_len {α : Type} : ∀ {xs : List α} {i : Nat} {x : α}, nth? xs i = some x →
    i < xs.length
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, _ => Nat.succ_pos _
  | _ :: xs, _ + 1, _, h => Nat.succ_lt_succ (nth?_lt_len (xs := xs) h)

/-- An element found by `nth?` is a member of the list. -/
theorem mem_of_nth? {α : Type} : ∀ {xs : List α} {i : Nat} {x : α},
    nth? xs i = some x → x ∈ xs
  | [], _, _, h => nomatch h
  | _ :: _, 0, _, h => Option.some.inj h ▸ List.Mem.head _
  | _ :: xs, _ + 1, _, h => List.Mem.tail _ (mem_of_nth? (xs := xs) h)

/-- An element of the first of two lists in sequence is an element of the sequence. -/
theorem mem_append_l {α : Type} {a : α} : ∀ {xs : List α} (ys : List α),
    a ∈ xs → a ∈ xs ++ ys
  | [], _, h => nomatch h
  | _ :: _, _, .head _ => List.Mem.head _
  | _ :: _, ys, .tail _ h => List.Mem.tail _ (mem_append_l ys h)

/-- An element of the second of two lists in sequence is an element of the sequence. -/
theorem mem_append_r {α : Type} {a : α} : ∀ (xs : List α) {ys : List α},
    a ∈ ys → a ∈ xs ++ ys
  | [], _, h => h
  | _ :: xs, _, h => List.Mem.tail _ (mem_append_r xs h)

/-- An element of two lists in sequence is an element of the first or of the second. -/
theorem mem_append_cases {α : Type} {a : α} : ∀ {xs ys : List α},
    a ∈ xs ++ ys → a ∈ xs ∨ a ∈ ys
  | [], _, h => .inr h
  | _ :: xs, ys, h => by
      cases h with
      | head => exact .inl (List.Mem.head _)
      | tail _ h' =>
        cases mem_append_cases (xs := xs) h' with
        | inl hx => exact .inl (List.Mem.tail _ hx)
        | inr hy => exact .inr hy

/-- An element of a list without its first `k` elements is an element of the list. -/
theorem mem_of_mem_drop_part {α : Type} {a : α} : ∀ {k : Nat} {xs : List α},
    a ∈ xs.drop k → a ∈ xs
  | 0, _, h => h
  | _ + 1, [], h => h
  | k + 1, _ :: xs, h => List.Mem.tail _ (mem_of_mem_drop_part (k := k) (xs := xs) h)

/-- A member of a list with a first element that it is not equal to is a member of the rest of
the list. -/
theorem mem_of_mem_cons_of_ne {α : Type} {a b : α} {l : List α} (h : a ∈ b :: l)
    (hne : a = b → False) : a ∈ l := by
  cases h with
  | head => exact (hne rfl).elim
  | tail _ h' => exact h'

/-- The map of an element of a list is an element of the map of the list. -/
theorem mem_map_of_mem_list {α β : Type} (f : α → β) {a : α} : ∀ {xs : List α},
    a ∈ xs → f a ∈ xs.map f
  | [], h => nomatch h
  | _ :: xs, h => by
      cases h with
      | head => exact List.Mem.head _
      | tail _ h' => exact List.Mem.tail _ (mem_map_of_mem_list f (xs := xs) h')

/-- A check that holds for a list holds for each element of the list. -/
theorem all_of_mem {α : Type} {p : α → Bool} {x : α} :
    ∀ {xs : List α}, xs.all p = true → x ∈ xs → p x = true
  | _ :: _, h, .head _ => and_true_left h
  | _ :: _, h, .tail _ hm => all_of_mem (and_true_right h) hm

/-- A value that the search of a list does not find is not equal to an element of the list. -/
theorem ne_of_elem_eq_false {α : Type} [DecidableEq α] {x : α} : ∀ {xs : List α},
    List.elem x xs = false → ∀ a ∈ xs, x ≠ a
  | [], _, _, ha => nomatch ha
  | b :: bs, h, a, ha => by
      have hstep : (match x == b with
        | true => true
        | false => List.elem x bs) = false := h
      cases hxb : (x == b) with
      | true => rw [hxb] at hstep; cases hstep
      | false =>
        rw [hxb] at hstep
        cases ha with
        | head => exact of_decide_eq_false hxb
        | tail _ ha' => exact ne_of_elem_eq_false hstep a ha'

/-- Membership in a list from `List.contains`, given soundness of `BEq`. -/
theorem mem_of_contains_by {α : Type} [BEq α]
    (heq : ∀ {a b : α}, (a == b) = true → a = b) {x : α} :
    ∀ {xs : List α}, xs.contains x = true → x ∈ xs
  | [], h => nomatch h
  | y :: xs, h => by
    have hstep : (match x == y with | true => true | false => List.elem x xs) = true := h
    cases hxy : (x == y) with
    | true =>
      have e : x = y := heq hxy
      exact e ▸ List.Mem.head xs
    | false =>
      rw [hxy] at hstep
      exact List.Mem.tail y (mem_of_contains_by heq (xs := xs) hstep)

/-- The first position of a member of a list, from the decision of the identity of the member
and each element before the position. -/
def elemOfMem {α : Type} [DecEq α] {x : α} : (xs : List α) → x ∈ xs → Elem x xs
  | [], h => nomatch h
  | y :: xs, h =>
    match decideEq x y with
    | .yes e => Identity.transport (fun z : α => Elem x (z :: xs)) e Elem.here
    | .no differ =>
      .there (elemOfMem xs (mem_of_mem_cons_of_ne h fun e => (differ (Identity.ofEq e)).elim))

/-- The first element of a list with no element two times is not an element of the rest. -/
theorem not_mem_of_nodup_cons {α : Type} {x : α} {xs : List α}
    (h : (x :: xs).Nodup) : x ∉ xs := by
  intro hm
  cases h with
  | cons h₁ _ => exact h₁ x hm rfl

/-- The rest of a list with no element two times has no element two times. -/
theorem nodup_of_nodup_cons {α : Type} {x : α} {xs : List α}
    (h : (x :: xs).Nodup) : xs.Nodup := by
  cases h with
  | cons _ h₂ => exact h₂

/-- A list has no element two times when a map of the list has none. -/
theorem nodup_of_nodup_map {α β : Type} (f : α → β) : ∀ {xs : List α},
    (xs.map f).Nodup → xs.Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
      have hcons : List.Pairwise (· ≠ ·) (f x :: xs.map f) := h
      cases hcons with
      | cons h₁ h₂ =>
        exact List.Pairwise.cons
          (fun a ha hxa => h₁ (f a) (mem_map_of_mem_list f ha) (congrArg f hxa))
          (nodup_of_nodup_map f h₂)

/-- Two lists in sequence with no element two times: each list has no element two times, and
no element of the first is an element of the second. -/
theorem nodup_append_parts {α : Type} : ∀ {xs ys : List α}, (xs ++ ys).Nodup →
    xs.Nodup ∧ ys.Nodup ∧ ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b
  | [], _, h => ⟨List.Pairwise.nil, h, fun _ ha => nomatch ha⟩
  | x :: xs, ys, h => by
      have hcons : List.Pairwise (· ≠ ·) (x :: (xs ++ ys)) := h
      cases hcons with
      | cons h₁ h₂ =>
        have ih := nodup_append_parts (xs := xs) h₂
        refine ⟨List.Pairwise.cons (fun a ha => h₁ a (mem_append_l ys ha)) ih.1,
          ih.2.1, ?_⟩
        intro a ha b hb
        cases ha with
        | head => exact h₁ b (mem_append_r xs hb)
        | tail _ ha' => exact ih.2.2 a ha' b hb

/-- Two lists with no element two times and with no element in common have no element two
times in sequence. -/
theorem nodup_append_of_parts {α : Type} : ∀ {xs ys : List α}, xs.Nodup → ys.Nodup →
    (∀ a ∈ xs, ∀ b ∈ ys, a ≠ b) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hne => by
      have hcons : List.Pairwise (· ≠ ·) (x :: xs) := hx
      cases hcons with
      | cons h₁ h₂ =>
        refine List.Pairwise.cons ?_
          (nodup_append_of_parts h₂ hy (fun a ha b hb => hne a (List.Mem.tail _ ha) b hb))
        intro a ha
        cases mem_append_cases ha with
        | inl hxs => exact h₁ a hxs
        | inr hys => exact hne x (List.Mem.head _) a hys

/-! ### Option helpers -/

/-- A mapped option with a value comes from a value of the option. -/
def optionMapSome {α β : Type} {f : α → β} {y : β} :
    (x : Option α) → x.map f ≡ some y → (a : α) × (x ≡ some a) × (f a ≡ y)
  | none, p => (Identity.noneNotSome p).elim
  | some a, p => ⟨a, .refl, Identity.someInject p⟩

/-- A bound option with a value comes from a value of the option. -/
def optionBindSome {α β : Type} {f : α → Option β} {y : β} :
    (x : Option α) → x.bind f ≡ some y → (a : α) × (x ≡ some a) × (f a ≡ some y)
  | none, p => (Identity.noneNotSome p).elim
  | some a, p => ⟨a, .refl, p⟩

/-- The value of an option that has a value, with the identity of the option and this value. -/
def valueOfSome {α : Type} :
    (o : Option α) → (∃ x, o = some x) → (x : α) × (o ≡ some x)
  | some x, _ => ⟨x, .refl⟩
  | none, h => (h.elim fun _ e => nomatch e : False).elim

end Sonatina.ListNat
