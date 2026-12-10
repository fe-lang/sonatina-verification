import Sonatina.EvmLower

/-!
# The word of a `PUSH` with the least width

`pushWord v` is a `PUSH` whose width is `byteWidth 31 v % 32 + 1` bytes, and the machine puts
the value modulo `256 ^ (byteWidth 31 v % 32 + 1)` on the stack. A value below `wordMod` is
below this power of `256` (`lt_pow_pushWidth`), so the machine puts the value itself on the
stack (`goes_pushWord`).

The bound `lt_pow_pushWidth` and the theorems before it depend on no axiom. The facts on `%`
and `/` come from the definitions of `Nat.mod` and `Nat.div`: `Nat.mod` returns its first
argument when it is below the second, and `Nat.div` runs `Nat.div.go`, which subtracts the
divisor one time for each unit of the quotient.

Reference: Wood, "Ethereum: A Secure Decentralised Generalised Transaction Ledger" (the
Ethereum Yellow Paper), Appendix H.2, for `PUSH`.
-/

set_option autoImplicit false

namespace Sonatina

/-! ### Remainder, subtraction, and division -/

/-- The remainder of a number by a number above it is the number. -/
theorem mod_eq_self_of_lt : ∀ {a b : Nat}, a < b → a % b = a
  | 0, _, _ => Nat.zero_mod _
  | n + 1, b, h => by
    show (if b ≤ n + 1 then Nat.modCore (n + 1) b else n + 1) = n + 1
    exact if_neg (Nat.not_le_of_gt h)

/-- A sum less its first summand is its second summand. -/
theorem add_sub_self_left : ∀ (y k : Nat), y + k - y = k
  | 0, k => Nat.zero_add k
  | y + 1, k => by
    rw [Nat.succ_add, Nat.succ_sub_succ]
    exact add_sub_self_left y k

/-- No number is below the product `0 * y`. -/
theorem not_lt_zero_mul {x y : Nat} (h : x < 0 * y) : False :=
  Nat.not_lt_zero x (Nat.zero_mul y ▸ h)

/-- A quotient is the result of `Nat.div.go` with one unit of fuel more than the dividend. -/
theorem div_eq_go (x y : Nat) (hy : 0 < y) :
    x / y = Nat.div.go y hy (x + 1) x (Nat.lt_succ_self x) := by
  show Nat.div x y = _
  unfold Nat.div
  exact dif_pos hy

/-- One step of `Nat.div.go`: a quotient of a dividend not below the divisor is one more than
the quotient of the difference, and the quotient of a dividend below the divisor is `0`. -/
theorem divGo_succ (y : Nat) (hy : 0 < y) (fuel x : Nat) (h : x < fuel + 1) :
    Nat.div.go y hy (fuel + 1) x h =
      if hx : y ≤ x then Nat.div.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy hx h) + 1
      else 0 :=
  rfl

/-- The result of `Nat.div.go` on a dividend below `m * y` is below `m`. -/
theorem divGo_lt_of_lt_mul (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (h : x < fuel) (m : Nat), x < m * y → Nat.div.go y hy fuel x h < m
  | 0, x, h, _, _ => absurd h (Nat.not_lt_zero x)
  | _ + 1, _, _, 0, hm => (not_lt_zero_mul hm).elim
  | fuel + 1, x, h, m + 1, hm => by
    rw [divGo_succ]
    cases Nat.lt_or_ge x y with
    | inl hx =>
      rw [dif_neg (Nat.not_le_of_gt hx)]
      exact Nat.zero_lt_succ m
    | inr hx =>
      rw [dif_pos hx]
      refine Nat.succ_lt_succ (divGo_lt_of_lt_mul y hy fuel (x - y) _ m ?_)
      cases Nat.le.dest hx with
      | intro k hk =>
        subst hk
        rw [add_sub_self_left]
        rw [Nat.succ_mul, Nat.add_comm y k] at hm
        exact Nat.lt_of_add_lt_add_right hm

/-- A dividend whose result of `Nat.div.go` is below `m` is below `m * y`. -/
theorem lt_mul_of_divGo_lt (y : Nat) (hy : 0 < y) :
    ∀ (fuel x : Nat) (h : x < fuel) (m : Nat), Nat.div.go y hy fuel x h < m → x < m * y
  | 0, x, h, _, _ => absurd h (Nat.not_lt_zero x)
  | _ + 1, _, _, 0, hm => absurd hm (Nat.not_lt_zero _)
  | fuel + 1, x, h, m + 1, hm => by
    rw [divGo_succ] at hm
    rw [Nat.succ_mul]
    cases Nat.lt_or_ge x y with
    | inl hx => exact Nat.lt_of_lt_of_le hx (Nat.le_add_left y (m * y))
    | inr hx =>
      rw [dif_pos hx] at hm
      have ih := lt_mul_of_divGo_lt y hy fuel (x - y) _ m (Nat.lt_of_succ_lt_succ hm)
      cases Nat.le.dest hx with
      | intro k hk =>
        subst hk
        rw [add_sub_self_left] at ih
        rw [Nat.add_comm y k]
        exact Nat.add_lt_add_right ih y

/-- The quotient of a number below `m * y` by `y` is below `m`. -/
theorem div_lt_of_lt_mul {x m y : Nat} (hy : 0 < y) (h : x < m * y) : x / y < m := by
  rw [div_eq_go x y hy]
  exact divGo_lt_of_lt_mul y hy (x + 1) x _ m h

/-- A number whose quotient by `y` is below `m` is below `m * y`. -/
theorem lt_mul_of_div_lt {x m y : Nat} (hy : 0 < y) (h : x / y < m) : x < m * y := by
  rw [div_eq_go x y hy] at h
  exact lt_mul_of_divGo_lt y hy (x + 1) x _ m h

/-! ### The width of a `PUSH` -/

/-- The number of the bytes of a value less one, with one more unit of fuel: `0` for a value of
one byte, and one more than the number for the value without its lowest byte. -/
theorem byteWidth_succ (fuel v : Nat) :
    byteWidth (fuel + 1) v = if v < 256 then 0 else byteWidth fuel (v / 256) + 1 :=
  rfl

/-- The number of the bytes of a value less one is at most the fuel. -/
theorem byteWidth_le_fuel : ∀ (fuel v : Nat), byteWidth fuel v ≤ fuel
  | 0, _ => Nat.le_refl 0
  | fuel + 1, v => by
    rw [byteWidth_succ]
    cases Nat.lt_or_ge v 256 with
    | inl hv =>
      rw [if_pos hv]
      exact Nat.zero_le _
    | inr hv =>
      rw [if_neg (Nat.not_lt_of_le hv)]
      exact Nat.succ_le_succ (byteWidth_le_fuel fuel (v / 256))

/-- A value of at most `fuel + 1` bytes is below the power of `256` of its number of bytes. -/
theorem lt_pow_byteWidth_succ : ∀ (fuel v : Nat), v < 256 ^ (fuel + 1) →
    v < 256 ^ (byteWidth fuel v + 1)
  | 0, _, h => h
  | fuel + 1, v, h => by
    rw [byteWidth_succ]
    cases Nat.lt_or_ge v 256 with
    | inl hv =>
      rw [if_pos hv]
      exact hv
    | inr hv =>
      rw [if_neg (Nat.not_lt_of_le hv), Nat.pow_succ]
      rw [Nat.pow_succ] at h
      exact lt_mul_of_div_lt (Nat.zero_lt_succ 255)
        (lt_pow_byteWidth_succ fuel (v / 256) (div_lt_of_lt_mul (Nat.zero_lt_succ 255) h))

/-- The modulus of a word is the power of `256` of 32 bytes. -/
theorem wordMod_eq_pow_32 : wordMod = 256 ^ (31 + 1) :=
  rfl

/-- A value below `wordMod` is below the power of `256` of the width of its `PUSH`. -/
theorem lt_pow_pushWidth (v : Nat) (h : v < wordMod) :
    v < 256 ^ (byteWidth 31 v % 32 + 1) := by
  have hw : byteWidth 31 v % 32 = byteWidth 31 v :=
    mod_eq_self_of_lt (Nat.lt_succ_of_le (byteWidth_le_fuel 31 v))
  rw [hw]
  exact lt_pow_byteWidth_succ 31 v (wordMod_eq_pow_32 ▸ h)

/-- The `PUSH` of a word puts the word on the stack of the machine. -/
theorem goes_pushWord {cd : CallData} {code : List Opcode} {st mem : List Nat} {aw : Nat}
    {σ : Nat → Nat} {v p : Nat} (hv : v < wordMod) (ho : nth? code p = some (pushWord v))
    (hb : st.length + 1 ≤ 1024) :
    Machine.Goes cd code ⟨p, st, mem, aw, σ⟩ ⟨p + 1, v :: st, mem, aw, σ⟩ := by
  unfold pushWord at ho
  by_cases h0 : v = 0
  · rw [if_pos h0] at ho
    subst h0
    exact Machine.goes_push0 ho hb
  · rw [if_neg h0] at ho
    have hpush := Machine.goes_push (cd := cd) (st := st) (mem := mem) (aw := aw) (σ := σ) _ v ho hb
    have hgo : Machine.Goes cd code ⟨p, st, mem, aw, σ⟩
        ⟨p + 1, v % 256 ^ (byteWidth 31 v % 32 + 1) :: st, mem, aw, σ⟩ := hpush
    have hmod : v % 256 ^ (byteWidth 31 v % 32 + 1) = v :=
      mod_eq_self_of_lt (lt_pow_pushWidth v hv)
    rwa [hmod] at hgo

end Sonatina
