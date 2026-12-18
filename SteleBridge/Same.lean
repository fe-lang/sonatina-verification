import SteleBridge.Selectors

/-! # Reflection on the scalar source fragment

Only admitted forms need a positive equality test. In particular the test
never traverses general memory values or foreign call declarations. -/
set_option autoImplicit false
namespace SteleBridge.Ingest
open Stele

set_option backward.match.sparseCases false in
mutual
  def same : Expr → Expr → Bool
    | .intLit x, .intLit y => decide (x = y)
    | .boolLit x, .boolLit y => decide (x = y)
    | .var x, .var y | .immutable x, .immutable y => decide (x = y)
    | .balanceOf x, .balanceOf y | .extCodeSize x, .extCodeSize y
    | .extCodeHash x, .extCodeHash y | .blockhash x, .blockhash y => same x y
    | .env x, .env y => decide (x = y)
    | .storage ⟨n,x⟩, .storage ⟨m,y⟩
    | .transient ⟨n,x⟩, .transient ⟨m,y⟩ => decide (n = m) && sameKeys x y
    | .unary o x, .unary p y => decide (o = p) && same x y
    | .binary o a b, .binary p x y => decide (o = p) && same a x && same b y
    | .inRange t x, .inRange u y => decide (t = u) && same x y
    | .cast x (.elem t), .cast y (.elem u) => decide (t = u) && same x y
    | _, _ => false

  def sameKeys : List StorageRefStep → List StorageRefStep → Bool
    | [], [] => true
    | .mindex x :: xs, .mindex y :: ys => same x y && sameKeys xs ys
    | _, _ => false
end

mutual
  theorem same_eq {a b} (h : same a b = true) : a = b := by
    unfold same at h
    split at h <;> try simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    all_goals first
      | contradiction
      | exact congrArg _ h
      | exact congrArg _ (same_eq h)
      | exact congrArg₂ _ h.1 (same_eq h.2)
      | (obtain ⟨rfl,h⟩ := h; rw [sameKeys_eq h])
      | (obtain ⟨rfl,h⟩ := h; rw [same_eq h])
      | (obtain ⟨⟨rfl,h₁⟩,h₂⟩ := h; rw [same_eq h₁,same_eq h₂])

  theorem sameKeys_eq {a b} (h : sameKeys a b = true) : a = b := by
    unfold sameKeys at h
    split at h
    · rfl
    · obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp h
      rw [same_eq h,sameKeys_eq t]
    · contradiction
end

end SteleBridge.Ingest
