import Sonatina.ListNat
import Sonatina.BytecodePositions
import Sonatina.EvmLowerEquations
import Sonatina.EvmSpill
import Sonatina.DiagramRun
import Sonatina.LoopSimulation

/-!
# Forward simulation of a lowered wiring diagram in its bytecode

A configuration of a wiring diagram has a place in the bytecode of the lowered diagram: the
code point after the binder of the label of the landing of its destination. `Sim` is this
relation between a configuration and an outcome of the bytecode, as data: the landing, the code
points before the binder, the heap, the identity of the outcome with the start of the code
point, and the evidence that the heap is related to the state.

`EvmLower.Ends w enc Rel MemF` relates the end of a diagram run to a bytecode response: a stop of
the run is the same stop of the bytecode, and an exit of the run is the end of the bytecode with
the stack-resident output words on the stack, the spilled output words in the spill prefix of a
framed `MemCells 0 spill'` memory heap, and a storage heap related to the state.

`BoxesAt` gives the code of each box of the diagram as a part of the bytecode, with the code
points before the part as data (`boxesAt_of_listing`). From it:

- `BoxesAt.branch_entry`, `BoxesAt.op_single_entry`, `BoxesAt.op_shared_entry`,
  `BoxesAt.op_entry`: the parts of the code of a box, with the code points before each part;
- `BoxesAt.landing_split`, `BoxesAt.return_split`: the code points before the binder of the
  label of a landing, and before the binder of the label after a box with shared code;
- `BoxesAt.goes_return`, `EvmLower.Landing.jump_goes`, `PointsAt.goes_sharedJump`,
  `BoxesAt.transfer_sim`, `lowerDiagram_entry_sim`: the paths of returns, jumps, routes, and
  the entry route.

`StepView` decomposes one step of `WiringDiagram.step` into its four cases (`exit`, `opStop`,
`opNext`, `branchNext`) as data (`stepView`), with no catch-all arm. `BoxesAt.stepSim` is the
`StepSim` simulation from `WiringDiagram.Stepped` to `Chain.advance` of the bytecode, with
`Sim` as the state relation and `EvmLower.Ends` as the end relation. `lowerDiagram_loop` and
`lowerDiagram_run` join the entry route and `StepSim.run` by `Loop.afterSteps` into
`Bytecode.runsOfLoop`, turning any run of the diagram into a run of a closed typed form of its
lowered listing. All of these declarations are axiom-free.

At the boundary to `EvmMachine`, the `Prop` theorems (`lowerDiagram_goes`,
`lowerDiagram_goes_stop`, `lowerDiagram_runs_placed`, `lowerDiagram_stops_placed`,
`lowerDiagram_runs`, `lowerDiagram_stops`, `lowerDiagram_runs_assemble`,
`lowerDiagram_stops_assemble`) project relational trajectories (`WiringDiagram.Runs`,
`WiringDiagram.Stops`) through `runs_iff_run` / `stops_iff_run`, `lowerDiagram_run`, and
`closed_adequate`.

References: Leroy, "Formal verification of a realistic compiler", Communications of the ACM
52(7), 2009, for the forward simulation. Rouvoet, Krebbers, Visser, "Intrinsically Typed
Compilation with Nameless Labels", Proc. ACM Program. Lang. 5 (POPL), 2021, for bytecode over
interfaces of labels. Lawrence, "Optimizing compilation with the Value State Dependence Graph",
University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4, and Kondyrev, Spivak, "The
compact double category Int(Poly_★) models control flow and data transformations", 2026, for
shared code with a stored continuation. Wood, "Ethereum: A Secure Decentralised Generalised
Transaction Ledger" (the Ethereum Yellow Paper), Section 9, for the machine.
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower Prelude ListNat
open scoped Prelude

/-! ### Responses at the end of a diagram run -/

namespace EvmLower

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}

/-- The response `y` of a bytecode is the response at the end `e` of a run of a diagram `w`, for
the encoding `enc`, the relation `Rel` between a state and a storage heap, and the memory frame
`MemF` outside the `diagramSpillSlots w` spill slots. -/
def Ends (w : WiringDiagram S) {K : Intf EvmLabel} (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Type) (MemF : Heap Nat Nat → Type) :
    WiringDiagram.End Val Part → Response EvmState EvmStop K → Type
  | .inl e, y => y ≡ .inl (.inl e)
  | .inr out, y =>
    let Ksp := diagramSpillSlots w
    let nStk := outerStk Ksp (w.outerOut.portCount 0)
    (mh' : Heap Nat Nat) × (sh' : Heap Nat Nat) × (spill' : List Nat) × (out.1 ≡ 0) ×
      (out.2.1.length = w.outerOut.portCount 0) ×'
      (y ≡ .inr (none, ((out.2.1.map enc).take nStk, (mh', sh')))) ×
      (spill'.length = Ksp) ×'
      (spill'.take (out.2.1.length - nStk) ≡ (out.2.1.map enc).drop nStk) ×
      PRSA.Star (MemCells 0 spill') MemF mh' × Rel out.2.2 sh'

end EvmLower

/-! ### Local EVM identity and list helpers -/

/-- The identity of two stack entries with an equation. -/
private def identityOfEntryEq : (a b : Entry) → a = b → a ≡ b
  | .word, .word, _ => .refl
  | .ret m, .ret n, h => Identity.cong Entry.ret (identityOfNatEq m n (by cases h; rfl))
  | .word, .ret _, h => nomatch h
  | .ret _, .word, h => nomatch h

/-- The identity of two block keys with an equation. -/
private def identityOfBlockKeyEq : (a b : BlockKey) → a = b → a ≡ b
  | .box i₁ m₁, .box i₂ m₂, h =>
    Identity.cong₂ BlockKey.box (identityOfNatEq i₁ i₂ (by cases h; rfl))
      (identityOfNatEq m₁ m₂ (by cases h; rfl))
  | .shared i₁, .shared i₂, h =>
    Identity.cong BlockKey.shared (identityOfNatEq i₁ i₂ (by cases h; rfl))
  | .after i₁ m₁, .after i₂ m₂, h =>
    Identity.cong₂ BlockKey.after (identityOfNatEq i₁ i₂ (by cases h; rfl))
      (identityOfNatEq m₁ m₂ (by cases h; rfl))
  | .taken i₁ m₁, .taken i₂ m₂, h =>
    Identity.cong₂ BlockKey.taken (identityOfNatEq i₁ i₂ (by cases h; rfl))
      (identityOfNatEq m₁ m₂ (by cases h; rfl))
  | .exit, .exit, _ => .refl
  | .inner i₁ n₁, .inner i₂ n₂, h =>
    Identity.cong₂ BlockKey.inner (identityOfNatEq i₁ i₂ (by cases h; rfl))
      (identityOfNatEq n₁ n₂ (by cases h; rfl))
  | .outer n₁, .outer n₂, h =>
    Identity.cong BlockKey.outer (identityOfNatEq n₁ n₂ (by cases h; rfl))
  | .box _ _, .shared _, h => nomatch h
  | .box _ _, .after _ _, h => nomatch h
  | .box _ _, .taken _ _, h => nomatch h
  | .box _ _, .exit, h => nomatch h
  | .box _ _, .inner _ _, h => nomatch h
  | .box _ _, .outer _, h => nomatch h
  | .shared _, .box _ _, h => nomatch h
  | .shared _, .after _ _, h => nomatch h
  | .shared _, .taken _ _, h => nomatch h
  | .shared _, .exit, h => nomatch h
  | .shared _, .inner _ _, h => nomatch h
  | .shared _, .outer _, h => nomatch h
  | .after _ _, .box _ _, h => nomatch h
  | .after _ _, .shared _, h => nomatch h
  | .after _ _, .taken _ _, h => nomatch h
  | .after _ _, .exit, h => nomatch h
  | .after _ _, .inner _ _, h => nomatch h
  | .after _ _, .outer _, h => nomatch h
  | .taken _ _, .box _ _, h => nomatch h
  | .taken _ _, .shared _, h => nomatch h
  | .taken _ _, .after _ _, h => nomatch h
  | .taken _ _, .exit, h => nomatch h
  | .taken _ _, .inner _ _, h => nomatch h
  | .taken _ _, .outer _, h => nomatch h
  | .exit, .box _ _, h => nomatch h
  | .exit, .shared _, h => nomatch h
  | .exit, .after _ _, h => nomatch h
  | .exit, .taken _ _, h => nomatch h
  | .exit, .inner _ _, h => nomatch h
  | .exit, .outer _, h => nomatch h
  | .inner _ _, .box _ _, h => nomatch h
  | .inner _ _, .shared _, h => nomatch h
  | .inner _ _, .after _ _, h => nomatch h
  | .inner _ _, .taken _ _, h => nomatch h
  | .inner _ _, .exit, h => nomatch h
  | .inner _ _, .outer _, h => nomatch h
  | .outer _, .box _ _, h => nomatch h
  | .outer _, .shared _, h => nomatch h
  | .outer _, .after _ _, h => nomatch h
  | .outer _, .taken _ _, h => nomatch h
  | .outer _, .exit, h => nomatch h
  | .outer _, .inner _ _, h => nomatch h

/-- The identity of two EVM labels with an equation. -/
private def identityOfEvmLabelEq : (a b : EvmLabel) → a = b → a ≡ b
  | (k₁, ψ₁), (k₂, ψ₂), h =>
    Identity.cong₂ Prod.mk (identityOfBlockKeyEq k₁ k₂ (by cases h; rfl))
      (identityOfListEq identityOfEntryEq ψ₁ ψ₂ (by cases h; rfl))

/-- The identity of two landings with an equation. -/
private def identityOfLandingEq : (a b : Landing) → a = b → a ≡ b
  | ⟨l₁, b₁, i₁, s₁, r₁⟩, ⟨l₂, b₂, i₂, s₂, r₂⟩, h =>
    have hl : l₁ ≡ l₂ := identityOfEvmLabelEq l₁ l₂ (by cases h; rfl)
    have hb : b₁ ≡ b₂ := identityOfNatEq b₁ b₂ (by cases h; rfl)
    have hi : i₁ ≡ i₂ := identityOfNatEq i₁ i₂ (by cases h; rfl)
    have hs : s₁ ≡ s₂ := identityOfNatEq s₁ s₂ (by cases h; rfl)
    have hr : r₁ ≡ r₂ := identityOfOptionEq identityOfEvmLabelEq r₁ r₂ (by cases h; rfl)
    Identity.transport
      (fun l => (⟨l₁, b₁, i₁, s₁, r₁⟩ : Landing) ≡ ⟨l, b₂, i₂, s₂, r₂⟩) hl
      (Identity.transport
        (fun b => (⟨l₁, b₁, i₁, s₁, r₁⟩ : Landing) ≡ ⟨l₁, b, i₂, s₂, r₂⟩) hb
        (Identity.transport
          (fun i => (⟨l₁, b₁, i₁, s₁, r₁⟩ : Landing) ≡ ⟨l₁, b₁, i, s₂, r₂⟩) hi
          (Identity.transport
            (fun s => (⟨l₁, b₁, i₁, s₁, r₁⟩ : Landing) ≡ ⟨l₁, b₁, i₁, s, r₂⟩) hs
            (Identity.transport
              (fun r => (⟨l₁, b₁, i₁, s₁, r₁⟩ : Landing) ≡ ⟨l₁, b₁, i₁, s₁, r⟩) hr .refl))))

private theorem minNat_le_left (a b : Nat) : minNat a b ≤ a := by
  unfold minNat
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue h => rw [if_pos h]; exact Nat.le_refl a
  | isFalse h =>
      rw [if_neg h]
      cases Nat.lt_or_ge b a with
      | inl hlt => exact Nat.le_of_lt hlt
      | inr hge => exact False.elim (h hge)

private theorem minNat_le_right (a b : Nat) : minNat a b ≤ b := by
  unfold minNat
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue h => rw [if_pos h]; exact h
  | isFalse h => rw [if_neg h]; exact Nat.le_refl b

private theorem maxNat_le_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue h => rw [if_pos h]; exact h
  | isFalse h => rw [if_neg h]; exact Nat.le_refl a

private theorem maxNat_le_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  cases (inferInstance : Decidable (a ≤ b)) with
  | isTrue h => rw [if_pos h]; exact Nat.le_refl b
  | isFalse h =>
      rw [if_neg h]
      cases Nat.lt_or_ge b a with
      | inl hlt => exact Nat.le_of_lt hlt
      | inr hge => exact False.elim (h hge)

private theorem pred_le_self : ∀ n : Nat, n.pred ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ n

private theorem sub_le_self (a : Nat) : ∀ b : Nat, a - b ≤ a
  | 0 => Nat.le_refl a
  | b + 1 => Nat.le_trans (pred_le_self (a - b)) (sub_le_self a b)

private theorem sub_self_local : ∀ a : Nat, a - a = 0
  | 0 => rfl
  | a + 1 => (Nat.succ_sub_succ a a).trans (sub_self_local a)

private theorem add_sub_cancel_left_local : ∀ (a b : Nat), (a + b) - a = b
  | 0, b => Nat.zero_add b
  | a + 1, b => by
      rw [Nat.succ_add, Nat.succ_sub_succ]
      exact add_sub_cancel_left_local a b

private theorem add_sub_add_left_local : ∀ (a b c : Nat), (a + b) - (a + c) = b - c
  | 0, b, c => by rw [Nat.zero_add, Nat.zero_add]
  | a + 1, b, c => by
      rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ]
      exact add_sub_add_left_local a b c

private theorem le_of_add_le_add_left_local : ∀ {a b c : Nat}, a + b ≤ a + c → b ≤ c
  | 0, _, _, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | a + 1, _, _, h => by
      rw [Nat.succ_add, Nat.succ_add] at h
      exact le_of_add_le_add_left_local (Nat.le_of_succ_le_succ h)

private theorem le_two_mul_local : ∀ n : Nat, n ≤ 2 * n
  | 0 => Nat.le_refl 0
  | n + 1 =>
      have ih := le_two_mul_local n
      have h2 : 2 * (n + 1) = 2 * n + 2 := rfl
      Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_trans (Nat.le_succ (2 * n + 1)) (Nat.le_of_eq h2.symm))

/-- `outerStk K n` never exceeds `n`. -/
theorem outerStk_le (K n : Nat) : outerStk K n ≤ n := by
  unfold outerStk
  cases (inferInstance : Decidable (K = 0)) with
  | isTrue h => rw [if_pos h]; exact Nat.le_refl n
  | isFalse h => rw [if_neg h]; exact minNat_le_right 12 n

/-- When `K ≠ 0`, `outerStk K n ≤ 12`. -/
theorem outerStk_le_twelve {K : Nat} (hne : K ≠ 0) (n : Nat) : outerStk K n ≤ 12 := by
  unfold outerStk
  rw [if_neg hne]
  exact minNat_le_left 12 n

/-- `bypassOnStack K top b` never exceeds `b`. -/
theorem bypassOnStack_le (K top b : Nat) : bypassOnStack K top b ≤ b := by
  unfold bypassOnStack
  cases (inferInstance : Decidable (K = 0)) with
  | isTrue h => rw [if_pos h]; exact Nat.le_refl b
  | isFalse h => rw [if_neg h]; exact minNat_le_right (12 - top) b

/-- When `K ≠ 0`, `bypassOnStack K top b ≤ 12`. -/
theorem bypassOnStack_le_twelve {K : Nat} (hne : K ≠ 0) (top b : Nat) :
    bypassOnStack K top b ≤ 12 := by
  unfold bypassOnStack
  rw [if_neg hne]
  exact Nat.le_trans (minNat_le_left (12 - top) b) (sub_le_self 12 top)

/-- Spilled outer inputs always fit inside `diagramSpillSlots w`. -/
theorem outerInSpill_le_spillSlots {Ty Eff : Type} {S : Signature Ty Eff} (w : WiringDiagram S) :
    w.outerIn.portCount 0 - outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) ≤
      diagramSpillSlots w := by
  cases (inferInstance : Decidable (diagramSpillSlots w = 0)) with
  | isTrue h0 =>
      rw [h0]
      show w.outerIn.portCount 0 - w.outerIn.portCount 0 ≤ 0
      rw [sub_self_local]
      exact Nat.le_refl 0
  | isFalse hne =>
      have hgt : ¬ diagramMaxLive w ≤ 16 := by
        intro hle
        apply hne
        unfold diagramSpillSlots
        rw [if_pos hle]
      unfold outerStk
      rw [if_neg hne]
      unfold diagramSpillSlots
      rw [if_neg hgt]
      exact Nat.le_trans
        (Nat.le_trans (maxNat_le_left _ _) (maxNat_le_left _ _))
        (Nat.le_trans (le_two_mul_local _) (maxNat_le_right 1 _))

/-- Spilled outer outputs always fit inside `diagramSpillSlots w`. -/
theorem outerOutSpill_le_spillSlots {Ty Eff : Type} {S : Signature Ty Eff} (w : WiringDiagram S) :
    w.outerOut.portCount 0 - outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) ≤
      diagramSpillSlots w := by
  cases (inferInstance : Decidable (diagramSpillSlots w = 0)) with
  | isTrue h0 =>
      rw [h0]
      show w.outerOut.portCount 0 - w.outerOut.portCount 0 ≤ 0
      rw [sub_self_local]
      exact Nat.le_refl 0
  | isFalse hne =>
      have hgt : ¬ diagramMaxLive w ≤ 16 := by
        intro hle
        apply hne
        unfold diagramSpillSlots
        rw [if_pos hle]
      unfold outerStk
      rw [if_neg hne]
      unfold diagramSpillSlots
      rw [if_neg hgt]
      exact Nat.le_trans
        (Nat.le_trans (maxNat_le_right _ _) (maxNat_le_left _ _))
        (Nat.le_trans (le_two_mul_local _) (maxNat_le_right 1 _))

/-- Taking from the front of a list at a bound ≥ its length yields the whole list. -/
private def takeOfGe {α : Type} : (xs : List α) → (k : Nat) → xs.length ≤ k → xs.take k ≡ xs
  | [], 0, _ => .refl
  | [], _ + 1, _ => .refl
  | _ :: _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | x :: xs, k + 1, h => Identity.cong (x :: ·) (takeOfGe xs k (Nat.le_of_succ_le_succ h))

/-- Dropping at a bound ≥ the length of a list yields `[]`. -/
private def dropOfGe {α : Type} : (xs : List α) → (k : Nat) → xs.length ≤ k → xs.drop k ≡ []
  | [], 0, _ => .refl
  | [], _ + 1, _ => .refl
  | _ :: _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs, k + 1, h => dropOfGe xs k (Nat.le_of_succ_le_succ h)

/-- Taking from `xs ++ ys` at `k ≥ xs.length` keeps `xs` and takes `k - xs.length` from `ys`. -/
private def takeAppendOfLe {α : Type} :
    (xs ys : List α) → (k : Nat) → xs.length ≤ k →
      (xs ++ ys).take k ≡ xs ++ ys.take (k - xs.length)
  | [], _, _, _ => .refl
  | _ :: _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | x :: xs, ys, k + 1, h =>
      Identity.cong (x :: ·)
        ((takeAppendOfLe xs ys k (Nat.le_of_succ_le_succ h)).trans
          (Identity.cong (fun m => xs ++ ys.take m)
            (Identity.ofEq (Nat.succ_sub_succ k xs.length).symm)))

/-- Dropping from `xs ++ ys` at `k ≥ xs.length` drops `k - xs.length` from `ys`. -/
private def dropAppendOfLe {α : Type} :
    (xs ys : List α) → (k : Nat) → xs.length ≤ k →
      (xs ++ ys).drop k ≡ ys.drop (k - xs.length)
  | [], _, _, _ => .refl
  | _ :: _, _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs, ys, k + 1, h =>
      (dropAppendOfLe xs ys k (Nat.le_of_succ_le_succ h)).trans
        (Identity.cong (fun m => ys.drop m)
          (Identity.ofEq (Nat.succ_sub_succ k xs.length).symm))

/-- Length of `xs.take k` when `k ≤ xs.length`. -/
private theorem length_take_of_le_local {α : Type} : ∀ {k : Nat} {xs : List α},
    k ≤ xs.length → (xs.take k).length = k
  | 0, _, _ => rfl
  | _ + 1, [], h => False.elim (Nat.not_lt_zero _ h)
  | _ + 1, _ :: _, h => congrArg Nat.succ (length_take_of_le_local (Nat.le_of_succ_le_succ h))

/-- Length of `xs.drop k`. -/
private theorem length_drop_eq_local {α : Type} : ∀ (k : Nat) (xs : List α),
    (xs.drop k).length = xs.length - k
  | 0, _ => rfl
  | k + 1, [] => (Nat.zero_sub (k + 1)).symm
  | k + 1, _ :: xs => (length_drop_eq_local k xs).trans (Nat.succ_sub_succ xs.length k).symm

/-- `gather` commutes with `List.take`. -/
private def gatherTake (Lm : List Nat) : (k : Nat) → (P : List Nat) →
    gather Lm (P.take k) ≡ (gather Lm P).take k
  | 0, _ => .refl
  | _ + 1, [] => .refl
  | k + 1, i :: P => Identity.cong (nthD Lm i 0 :: ·) (gatherTake Lm k P)

/-- `gather` commutes with `List.drop`. -/
private def gatherDrop (Lm : List Nat) : (k : Nat) → (P : List Nat) →
    gather Lm (P.drop k) ≡ (gather Lm P).drop k
  | 0, _ => .refl
  | _ + 1, [] => .refl
  | k + 1, _ :: P => gatherDrop Lm k P

/-- Length of `rotateOnce`. -/
private theorem length_rotateOnce_local {α : Type} : ∀ (xs : List α),
    (rotateOnce xs).length = xs.length
  | [] => rfl
  | _ :: t => length_append_add t [_]

/-- Length of `jumpStack`. -/
private theorem length_jumpStack_local {α : Type} {Val : α → Type} (enc : Tagged Val → Nat)
    (lg : Landing) (vals : List (Tagged Val)) :
    (match lg.ret with
      | none => (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
      | some _ => rotateOnce ((vals.drop lg.bypass).map enc) ++ (vals.take lg.bypass).map enc).length =
      vals.length := by
  cases lg.ret with
  | none =>
      exact (length_map_eq enc _).trans
        ((length_append_add _ _).trans (length_drop_add_length_take lg.bypass vals))
  | some _ =>
      rw [length_append_add, length_rotateOnce_local, length_map_eq, length_map_eq]
      exact length_drop_add_length_take lg.bypass vals

/-- The map of a list with its first element moved to its end. -/
private theorem rotateOnce_map_eq {α β : Type} (f : α → β) : ∀ (xs : List α),
    rotateOnce (xs.map f) = (rotateOnce xs).map f
  | [] => rfl
  | x :: t => (map_append_eq f t [x]).symm

/-- The map of the two parts of a list at an index, the second part first, has the length of
the list. -/
private theorem length_map_drop_take {α β : Type} (f : α → β) (k : Nat) (xs : List α) :
    ((xs.drop k ++ xs.take k).map f).length = xs.length :=
  (length_map_eq f _).trans
    ((length_append_add _ _).trans (length_drop_add_length_take k xs))

/-- The number of the code points of a list of opcodes. -/
private def lengthPlainPoints : (c : List Opcode) → (plainPoints c).length ≡ 0 + c.length
  | [] => .refl
  | _ :: c => Identity.cong (· + 1) (lengthPlainPoints c)

/-- The length of a list of code points with the code points of a list of opcodes after it. -/
private def lengthAppendPlainPoints (c : List Opcode) :
    (before : List (Point evmTarget EvmLabel)) →
      (before ++ plainPoints c).length ≡ before.length + c.length
  | [] => lengthPlainPoints c
  | _ :: before =>
      (Identity.cong (· + 1) (lengthAppendPlainPoints c before)).trans
        (succAdd before.length c.length).symm

/-- The two parts of a split are the first `k` elements and the remaining elements, as an
identity. -/
private def splitAtEq {α : Type} : (k : Nat) → (xs : List α) →
    WiringDiagram.splitAt k xs ≡ (xs.take k, xs.drop k)
  | 0, _ => .refl
  | _ + 1, [] => .refl
  | k + 1, x :: xs =>
    Identity.cong (fun p : List α × List α => (x :: p.1, p.2)) (splitAtEq k xs)

/-! ### The `SWAP` of a jump to shared code -/

/-- The code of the `SWAP` below no word is empty. -/
private theorem swapUnder_zero {sw : List Opcode} (h : swapUnder 0 = some sw) : sw = [] := by
  cases h
  rfl

/-- The `SWAP` below `a + 1` words is `SWAP(a + 1)`, for `a` below 16. -/
private theorem swapUnder_succ {a : Nat} {sw : List Opcode} (h : swapUnder (a + 1) = some sw) :
    ∃ hlt : a < 16, sw = [.swap ⟨a, hlt⟩] := by
  have h' : (match swapOpcode a with
    | none => none
    | some d => some [d]) = some sw := h
  cases hso : swapOpcode a with
  | none =>
    rw [hso] at h'
    cases h'
  | some d =>
    rw [hso] at h'
    cases h'
    exact (swapOpcode_eq_some hso).elim fun hlt hd => ⟨hlt, congrArg (fun o => [o]) hd⟩

/-! ### The values of a route -/

/-- A route with a result has the destination of the result, and the pull of its sources gives
the values of the result. -/
private theorem routeVals_parts {α : Type} {r : WireRoute} {vals vs : List α} {d : Dest}
    (h : WiringDiagram.routeVals r vals = some (d, vs)) :
    r.dest = d ∧ PolyMap.pullPorts r.portSrc vals = some vs := by
  unfold WiringDiagram.routeVals at h
  cases hp : PolyMap.pullPorts r.portSrc vals with
  | none =>
    rw [hp] at h
    cases h
  | some ws =>
    rw [hp] at h
    cases h
    exact ⟨rfl, rfl⟩

/-! ### Routes and landings in the bytecode -/

section Routes

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}

/-- The stack-resident words at a landing with the values `vals`: the inputs on top of the
stack-resident bypass words, and for a box with shared code the address of the label after the box
between them. -/
def landingStack (enc : Tagged Val → Nat) (addr : EvmLabel → Nat) (lg : Landing)
    (vals : List (Tagged Val)) : List Nat :=
  match lg.ret with
  | none => ((vals.drop lg.bypass ++ vals.take lg.bypass).map enc).take lg.stkSize
  | some ℓ =>
      (vals.drop lg.bypass).map enc ++
        addr ℓ :: ((vals.take lg.bypass).map enc).take (lg.stkSize - lg.ins)

/-- The full logical vector before the jump to a landing with the values `vals`. -/
def jumpStack (enc : Tagged Val → Nat) (lg : Landing) (vals : List (Tagged Val)) : List Nat :=
  match lg.ret with
  | none => (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
  | some _ => rotateOnce ((vals.drop lg.bypass).map enc) ++ (vals.take lg.bypass).map enc

/-- The spilled words at a landing with the values `vals`: the suffix of `jumpStack` beyond the
`lg.stkSize` stack-resident words. -/
def landingSpill (enc : Tagged Val → Nat) (lg : Landing) (vals : List (Tagged Val)) : List Nat :=
  (jumpStack enc lg vals).drop lg.stkSize

/-- The outcome `out` of the bytecode `b` is at the configuration `cfg` of the diagram: the
start of the code point after the binder of the label of the landing of its destination, with
the stack of the landing, a framed spill region whose prefix matches `landingSpill`, and a storage
heap related to the state. -/
structure Sim (w : WiringDiagram S) (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Type) (addr : EvmLabel → Nat) {ψ₁ ψ₂ : List Entry}
    {K : Intf EvmLabel} (b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K)
    (MemF : Heap Nat Nat → Type)
    (cfg : WiringDiagram.Config Val Part)
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) : Type where
  /-- The landing of the destination. -/
  lg : Landing
  /-- The code points before the binder of the label of the landing. -/
  before : List (Point evmTarget EvmLabel)
  /-- The concrete contents of the `diagramSpillSlots w` spill slots. -/
  spill : List Nat
  /-- The memory heap of the outcome. -/
  memHeap : Heap Nat Nat
  /-- The storage heap of the outcome. -/
  heap : Heap Nat Nat
  /-- The destination has the landing `lg`. -/
  landing_eq : landing w cfg.dest = some lg
  /-- The values are the bypass values and the other values of the landing. -/
  length_eq : cfg.vals.length = lg.bypass + lg.ins
  /-- The spill buffer has `diagramSpillSlots w` slots. -/
  spill_len : spill.length = diagramSpillSlots w
  /-- The live spill prefix agrees with `landingSpill`. -/
  spill_eq : spill.take (cfg.vals.length - lg.stkSize) ≡ landingSpill enc lg cfg.vals
  /-- The bytecode binds the label of the landing after the code points `before`. -/
  split : ∃ after, b.listing = before ++ .label lg.label :: after
  /-- The outcome is the start of the code point after the binder, with the stack of the
  landing. -/
  out_eq : out ≡ Chain.start b (before.length + 1)
    (landingStack enc addr lg cfg.vals, (memHeap, heap))
  /-- The memory heap splits into `MemCells 0 spill` and the frame `MemF`. -/
  mem_star : PRSA.Star (MemCells 0 spill) MemF memHeap
  /-- The storage heap is related to the state. -/
  rel : Rel cfg.state heap

/-- The code of each box of a diagram is a part of the bytecode `b`, after code points that
are data, and `b` binds the label of the exit. The bytecode has no import and binds no label
two times, and the address of each of its binders is below `2 ^ 16` and is the address of no
other binder. -/
structure BoxesAt (ops : OpCode S) (w : WiringDiagram S) (addr : EvmLabel → Nat)
    {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} (b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K) :
    Type where
  /-- The bytecode has no import. -/
  closed : K.imp = []
  /-- The bytecode binds no label two times. -/
  nodup : (binders b.listing).Nodup
  /-- The address of each binder is below `2 ^ 16`. -/
  bound : ∀ ℓ ∈ binders b.listing, addr ℓ < 2 ^ 16
  /-- The address of each binder is the address of no other binder. -/
  inj : ∀ ℓ ∈ binders b.listing, ∀ ℓ' ∈ binders b.listing, addr ℓ' = addr ℓ → ℓ' = ℓ
  /-- The code of a box, and the code points of the bytecode before it. -/
  box : (i : Nat) → (bspec : BoxSpec S) → nth? w.boxes i = some bspec →
    (before : List (Point evmTarget EvmLabel)) ×' (c : List (Point evmTarget EvmLabel)) ×'
      (lowerBox ops w i bspec = some c ∧ PointsAt b.listing before c)
  /-- The code points of the bytecode before the binder of the label of the exit. -/
  exit : (before : List (Point evmTarget EvmLabel)) ×'
    (∃ after, b.listing = before ++ .label (exitLabel w) :: after)

variable {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat} {ψ₁ ψ₂ : List Entry}
  {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {MemF : Heap Nat Nat → Type}

/-- The landing of a destination at a box is the landing of the bypass case of the box, and a
destination at no box has no landing. -/
theorem EvmLower.landing_box (w : WiringDiagram S) (i m c : Nat) :
    landing w (.box i m c) =
      match nth? w.boxes i with
      | none => none
      | some bspec => boxLanding (diagramSpillSlots w) i m bspec :=
  rfl

/-- Any landing with a shared-code return label keeps all `lg.ins` inputs on the stack. -/
private theorem landing_ret_ins_le {w : WiringDiagram S} {d : Dest} {lg : Landing} {ℓ : EvmLabel}
    (h : landing w d = some lg) (hret : lg.ret = some ℓ) : lg.ins ≤ lg.stkSize := by
  cases d with
  | exit c =>
      cases c with
      | zero => cases h; cases hret
      | succ _ => cases h
  | box i m c =>
      rw [landing_box] at h
      cases hbx : nth? w.boxes i with
      | none => rw [hbx] at h; cases h
      | some bspec =>
          rw [hbx] at h
          cases hkind : bspec.kind with
          | branch boolTy =>
              rw [(boxLanding_branch hkind h).2.2] at hret
              cases hret
          | op o =>
              rcases boxLanding_op hkind h with ⟨_, _, hcase⟩
              cases hcase with
              | inl hone =>
                  rcases hone with ⟨_, _, hlg⟩
                  rw [hlg] at hret
                  cases hret
              | inr hmore =>
                  rcases hmore with ⟨_, _, _, _, hlg⟩
                  rw [hlg]
                  exact Nat.le_add_right _ _

/-- The code of a bypass case of a branch box in the bytecode: the code points before the case,
the routes after the box, and the code of the route of each flag. -/
def BoxesAt.branch_entry (ctx : BoxesAt ops w addr b) {i m : Nat}
    {bspec : BoxSpec S} {boolTy : Ty} {B : List Ty} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .branch boolTy) (hB : nth? bspec.bypass m = some B) :
    let stkB := bypassOnStack (diagramSpillSlots w) 1 B.length
    (before : List (Point evmTarget EvmLabel)) ×' (routes : List (Option WireRoute)) ×'
      (tT : List (Point evmTarget EvmLabel)) ×' (tF : List (Point evmTarget EvmLabel)) ×'
      (nth? w.afterBox i = some routes ∧ stkB + 2 ≤ 1024 ∧
        transferAt w B.length 0 stkB routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT ∧
        transferAt w B.length 0 stkB routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF ∧
        PointsAt b.listing before
          (.label (boxLabel i m (1 + stkB)) :: .jump .iftrue (takenLabel i m stkB) ::
            (tF ++ .label (takenLabel i m stkB) :: tT))) :=
  match ctx.box i bspec hbox with
  | ⟨before, c, hc⟩ =>
    match hr : nth? w.afterBox i with
    | none => False.elim (by
        have h := hc.1
        unfold lowerBox at h
        rw [hr] at h
        cases h)
    | some routes =>
      have hcases : concatCases (branchCase w i boolTy routes) 0 bspec.bypass = some c := by
        have h := hc.1
        unfold lowerBox at h
        rw [hr, hkind] at h
        exact h
      match concatCases_nth hcases hB with
      | ⟨X, c', Y, hX⟩ =>
        match branchCase_eq_some (m := m) (Nat.zero_add m ▸ hX.2) with
        | ⟨tT, tF, hparts⟩ => ⟨before ++ X, routes, tT, tF, by
            have hP := hc.2
            rw [hX.1, hparts.2.2.2] at hP
            exact ⟨rfl, hparts.1, hparts.2.1, hparts.2.2.1, hP.middle⟩⟩

/-- The code of an operation box with one bypass case in the bytecode: the code points before
the box, the routes after the box, and the code of its route. -/
def BoxesAt.op_single_entry (ctx : BoxesAt ops w addr b) {i : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B : List Ty} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .op o) (hby : bspec.bypass = [B]) :
    let Ksp := diagramSpillSlots w
    let a := (S.inVals o).length
    let q := (S.outVals o).length
    let stkB := bypassOnStack Ksp (maxNat a q) B.length
    (before : List (Point evmTarget EvmLabel)) ×' (routes : List (Option WireRoute)) ×'
      (tc : List (Point evmTarget EvmLabel)) ×'
      (nth? w.afterBox i = some routes ∧
        ((Ksp = 0 ∨ maxNat a q ≤ 12) ∧ a + ops.extra o + stkB ≤ 1024) ∧
        transferAt w B.length q (q + stkB) routes
          (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) = some tc ∧
        PointsAt b.listing before
          (.label (boxLabel i 0 (a + stkB)) ::
            (ops.code o (Entry.words stkB) (.inner i) ++ tc))) :=
  match ctx.box i bspec hbox with
  | ⟨before, c, hc⟩ =>
    match hr : nth? w.afterBox i with
    | none => False.elim (by
        have h := hc.1
        unfold lowerBox at h
        rw [hr] at h
        cases h)
    | some routes =>
      have hcode : opBoxCode ops w i o B routes = some c := by
        have h := hc.1
        unfold lowerBox at h
        rw [hr, hkind, hby] at h
        exact h
      match opBoxCode_eq_some hcode with
      | ⟨tc, hparts⟩ => ⟨before, routes, tc, by
          have hP := hc.2
          rw [hparts.2.2] at hP
          exact ⟨rfl, hparts.1, hparts.2.1, hP⟩⟩

/-- The code of an operation box with shared code in the bytecode, for the bypass case `m`: the
code points before the shared code, the code points before the code after the box for the
case, the routes after the box, the return of the shared code, and the code of the route of the
case. -/
def BoxesAt.op_shared_entry (ctx : BoxesAt ops w addr b) {i m : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B B₀ B₁ : List Ty} {Bs : List (List Ty)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hby : bspec.bypass = B₀ :: B₁ :: Bs) (hB : nth? bspec.bypass m = some B) :
    let Ksp := diagramSpillSlots w
    let a := (S.inVals o).length
    let q := (S.outVals o).length
    let stkB := bypassOnStack Ksp (maxNat a q + 1) B₀.length
    (before : List (Point evmTarget EvmLabel)) ×' (before' : List (Point evmTarget EvmLabel)) ×'
      (routes : List (Option WireRoute)) ×' (rc : List (Point evmTarget EvmLabel)) ×'
      (tc : List (Point evmTarget EvmLabel)) ×'
      (nth? w.afterBox i = some routes ∧
        ((Ksp = 0 ∨ maxNat a q ≤ 11) ∧ a + ops.extra o + (stkB + 1) ≤ 1024) ∧
        returnCode (afterLabels i (q + stkB) 0 (B₀ :: B₁ :: Bs)) q = some rc ∧
        B.length = B₀.length ∧
        transferAt w B₀.length q (q + stkB) routes
          (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) = some tc ∧
        PointsAt b.listing before
          (.label (sharedLabel i a (q + stkB) stkB) ::
            (ops.code o (.ret (q + stkB) :: Entry.words stkB) (.inner i) ++ rc)) ∧
        PointsAt b.listing before' (.label (afterLabel i m (q + stkB)) :: tc)) :=
  match ctx.box i bspec hbox with
  | ⟨before, c, hc⟩ =>
    match hr : nth? w.afterBox i with
    | none => False.elim (by
        have h := hc.1
        unfold lowerBox at h
        rw [hr] at h
        cases h)
    | some routes =>
      have hcode : sharedBoxCode ops w i o B₀.length (B₀ :: B₁ :: Bs) routes = some c := by
        have h := hc.1
        unfold lowerBox at h
        rw [hr, hkind, hby] at h
        exact h
      match sharedBoxCode_eq_some hcode with
      | ⟨rc, ac, hshared⟩ =>
        match concatCases_nth hshared.2.2.1 (hby ▸ hB) with
        | ⟨X, c', Y, hX⟩ =>
          match afterCase_eq_some (m := m) (Nat.zero_add m ▸ hX.2) with
          | ⟨tc, hafter⟩ =>
            let stkB := bypassOnStack (diagramSpillSlots w)
              (maxNat (S.inVals o).length (S.outVals o).length + 1) B₀.length
            ⟨before,
              before ++ (.label (sharedLabel i (S.inVals o).length
                  ((S.outVals o).length + stkB) stkB) ::
                (ops.code o (.ret ((S.outVals o).length + stkB) :: Entry.words stkB)
                  (.inner i) ++ (rc ++ X))),
              routes, rc, tc, by
                have hP := hc.2
                rw [hshared.2.2.2, hX.1, hafter.2.2] at hP
                refine ⟨rfl, hshared.1, hshared.2.1, hafter.1, hafter.2.1, ?_, ?_⟩
                · refine PointsAt.left (g := X ++
                    Point.label (afterLabel i m ((S.outVals o).length + stkB)) :: tc ++ Y) ?_
                  rw [List.cons_append, list_append_assoc]
                  exact hP
                · refine PointsAt.middle (y := Y) ?_
                  rw [List.cons_append, List.cons_append, list_append_assoc, list_append_assoc,
                    list_append_assoc]
                  rw [list_append_assoc] at hP
                  exact hP⟩

/-- The code points of the bytecode before the binder of the label after a box with shared
code, for a landing with this label. -/
def BoxesAt.return_split (ctx : BoxesAt ops w addr b) {d : Dest} {lg : Landing} {ℓ : EvmLabel}
    (h : landing w d = some lg) (hret : lg.ret = some ℓ) :
    (a' : List (Point evmTarget EvmLabel)) ×' ∃ c, b.listing = a' ++ .label ℓ :: c :=
  match d, h with
  | .exit 0, h => False.elim (by
      cases h
      cases hret)
  | .exit (_ + 1), h => False.elim (by cases h)
  | .box i m _, h =>
    match hbx : nth? w.boxes i with
    | none => False.elim (by
        rw [landing_box, hbx] at h
        cases h)
    | some bspec =>
      have hlg : boxLanding (diagramSpillSlots w) i m bspec = some lg := by
        rw [landing_box, hbx] at h
        exact h
      match hkind : bspec.kind with
      | .branch boolTy => False.elim (by
          rw [(boxLanding_branch hkind hlg).2.2] at hret
          cases hret)
      | .op o =>
        match boxLanding_op hkind hlg with
        | ⟨_, _, .inl ⟨_, hone⟩⟩ => False.elim (by
            rw [hone.2] at hret
            cases hret)
        | ⟨_, hB, .inr ⟨_, _, _, hmore⟩⟩ =>
          match ctx.op_shared_entry hbx hkind hmore.1 hB with
          | ⟨_, before', _, _, _, hparts⟩ => ⟨before', by
              rw [hmore.2] at hret
              cases hret
              exact hparts.2.2.2.2.2.2.head⟩

/-- The code points of the bytecode before the binder of the label of a landing. The bytecode
binds the label after a box with shared code. -/
def BoxesAt.landing_split (ctx : BoxesAt ops w addr b) {d : Dest} {lg : Landing}
    (h : landing w d = some lg) :
    (a : List (Point evmTarget EvmLabel)) ×'
      ((∃ c, b.listing = a ++ .label lg.label :: c) ∧
        ∀ ℓ, lg.ret = some ℓ → ℓ ∈ binders b.listing) :=
  have hret : ∀ ℓ, lg.ret = some ℓ → ℓ ∈ binders b.listing := fun _ hℓ =>
    (ctx.return_split h hℓ).2.elim fun _ hc => mem_binders_of_split hc
  match d, h with
  | .exit 0, h => ⟨ctx.exit.1, by
      cases h
      exact ctx.exit.2, hret⟩
  | .exit (_ + 1), h => False.elim (by cases h)
  | .box i m _, h =>
    match hbx : nth? w.boxes i with
    | none => False.elim (by
        rw [landing_box, hbx] at h
        cases h)
    | some bspec =>
      have hlg : boxLanding (diagramSpillSlots w) i m bspec = some lg := by
        rw [landing_box, hbx] at h
        exact h
      match hkind : bspec.kind with
      | .branch boolTy =>
        match boxLanding_branch hkind hlg with
        | ⟨_, hB⟩ =>
          match ctx.branch_entry hbx hkind hB.1 with
          | ⟨before, _, _, _, hparts⟩ => ⟨before, by
              rw [hB.2]
              exact hparts.2.2.2.2.head, hret⟩
      | .op o =>
        match boxLanding_op hkind hlg with
        | ⟨_, _, .inl ⟨_, hone⟩⟩ =>
          match ctx.op_single_entry hbx hkind hone.1 with
          | ⟨before, _, _, hparts⟩ => ⟨before, by
              rw [hone.2]
              exact hparts.2.2.2.head, hret⟩
        | ⟨_, hB, .inr ⟨_, _, _, hmore⟩⟩ =>
          match ctx.op_shared_entry hbx hkind hmore.1 hB with
          | ⟨before, _, _, _, _, hparts⟩ => ⟨before, by
              rw [hmore.2]
              exact hparts.2.2.2.2.2.1.head, hret⟩

/-- A return point with the address of its reference `ℓ` on the stack goes to the code point
after the binder of `ℓ`. -/
def BoxesAt.goes_return (ctx : BoxesAt ops w addr b) {ℓs : List EvmLabel} {ℓ : EvmLabel}
    {before f a : List (Point evmTarget EvmLabel)} {st : List Nat} {r : EvmRes}
    (hP : PointsAt b.listing before (.ret .jump ℓs :: f))
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (hmem : ℓ ∈ ℓs) :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length (addr ℓ :: st, r))
      (Chain.start b (a.length + 1) (st, r)) :=
  hP.goes_return ctx.closed ctx.nodup hℓ hmem fun ℓ' hℓ' =>
    ctx.inj ℓ (hℓ.elim fun _ hc => mem_binders_of_split hc) ℓ'
      (hP.head.elim fun _ hl =>
        b.references_closed ctx.closed (mem_references_ret hℓ' hl))

/-- The words at the sources of a route, in the order of a landing, are the stack before the
jump to the landing. -/
theorem gather_order {lg : Landing} {vals : List (Tagged Val)} {Lm P : List Nat}
    (h : vals.map enc = gather Lm P) : gather Lm (lg.order P) = jumpStack enc lg vals := by
  have h' : vals.map enc = P.map (fun i => nthD Lm i 0) := h
  unfold Landing.order jumpStack
  cases lg.ret with
  | none =>
    show (P.drop lg.bypass ++ P.take lg.bypass).map (fun i => nthD Lm i 0) =
      (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
    rw [map_append_eq, map_append_eq, map_drop_eq, map_take_eq, map_drop_eq, map_take_eq, h']
  | some _ =>
    show (rotateOnce (P.drop lg.bypass) ++ P.take lg.bypass).map (fun i => nthD Lm i 0) =
      rotateOnce ((vals.drop lg.bypass).map enc) ++ (vals.take lg.bypass).map enc
    rw [map_append_eq, ← rotateOnce_map_eq, map_drop_eq, map_take_eq, map_drop_eq, map_take_eq,
      h']

/-- The words of the stack `outs ++ byp` at the stack indices of the sources of a route, in the
order of a landing, are the stack before the jump to the landing with the values of the
route. -/
theorem gather_route {lg : Landing} {byp outs vals : List (Tagged Val)} {P : List Nat}
    (hpull : PolyMap.pullPorts P (byp ++ outs) = some vals) :
    gather ((outs ++ byp).map enc) ((lg.order P).map (stackIndex byp.length outs.length)) =
      jumpStack enc lg vals := by
  have hvals := pullPorts_gather enc hpull
  have hrange : ∀ i ∈ lg.order P, i < (byp.map enc).length + (outs.map enc).length := by
    intro i hi
    have hlt := hvals.2 i (Landing.mem_order hi)
    rw [length_append_add] at hlt
    rw [length_map_eq, length_map_eq]
    exact hlt
  have hg := gather_stackIndex (byp.map enc) (outs.map enc) hrange
  rw [length_map_eq, length_map_eq, ← map_append_eq, ← map_append_eq] at hg
  exact hg.trans (gather_order hvals.1)

/-- The jump to shared code with the inputs `X` on top of the bypass words `Y`, the first
input at the end of the inputs: the push of the address of the label `ℓ`, the `SWAP` that puts
the address below the inputs, and the jump to the label of the shared code. -/
def PointsAt.goes_sharedJump {ℓ label : EvmLabel} {sw : List Opcode}
    {before a : List (Point evmTarget EvmLabel)} {X : List Nat}
    (hP : PointsAt b.listing before
      (.jump .pushLabel ℓ :: (plainPoints sw ++ [.jump .goto label])))
    (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    (hsw : swapUnder X.length = some sw) (hℓ : ∃ c, b.listing = a ++ .label label :: c)
    (ha : addr ℓ < 2 ^ 16) {Y : List Nat} (hb : (X ++ Y).length + 2 ≤ 1024)
    {r : EvmRes} :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length (rotateOnce X ++ Y, r))
      (Chain.start b (a.length + 1) (X ++ addr ℓ :: Y, r)) :=
  match X, hsw, hb with
  | [], hsw, hb =>
    have hP' : PointsAt b.listing before
        [Point.jump EvmJump.pushLabel ℓ, Point.jump EvmJump.goto label] := by
      rw [swapUnder_zero hsw] at hP
      exact hP
    Bytecode.Goes.trans (hP'.goes_pushLabel (st := Y) ha (Nat.le_of_succ_le hb))
      (Identity.transport
        (fun n => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b n (addr ℓ :: Y, r))
          (Chain.start b (a.length + 1) (addr ℓ :: Y, r)))
        (lengthAppendSingle (Point.jump EvmJump.pushLabel ℓ) before)
        (hP'.tail.goes_goto closed hn hℓ hb))
  | x :: t, hsw, hb =>
    have hlt : t.length < 16 := (swapUnder_succ hsw).elim fun hlt _ => hlt
    have hP' : PointsAt b.listing before
        [Point.jump EvmJump.pushLabel ℓ, Point.plain (Opcode.swap ⟨t.length, hlt⟩),
          Point.jump EvmJump.goto label] :=
      (swapUnder_succ hsw).elim fun _ hs => by
        rw [hs] at hP
        exact hP
    have hb₁ : (t ++ x :: Y).length + 1 ≤ 1024 := by
      rw [length_append_cons_eq]
      exact Nat.le_of_succ_le hb
    have hb₂ : (t ++ addr ℓ :: Y).length + 1 + 1 ≤ 1024 := by
      rw [length_append_cons_eq]
      exact hb
    Identity.transport
      (fun st => Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (st, r))
        (Chain.start b (a.length + 1) (x :: (t ++ addr ℓ :: Y), r)))
      (appendSingleAppend x Y t).symm
      (Bytecode.Goes.trans (hP'.goes_pushLabel (st := t ++ x :: Y) ha hb₁)
        (Identity.transport
          (fun n => Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b n (addr ℓ :: (t ++ x :: Y), r))
            (Chain.start b (a.length + 1) (x :: (t ++ addr ℓ :: Y), r)))
          (lengthAppendSingle (Point.jump EvmJump.pushLabel ℓ) before)
          (Bytecode.Goes.trans
            (hP'.tail.goes_swap ⟨t.length, hlt⟩ (exchange_append (addr ℓ) t x Y)
              (Nat.le_of_succ_le hb₂))
            (Identity.transport
              (fun n => Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b n (x :: (t ++ addr ℓ :: Y), r))
                (Chain.start b (a.length + 1) (x :: (t ++ addr ℓ :: Y), r)))
              (lengthAppendSingle (Point.plain (Opcode.swap ⟨t.length, hlt⟩))
                (before ++ [Point.jump EvmJump.pushLabel ℓ]))
              (hP'.tail.tail.goes_goto closed hn hℓ hb₂)))))

/-- The jump to a landing: from the stack-resident prefix of `jumpStack` to the stack of the
landing, at the code point after the binder of its label. -/
def EvmLower.Landing.jump_goes (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {lg : Landing} {jc before a : List (Point evmTarget EvmLabel)}
    (hj : lg.jump = some jc) (hP : PointsAt b.listing before jc)
    (hℓ : ∃ c, b.listing = a ++ .label lg.label :: c)
    (hret : ∀ ℓ, lg.ret = some ℓ → addr ℓ < 2 ^ 16) {vals : List (Tagged Val)}
    (hlen : vals.length = lg.bypass + lg.ins)
    (hstkLe : lg.stkSize ≤ lg.bypass + lg.ins)
    (hinsLe : ∀ ℓ, lg.ret = some ℓ → lg.ins ≤ lg.stkSize)
    (hb : lg.stkSize + 2 ≤ 1024)
    {r : EvmRes} :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((jumpStack enc lg vals).take lg.stkSize, r))
      (Chain.start b (a.length + 1) (landingStack enc addr lg vals, r)) :=
  match lg, hj, hℓ, hret, hlen, hstkLe, hinsLe, hb with
  | ⟨label, bypass, ins, stkSize, none⟩, hj, hℓ, _, hlen, hstkLe, _, hb =>
    have hP' : PointsAt b.listing before [Point.jump EvmJump.goto label] := by
      cases hj
      exact hP
    have htakeLen : (((vals.drop bypass ++ vals.take bypass).map enc).take stkSize).length =
        stkSize :=
      length_take_of_le_local (by
        rw [length_map_drop_take, hlen]
        exact hstkLe)
    hP'.goes_goto (st := ((vals.drop bypass ++ vals.take bypass).map enc).take stkSize)
      closed hn hℓ (by
        rw [htakeLen]
        exact Nat.le_of_succ_le hb)
  | ⟨label, bypass, ins, stkSize, some ℓ⟩, hj, hℓ, hret, hlen, hstkLe, hinsLe, hb =>
    have hj' : (match swapUnder ins with
        | none => none
        | some sw => some (Point.jump EvmJump.pushLabel ℓ ::
            (plainPoints sw ++ [Point.jump EvmJump.goto label]))) = some jc := hj
    match hsw : swapUnder ins with
    | none => False.elim (by
        rw [hsw] at hj'
        cases hj')
    | some sw =>
      have hP' : PointsAt b.listing before
          (Point.jump EvmJump.pushLabel ℓ ::
            (plainPoints sw ++ [Point.jump EvmJump.goto label])) := by
        rw [hsw] at hj'
        cases hj'
        exact hP
      have hins : ins ≤ stkSize := hinsLe ℓ rfl
      have hXlen : ((vals.drop bypass).map enc).length = ins :=
        (length_map_eq enc _).trans (length_drop_of_add bypass vals hlen)
      have hRotLen : (rotateOnce ((vals.drop bypass).map enc)).length = ins :=
        (length_rotateOnce_local _).trans hXlen
      have hBypLen : ((vals.take bypass).map enc).length = bypass :=
        (length_map_eq enc _).trans (length_take_of_add bypass vals hlen)
      have hSubLe : stkSize - ins ≤ bypass := by
        have h1 : ins + (stkSize - ins) = stkSize := add_sub_eq_of_le hins
        have h2 : ins + (stkSize - ins) ≤ ins + bypass := by
          rw [h1, Nat.add_comm ins bypass]
          exact hstkLe
        exact le_of_add_le_add_left_local h2
      have hYlen : (((vals.take bypass).map enc).take (stkSize - ins)).length = stkSize - ins :=
        length_take_of_le_local (by rw [hBypLen]; exact hSubLe)
      let hStart : (rotateOnce ((vals.drop bypass).map enc) ++ (vals.take bypass).map enc).take
            stkSize ≡
          rotateOnce ((vals.drop bypass).map enc) ++
            ((vals.take bypass).map enc).take (stkSize - ins) :=
        (takeAppendOfLe (rotateOnce ((vals.drop bypass).map enc)) ((vals.take bypass).map enc)
          stkSize (by rw [hRotLen]; exact hins)).trans
          (Identity.cong
            (fun m => rotateOnce ((vals.drop bypass).map enc) ++ ((vals.take bypass).map enc).take m)
            (Identity.cong (stkSize - ·) (identityOfNatEq _ _ hRotLen)))
      Identity.transport
        (fun st => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b before.length (st, r))
          (Chain.start b (a.length + 1)
            ((vals.drop bypass).map enc ++
              addr ℓ :: ((vals.take bypass).map enc).take (stkSize - ins), r)))
        hStart.symm
        (hP'.goes_sharedJump
          (X := (vals.drop bypass).map enc)
          (Y := ((vals.take bypass).map enc).take (stkSize - ins))
          closed hn
          ((congrArg swapUnder hXlen).trans hsw)
          hℓ (hret ℓ rfl) (by
            rw [length_append_add, hXlen, hYlen, add_sub_eq_of_le hins]
            exact hb))

/-- The code of a route takes the bytecode from the stack-resident prefix of `outs ++ bypass` and
the matching spill prefix to the configuration at the end of the route: the outcome at the end, the
path of steps, and the relation of the outcome to the configuration. -/
def BoxesAt.transfer_sim (ctx : BoxesAt ops w addr b) {nb q nStk : Nat} {r : WireRoute}
    {tc before : List (Point evmTarget EvmLabel)} (ht : transfer w nb q nStk r = some tc)
    (hP : PointsAt b.listing before tc) {byp outs : List (Tagged Val)} (hnb : byp.length = nb)
    (hq : outs.length = q) {d : Dest} {vals : List (Tagged Val)}
    (hr : WiringDiagram.routeVals r (byp ++ outs) = some (d, vals)) {s : State Part}
    {spill : List Nat} {mh sh : Heap Nat Nat}
    (hspillLen : spill.length = diagramSpillSlots w)
    (hspillTake : spill.take (nb + q - nStk) ≡ ((outs ++ byp).map enc).drop nStk)
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh) (hrel : Rel s sh) :
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (((outs ++ byp).map enc).take nStk, (mh, sh))) out ×
      Sim w enc Rel addr b MemF ⟨d, vals, s⟩ out :=
  match transfer_eq_some ht with
  | ⟨lg, sc, jc, hparts⟩ =>
    match ctx.landing_split hparts.1 with
    | ⟨a, hsplit⟩ =>
      have hroute := routeVals_parts hr
      have hvlen : vals.length = r.portSrc.length :=
        (length_map_eq enc vals).symm.trans
          ((congrArg List.length (pullPorts_gather enc hroute.2).1).trans
            (length_map_eq _ r.portSrc))
      have hlen : vals.length = lg.bypass + lg.ins := hvlen.trans hparts.2.1
      have hPs : PointsAt b.listing before (plainPoints sc ++ jc) := by
        rw [hparts.2.2.2.1] at hP
        exact hP
      have hstack : gather ((outs ++ byp).map enc)
          ((lg.order r.portSrc).map (stackIndex nb q)) = jumpStack enc lg vals := by
        rw [← hnb, ← hq]
        exact gather_route hroute.2
      have hsrcLen : ((outs ++ byp).map enc).length = nb + q := by
        rw [length_map_eq, length_append_add, hq, hnb, Nat.add_comm]
      have hjsLen : (jumpStack enc lg vals).length = vals.length :=
        length_jumpStack_local enc lg vals
      match (inferInstance : Decidable (diagramSpillSlots w = 0)) with
      | isTrue h0 =>
        have hzero : nStk = nb + q ∧ lg.stkSize = lg.bypass + lg.ins ∧
            nb + q + r.portSrc.length + 2 ≤ 1024 ∧
            shuffle (nb + q) ((lg.order r.portSrc).map (stackIndex nb q)) = some sc := by
          have h := hparts.2.2.2.2
          rw [if_pos h0] at h
          exact h
        let hstartTake : ((outs ++ byp).map enc).take nStk ≡ (outs ++ byp).map enc :=
          takeOfGe ((outs ++ byp).map enc) nStk (by rw [hsrcLen, hzero.1]; exact Nat.le_refl _)
        let hjmpTake : (jumpStack enc lg vals).take lg.stkSize ≡ jumpStack enc lg vals :=
          takeOfGe (jumpStack enc lg vals) lg.stkSize
            (by rw [hjsLen, hlen, hzero.2.1]; exact Nat.le_refl _)
        let hgoSh : Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b before.length (((outs ++ byp).map enc).take nStk, (mh, sh)))
            (Chain.start b (before.length + sc.length)
              ((jumpStack enc lg vals).take lg.stkSize, (mh, sh))) :=
          Identity.transport
            (fun st => Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b before.length (st, (mh, sh)))
              (Chain.start b (before.length + sc.length)
                ((jumpStack enc lg vals).take lg.stkSize, (mh, sh))))
            hstartTake.symm
            (Identity.transport
              (fun st => Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b before.length ((outs ++ byp).map enc, (mh, sh)))
                (Chain.start b (before.length + sc.length) (st, (mh, sh))))
              hjmpTake.symm
              (Identity.transport
                (fun st => Bytecode.Goes addr (evmSemantics cd) b
                  (Chain.start b before.length (st, (mh, sh)))
                  (Chain.start b (before.length + sc.length) (jumpStack enc lg vals, (mh, sh))))
                (appendNil ((outs ++ byp).map enc))
                (Identity.transport
                  (fun st => Bytecode.Goes addr (evmSemantics cd) b
                    (Chain.start b before.length ((outs ++ byp).map enc ++ [], (mh, sh)))
                    (Chain.start b (before.length + sc.length) (st, (mh, sh))))
                  ((appendNil _).trans (Identity.ofEq hstack))
                  (hPs.goes_shuffle (st := (outs ++ byp).map enc) (rest := []) hzero.2.2.2
                    hsrcLen
                    (by
                      rw [length_map_eq, Landing.length_order]
                      exact Nat.le_of_succ_le (Nat.le_of_succ_le hzero.2.2.1))))))
        let hgoJmp : Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b (before.length + sc.length)
              ((jumpStack enc lg vals).take lg.stkSize, (mh, sh)))
            (Chain.start b (a.length + 1) (landingStack enc addr lg vals, (mh, sh))) :=
          Identity.transport
            (fun n => Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b n ((jumpStack enc lg vals).take lg.stkSize, (mh, sh)))
              (Chain.start b (a.length + 1) (landingStack enc addr lg vals, (mh, sh))))
            (lengthAppendPlainPoints sc before)
            (Landing.jump_goes ctx.closed ctx.nodup hparts.2.2.1 hPs.right hsplit.1
              (fun ℓ hℓ => ctx.bound ℓ (hsplit.2 ℓ hℓ)) hlen (Nat.le_of_eq hzero.2.1)
              (fun ℓ hℓ => landing_ret_ins_le hparts.1 hℓ)
              (by
                rw [hzero.2.1, ← hparts.2.1]
                exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 2) hzero.2.2.1))
        have hsubZero : vals.length - lg.stkSize = 0 := by
          rw [hlen, hzero.2.1, sub_self_local]
        let hspillEq : spill.take (vals.length - lg.stkSize) ≡ landingSpill enc lg vals :=
          (Identity.cong (fun k => spill.take k) (identityOfNatEq _ _ hsubZero)).trans
            (dropOfGe (jumpStack enc lg vals) lg.stkSize
              (by rw [hjsLen, hlen, hzero.2.1]; exact Nat.le_refl _)).symm
        ⟨Chain.start b (a.length + 1) (landingStack enc addr lg vals, (mh, sh)),
          hgoSh.trans hgoJmp,
          { lg := lg
            before := a
            spill := spill
            memHeap := mh
            heap := sh
            landing_eq := by
              show landing w d = some lg
              rw [← hroute.1]
              exact hparts.1
            length_eq := hlen
            spill_len := hspillLen
            spill_eq := hspillEq
            split := hsplit.1
            out_eq := .refl
            mem_star := hMem
            rel := hrel }⟩
      | isFalse hne =>
        have hsp : nStk ≤ nb + q ∧ lg.stkSize ≤ lg.bypass + lg.ins ∧ lg.stkSize + 2 ≤ 1024 ∧
            spillShuffle (diagramSpillSlots w) nStk (nb + q - nStk)
              (((lg.order r.portSrc).map (stackIndex nb q)).take lg.stkSize)
              (((lg.order r.portSrc).map (stackIndex nb q)).drop lg.stkSize) = some sc := by
          have h := hparts.2.2.2.2
          rw [if_neg hne] at h
          exact h
        let srcAll := (outs ++ byp).map enc
        let idxs := (lg.order r.portSrc).map (stackIndex nb q)
        have hsrc : nStk + (nb + q - nStk) ≤ srcAll.length := by
          rw [add_sub_eq_of_le hsp.1, hsrcLen]
          exact Nat.le_refl _
        have hdropLen : (srcAll.drop nStk).length = nb + q - nStk :=
          (length_drop_eq_local nStk srcAll).trans (congrArg (· - nStk) hsrcLen)
        let hspillTake' : spill.take (nb + q - nStk) ≡
            (srcAll.drop nStk).take (nb + q - nStk) :=
          hspillTake.trans (takeOfGe (srcAll.drop nStk) (nb + q - nStk) (Nat.le_of_eq hdropLen)).symm
        match hPs.goes_spillShuffle (cd := cd) (addr := addr) (sh := sh)
            hsp.2.2.2 hsrc hspillLen hspillTake' hMem with
        | ⟨spill', mh', hlen', htake', hMem', hgoSh⟩ =>
          let hdstStk : gather srcAll (idxs.take lg.stkSize) ≡
              (jumpStack enc lg vals).take lg.stkSize :=
            (gatherTake srcAll lg.stkSize idxs).trans
              (Identity.cong (List.take lg.stkSize) (Identity.ofEq hstack))
          let hdstMem : gather srcAll (idxs.drop lg.stkSize) ≡ landingSpill enc lg vals :=
            (gatherDrop srcAll lg.stkSize idxs).trans
              (Identity.cong (List.drop lg.stkSize) (Identity.ofEq hstack))
          have hmemLenEq : (idxs.drop lg.stkSize).length = vals.length - lg.stkSize := by
            rw [length_drop_eq_local, length_map_eq, Landing.length_order, hvlen]
          let hspillEq' : spill'.take (vals.length - lg.stkSize) ≡ landingSpill enc lg vals :=
            (Identity.cong (fun k => spill'.take k) (identityOfNatEq _ _ hmemLenEq.symm)).trans
              (htake'.trans hdstMem)
          let hgoSh' : Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b before.length (srcAll.take nStk, (mh, sh)))
              (Chain.start b (before.length + sc.length)
                ((jumpStack enc lg vals).take lg.stkSize, (mh', sh))) :=
            Identity.transport
              (fun st => Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b before.length (srcAll.take nStk, (mh, sh)))
                (Chain.start b (before.length + sc.length) (st, (mh', sh))))
              hdstStk hgoSh
          let hgoJmp : Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b (before.length + sc.length)
                ((jumpStack enc lg vals).take lg.stkSize, (mh', sh)))
              (Chain.start b (a.length + 1) (landingStack enc addr lg vals, (mh', sh))) :=
            Identity.transport
              (fun n => Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b n ((jumpStack enc lg vals).take lg.stkSize, (mh', sh)))
                (Chain.start b (a.length + 1) (landingStack enc addr lg vals, (mh', sh))))
              (lengthAppendPlainPoints sc before)
              (Landing.jump_goes ctx.closed ctx.nodup hparts.2.2.1 hPs.right hsplit.1
                (fun ℓ hℓ => ctx.bound ℓ (hsplit.2 ℓ hℓ)) hlen hsp.2.1
                (fun ℓ hℓ => landing_ret_ins_le hparts.1 hℓ) hsp.2.2.1)
          ⟨Chain.start b (a.length + 1) (landingStack enc addr lg vals, (mh', sh)),
            hgoSh'.trans hgoJmp,
            { lg := lg
              before := a
              spill := spill'
              memHeap := mh'
              heap := sh
              landing_eq := by
                show landing w d = some lg
                rw [← hroute.1]
                exact hparts.1
              length_eq := hlen
              spill_len := hlen'
              spill_eq := hspillEq'
              split := hsplit.1
              out_eq := .refl
              mem_star := hMem'
              rel := hrel }⟩

end Routes

/-! ### The typed forms of the listing of a lowered diagram -/

section Listing

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
  {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat}
  {l : List (Point evmTarget EvmLabel)} {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
  {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}

/-- The code of each box of a lowered diagram is a part of a typed form of its listing: the
code points before the code of a box are the code of the entry route and the code of the boxes
before it. -/
def boxesAt_of_listing (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    BoxesAt ops w addr b :=
  match lowerDiagram_eq_some hl with
  | ⟨ec, bc, hparts⟩ =>
    { closed := closed
      nodup := by
        rw [hb]
        exact lowerDiagram_binders_nodup hl
      bound := by
        rw [hb]
        exact hbound
      inj := by
        rw [hb]
        exact hinj
      box := fun i _ hbox =>
        match concatCases_nth hparts.2.1 hbox with
        | ⟨X, c, Y, hX⟩ => ⟨ec ++ X, c, Nat.zero_add i ▸ hX.2, Y ++ [.label (exitLabel w)], by
            rw [hb, hparts.2.2.1, hX.1, list_append_assoc, list_append_assoc, list_append_assoc,
              list_append_assoc]⟩
      exit := ⟨ec ++ bc, [], by rw [hb, hparts.2.2.1, list_append_assoc]⟩ }

/-- The code of the entry route takes the bytecode from the stack-resident input values and initial
spill buffer to the first configuration of a run: the outcome, the path of steps, and the relation
of the outcome to the configuration. -/
def lowerDiagram_entry_sim {MemF : Heap Nat Nat → Type} (hl : lowerDiagram ops w = some l)
    (hb : b.listing = l) (ctx : BoxesAt ops w addr b) {inVals : List (Tagged Val)}
    (hin : inVals.length = w.outerIn.portCount 0)
    {r : WireRoute} {d : Dest} {vals : List (Tagged Val)}
    (hentry : nth? w.entry 0 = some (some r))
    (hroute : WiringDiagram.routeVals r inVals = some (d, vals)) {s : State Part}
    {spill : List Nat} {mh₀ sh : Heap Nat Nat}
    (hspillLen : spill.length = diagramSpillSlots w)
    (hspillTake : spill.take (w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)) ≡
      (inVals.map enc).drop (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh₀) (hrel : Rel s sh) :
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b 0
          ((inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
            (mh₀, sh)))
        out ×
      Sim w enc Rel addr b MemF ⟨d, vals, s⟩ out :=
  match lowerDiagram_eq_some hl with
  | ⟨ec, bc, hparts⟩ =>
    let nStk := outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)
    have htr : transfer w 0 (w.outerIn.portCount 0) nStk r = some ec := by
      have hec := hparts.1
      unfold transferAt at hec
      rw [hentry] at hec
      exact hec
    have hP : PointsAt b.listing [] ec := ⟨bc ++ [.label (exitLabel w)], by
      rw [hb, hparts.2.2.1]
      rfl⟩
    let hspillTake' : spill.take (0 + w.outerIn.portCount 0 - nStk) ≡
        ((inVals ++ []).map enc).drop nStk :=
      (Identity.cong (fun k => spill.take (k - nStk)) (zeroAdd (w.outerIn.portCount 0))).trans
        (hspillTake.trans
          (Identity.cong (fun xs => (xs.map enc).drop nStk) (appendNil inVals).symm))
    match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF) (byp := [])
        (outs := inVals) htr hP rfl hin hroute hspillLen hspillTake' hMem hrel with
    | ⟨out, g, sim⟩ =>
      ⟨out,
        Identity.transport
          (fun st => Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b 0 (st, (mh₀, sh))) out)
          (Identity.cong (fun xs => (xs.map enc).take nStk) (appendNil inVals)) g,
        sim⟩

end Listing

/-! ### Decomposition of `WiringDiagram.step` -/

section StepView

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

open WiringDiagram (Config End BoxEnd routeConfig entryConfig follow branchStep kindStep boxStep
  step Stepped Run)

/-- A route configuration with a result comes from a route and a result of `routeVals`. -/
private def routeConfigSome {vals : List (Tagged Val)} {s : State Part}
    {o₀ : Option (Option WireRoute)} {c : Config Val Part} :
    (o : Option (Option WireRoute)) → o₀ ≡ o → routeConfig vals s o ≡ some c →
      (rt : WireRoute) × (o₀ ≡ some (some rt)) ×
        (d' : Dest) × (vals' : List (Tagged Val)) ×
        (WiringDiagram.routeVals rt vals ≡ some (d', vals')) ×
        (c ≡ ⟨d', vals', s⟩)
  | none, _, p => (Identity.noneNotSome p).elim
  | some none, _, p => (Identity.noneNotSome p).elim
  | some (some rt), ho, p =>
    let found := optionMapSome (WiringDiagram.routeVals rt vals) p
    ⟨rt, ho, found.1.1, found.1.2, found.2.1, found.2.2.symm⟩

/-- Unpacks an optional list with `[]` as default. -/
private def optList {α : Type} : Option (List α) → List α
  | some xs => xs
  | none => []

/-- Relates `nthD` with default `[]` to `optList`. -/
private def nthD_eq_optList {α : Type} (xss : List (List α)) (i : Nat) :
    nthD xss i [] ≡ optList (nth? xss i) := by
  unfold nthD optList
  cases nth? xss i with
  | none => exact .refl
  | some _ => exact .refl

/-- The step after a box at an output case comes from the box's route table, the route of that
case, and a result of `routeVals`. -/
private def followSome {routesOpt : Option (List (Option WireRoute))} {q : Nat}
    {vals : List (Tagged Val)} {s : State Part} {r : End Val Part ⊕ Config Val Part} :
    (o : Option (List (Option WireRoute))) → routesOpt ≡ o →
      follow (optList o) (some (q, vals, s)) ≡ some r →
        (routes : List (Option WireRoute)) × (routesOpt ≡ some routes) ×
          (rt : WireRoute) × (nth? routes q ≡ some (some rt)) ×
          (d' : Dest) × (vals' : List (Tagged Val)) ×
          (WiringDiagram.routeVals rt vals ≡ some (d', vals')) ×
          (r ≡ .inr ⟨d', vals', s⟩)
  | none, _, p => (Identity.noneNotSome p).elim
  | some routes, ho, p =>
    let mapped := optionMapSome (routeConfig vals s (nth? routes q)) p
    let routed := routeConfigSome (nth? routes q) .refl mapped.2.1
    ⟨routes, ho, routed.1, routed.2.1, routed.2.2.1, routed.2.2.2.1, routed.2.2.2.2.1,
      mapped.2.2.symm.trans (Identity.cong Sum.inr routed.2.2.2.2.2)⟩

/-- A `boxStep` with a result comes from a box lookup and a `kindStep` result. -/
private def boxStepSome (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (m : Nat)
    (vals : List (Tagged Val)) (s : State Part) {o₀ : Option (BoxSpec S)} {be : BoxEnd Val Part} :
    (o : Option (BoxSpec S)) → o₀ ≡ o → boxStep sem asBool m vals s o ≡ some be →
      (bspec : BoxSpec S) × (o₀ ≡ some bspec) ×
        (kindStep sem asBool m (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s bspec.kind ≡ some be)
  | none, _, p => (Identity.noneNotSome p).elim
  | some bspec, ho, p => ⟨bspec, ho, p⟩

/-- A `branchStep` with a result has one input value and a Boolean from `asBool`. -/
private def branchStepSome (asBool : Tagged Val → Option Bool) (idx : Nat → Nat)
    (bypass : List (Tagged Val)) (s : State Part) {ins₀ : List (Tagged Val)}
    {be : BoxEnd Val Part} :
    (ins : List (Tagged Val)) → ins₀ ≡ ins → branchStep asBool idx bypass s ins ≡ some be →
      (v : Tagged Val) × (ins₀ ≡ [v]) × (bv : Bool) × (asBool v ≡ some bv) ×
        (be ≡ some (idx (if bv then 0 else 1), bypass, s))
  | [], _, p => (Identity.noneNotSome p).elim
  | [v], hins, p =>
    let found := optionMapSome (asBool v) p
    ⟨v, hins, found.1, found.2.1, found.2.2.symm⟩
  | _ :: _ :: _, _, p => (Identity.noneNotSome p).elim

/-- The four ways `WiringDiagram.step sem asBool w c ≡ some r` can hold, carrying all lookups,
operation outcomes, and route results as data. -/
inductive StepView (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) (c : Config Val Part) (r : End Val Part ⊕ Config Val Part) : Type where
  /-- An exit configuration ends the run at its exit. -/
  | exit (k : Nat) (vals : List (Tagged Val)) (s : State Part)
      (hc : c ≡ ⟨.exit k, vals, s⟩)
      (hr : r ≡ .inl (.inr (k, vals, s)))
  /-- An operation box whose operation stops ends the run with `.stop`. -/
  | opStop (i m k : Nat) (vals : List (Tagged Val)) (s : State Part)
      (bspec : BoxSpec S) (o : S.Op)
      (hc : c ≡ ⟨.box i m k, vals, s⟩)
      (hbox : nth? w.boxes i ≡ some bspec)
      (hkind : bspec.kind ≡ .op o)
      (hstop : sem.stepOutcome o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s ≡
        .stop)
      (hr : r ≡ .inl (.inl .stop))
  /-- An operation box whose operation succeeds follows the route after the box. -/
  | opNext (i m k : Nat) (vals : List (Tagged Val)) (s : State Part)
      (bspec : BoxSpec S) (routes : List (Option WireRoute)) (o : S.Op)
      (outs : List (Tagged Val)) (s' : State Part)
      (rt : WireRoute) (d' : Dest) (vals' : List (Tagged Val))
      (hc : c ≡ ⟨.box i m k, vals, s⟩)
      (hbox : nth? w.boxes i ≡ some bspec)
      (hroutes : nth? w.afterBox i ≡ some routes)
      (hkind : bspec.kind ≡ .op o)
      (hout : sem.stepOutcome o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s ≡
        .ok (outs, s'))
      (hroute : nth? routes (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) ≡
        some (some rt))
      (hnext : WiringDiagram.routeVals rt
        ((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs) ≡ some (d', vals'))
      (hr : r ≡ .inr ⟨d', vals', s'⟩)
  /-- A branch box inspects its single Boolean input and follows the route of its case. -/
  | branchNext (i m k : Nat) (vals : List (Tagged Val)) (s : State Part)
      (bspec : BoxSpec S) (routes : List (Option WireRoute)) (boolTy : Ty)
      (v : Tagged Val) (bv : Bool) (rt : WireRoute) (d' : Dest) (vals' : List (Tagged Val))
      (hc : c ≡ ⟨.box i m k, vals, s⟩)
      (hbox : nth? w.boxes i ≡ some bspec)
      (hroutes : nth? w.afterBox i ≡ some routes)
      (hkind : bspec.kind ≡ .branch boolTy)
      (hin : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 ≡ [v])
      (hbool : asBool v ≡ some bv)
      (hroute : nth? routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m (if bv then 0 else 1)) ≡
        some (some rt))
      (hnext : WiringDiagram.routeVals rt
        (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ≡ some (d', vals'))
      (hr : r ≡ .inr ⟨d', vals', s⟩)

/-- Decomposition of the outcome of an operation inside `kindStep`. -/
private def opOutcomeView {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} {i m k : Nat} {vals : List (Tagged Val)} {s : State Part}
    {bspec : BoxSpec S} {o : S.Op} {be : BoxEnd Val Part} {r : End Val Part ⊕ Config Val Part}
    (hbox : nth? w.boxes i ≡ some bspec) (hkind : bspec.kind ≡ .op o)
    (hfollow : follow (nthD w.afterBox i []) be ≡ some r) :
    (out : Outcome (List (Tagged Val) × State Part)) →
      sem.stepOutcome o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s ≡ out →
      (match out with
        | .ok res =>
          some (some (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0,
            (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ res.1, res.2))
        | .stop => some none
        | .fault => none) ≡ some be →
      StepView sem asBool w ⟨.box i m k, vals, s⟩ r
  | .ok (outs, s'), hout, hbe =>
    let hfollow₁ : follow (nthD w.afterBox i [])
        (some (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0,
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs, s')) ≡ some r :=
      Identity.transport (fun x => follow (nthD w.afterBox i []) x ≡ some r)
        (Identity.someInject hbe).symm hfollow
    let hfollow' : follow (optList (nth? w.afterBox i))
        (some (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0,
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs, s')) ≡ some r :=
      Identity.transport (fun rs => follow rs _ ≡ some r) (nthD_eq_optList w.afterBox i) hfollow₁
    let fl := followSome (nth? w.afterBox i) .refl hfollow'
    .opNext i m k vals s bspec fl.1 o outs s' fl.2.2.1 fl.2.2.2.2.1 fl.2.2.2.2.2.1
      .refl hbox fl.2.1 hkind hout fl.2.2.2.1 fl.2.2.2.2.2.2.1 fl.2.2.2.2.2.2.2
  | .stop, hstop, hbe =>
    let hfollow' : follow (nthD w.afterBox i []) none ≡ some r :=
      Identity.transport (fun x => follow (nthD w.afterBox i []) x ≡ some r)
        (Identity.someInject hbe).symm hfollow
    .opStop i m k vals s bspec o .refl hbox hkind hstop (Identity.someInject hfollow').symm
  | .fault, _, hbe => (Identity.noneNotSome hbe).elim

/-- Decomposition of `kindStep` + `follow` at a box. -/
private def kindFollowView {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} {i m k : Nat} {vals : List (Tagged Val)} {s : State Part}
    {bspec : BoxSpec S} {be : BoxEnd Val Part} {r : End Val Part ⊕ Config Val Part}
    (hbox : nth? w.boxes i ≡ some bspec)
    (hfollow : follow (nthD w.afterBox i []) be ≡ some r) :
    (bk : BoxKind S) → bspec.kind ≡ bk →
      kindStep sem asBool m (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1
        (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s bk ≡ some be →
      StepView sem asBool w ⟨.box i m k, vals, s⟩ r
  | .op o, hkind, hks =>
    opOutcomeView hbox hkind hfollow
      (sem.stepOutcome o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s) .refl hks
  | .branch boolTy, hkind, hks =>
    let br := branchStepSome asBool
      (fun c => Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m c)
      (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 s
      (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 .refl hks
    let hfollow₁ : follow (nthD w.afterBox i [])
        (some (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m
            (if br.2.2.1 then 0 else 1),
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1, s)) ≡ some r :=
      Identity.transport (fun x => follow (nthD w.afterBox i []) x ≡ some r) br.2.2.2.2 hfollow
    let hfollow' : follow (optList (nth? w.afterBox i))
        (some (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m
            (if br.2.2.1 then 0 else 1),
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1, s)) ≡ some r :=
      Identity.transport (fun rs => follow rs _ ≡ some r) (nthD_eq_optList w.afterBox i) hfollow₁
    let fl := followSome (nth? w.afterBox i) .refl hfollow'
    .branchNext i m k vals s bspec fl.1 boolTy br.1 br.2.2.1 fl.2.2.1 fl.2.2.2.2.1
      fl.2.2.2.2.2.1 .refl hbox fl.2.1 hkind br.2.1 br.2.2.2.1 fl.2.2.2.1
      fl.2.2.2.2.2.2.1 fl.2.2.2.2.2.2.2

/-- Decomposes a step `WiringDiagram.step sem asBool w c ≡ some r` into its `StepView`. -/
def stepView {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {w : WiringDiagram S}
    {r : End Val Part ⊕ Config Val Part} :
    (c : Config Val Part) → step sem asBool w c ≡ some r → StepView sem asBool w c r
  | ⟨.exit k, vals, s⟩, p => .exit k vals s .refl (Identity.someInject p).symm
  | ⟨.box i m _, vals, s⟩, p =>
    let bound := optionBindSome (boxStep sem asBool m vals s (nth? w.boxes i)) p
    let boxed := boxStepSome sem asBool m vals s (nth? w.boxes i) .refl bound.2.1
    kindFollowView boxed.2.1 bound.2.2 boxed.1.kind .refl boxed.2.2

end StepView

/-! ### Operation-box entries and the box-step simulation -/

section Simulation

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type} {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
  {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat} {ψ₁ ψ₂ : List Entry}
  {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {MemF : Heap Nat Nat → Type}

/-- The data at the entry of an operation box in a bytecode: the code points before the
operation, its stack rest, its spill buffer and memory/storage heaps, the stack-depth bound, and
the continuation path from the end of the operation's code through any shared-code return and the
route after the box. -/
structure OpEntry (w : WiringDiagram S) (ops : OpCode S) (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Type) (addr : EvmLabel → Nat) (cd : CallData)
    {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} (b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K)
    (MemF : Heap Nat Nat → Type) (i m : Nat) (bspec : BoxSpec S) (o : S.Op)
    (vals : List (Tagged Val)) (s : State Part)
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) : Type where
  /-- Code points before the code of the operation. -/
  before : List (Point evmTarget EvmLabel)
  /-- Stack entries below the operands of the operation. -/
  ψ : List Entry
  /-- Words on the stack below the operands of the operation. -/
  rest : List Nat
  /-- Spill buffer contents at the entry of the operation. -/
  spill : List Nat
  /-- Memory heap at the entry of the operation. -/
  memHeap : Heap Nat Nat
  /-- Storage heap at the entry of the operation. -/
  heap : Heap Nat Nat
  /-- The code of the operation sits at `before` in `b.listing`. -/
  points : PointsAt b.listing before (ops.code o ψ (.inner i))
  /-- The bytecode outcome is at `before.length` with the operands on top of `rest`. -/
  out_eq : out ≡ Chain.start b before.length
    ((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.map enc ++ rest, (memHeap, heap))
  /-- The spill buffer has `diagramSpillSlots w` slots. -/
  spill_len : spill.length = diagramSpillSlots w
  /-- The memory heap splits into `MemCells 0 spill` and the frame `MemF`. -/
  mem_star : PRSA.Star (MemCells 0 spill) MemF memHeap
  /-- The storage heap is related to the state. -/
  rel : Rel s heap
  /-- Stack depth bound for the operation. -/
  depth : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.length + ops.extra o +
    rest.length ≤ 1024
  /-- Continuation after the operation produces `outs` and `s'`: the bytecode follows any
  shared-code return and the route after the box to the next simulated configuration. -/
  cont : {routes : List (Option WireRoute)} → {r : WireRoute} → {outs : List (Tagged Val)} →
    {d' : Dest} → {vals' : List (Tagged Val)} → {s' : State Part} →
    {mh' sh' : Heap Nat Nat} →
    nth? w.afterBox i = some routes →
    nth? routes (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) = some (some r) →
    outs.length = (S.outVals o).length →
    WiringDiagram.routeVals r
      ((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs) = some (d', vals') →
    PRSA.Star (MemCells 0 spill) MemF mh' → Rel s' sh' →
    (out' : Fragment.Out EvmState EvmStop K (Chain.Pos b)) ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (before.length + (ops.code o ψ (.inner i)).length)
          (outs.map enc ++ rest, (mh', sh')))
        out' ×
      Sim w enc Rel addr b MemF ⟨d', vals', s'⟩ out'

/-- Return path from the shared code of an operation box to the code point after the binder of
its bypass case's `afterLabel`, dispatching by the number of outputs `outs` (`0` or `1`). -/
private def sharedReturnGoes (ctx : BoxesAt ops w addr b)
    {ℓs : List EvmLabel} {ℓ : EvmLabel} {before rc a : List (Point evmTarget EvmLabel)}
    {Y : List Nat} {r' : EvmRes} {q : Nat}
    (hret : PointsAt b.listing before rc) (hrc : returnCode ℓs q = some rc)
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (hmem : ℓ ∈ ℓs)
    (hY : Y.length + 2 ≤ 1024) :
    (outs : List (Tagged Val)) → outs.length = q →
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (outs.map enc ++ addr ℓ :: Y, r'))
        (Chain.start b (a.length + 1) (outs.map enc ++ Y, r'))
  | [], hq =>
    have hrc' : rc = [.ret .jump ℓs] := by
      rw [← hq] at hrc
      cases hrc
      rfl
    have hret' : PointsAt b.listing before [.ret .jump ℓs] := hrc' ▸ hret
    ctx.goes_return (cd := cd) (st := Y) hret' hℓ hmem
  | [v], hq =>
    have hrc' : rc = [.plain (.swap ⟨0, by decide⟩), .ret .jump ℓs] := by
      rw [← hq] at hrc
      cases hrc
      rfl
    have hret' : PointsAt b.listing before [.plain (.swap ⟨0, by decide⟩), .ret .jump ℓs] :=
      hrc' ▸ hret
    have hswap : Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (enc v :: addr ℓ :: Y, r'))
        (Chain.start b (before.length + 1) (addr ℓ :: enc v :: Y, r')) :=
      hret'.goes_swap ⟨0, by decide⟩ rfl hY
    have hgoRet : Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (before.length + 1) (addr ℓ :: enc v :: Y, r'))
        (Chain.start b (a.length + 1) (enc v :: Y, r')) :=
      Identity.transport
        (fun n => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b n (addr ℓ :: enc v :: Y, r'))
          (Chain.start b (a.length + 1) (enc v :: Y, r')))
        (lengthAppendSingle (Point.plain (Opcode.swap ⟨0, by decide⟩)) before)
        (ctx.goes_return (cd := cd) (st := enc v :: Y) hret'.tail hℓ hmem)
    hswap.trans hgoRet
  | _ :: _ :: _, hq =>
    False.elim (by
      rw [← hq] at hrc
      cases hrc)

/-- `OpEntry` for a single-bypass operation box (`bspec.bypass = [B₀]`). -/
private def opSingleEntry (ctx : BoxesAt ops w addr b) {i c : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B B₀ : List Ty} {vals : List (Tagged Val)} {s : State Part}
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hby : bspec.bypass = [B₀]) :
    let Ksp := diagramSpillSlots w
    let a := (S.inVals o).length
    let q := (S.outVals o).length
    let stkB := bypassOnStack Ksp (maxNat a q) B₀.length
    (m : Nat) → nth? bspec.bypass m = some B →
      (hsim : Sim w enc Rel addr b MemF ⟨.box i m c, vals, s⟩ out) →
      hsim.lg = ⟨boxLabel i 0 (a + stkB), B.length, a, a + stkB, none⟩ →
      OpEntry w ops enc Rel addr cd b MemF i m bspec o vals s out
  | _ + 1, hB, _, _ => False.elim (by rw [hby] at hB; cases hB)
  | 0, hB, hsim, hlgEq =>
    have hBB₀ : B = B₀ := by
      rw [hby] at hB
      cases hB
      rfl
    have hportEq : bspec.bypass.portCount 0 = B.length := by
      unfold Boundary.portCount
      rw [hB]
    let hport : bspec.bypass.portCount 0 ≡ B.length :=
      identityOfNatEq (bspec.bypass.portCount 0) B.length hportEq
    let hsplit : WiringDiagram.splitAt (bspec.bypass.portCount 0) vals ≡
        (vals.take B.length, vals.drop B.length) :=
      (Identity.cong (fun k => WiringDiagram.splitAt k vals) hport).trans (splitAtEq B.length vals)
    let hsplit₁ : (WiringDiagram.splitAt (bspec.bypass.portCount 0) vals).1 ≡ vals.take B.length :=
      Identity.cong Prod.fst hsplit
    let hsplit₂ : (WiringDiagram.splitAt (bspec.bypass.portCount 0) vals).2 ≡ vals.drop B.length :=
      Identity.cong Prod.snd hsplit
    match ctx.op_single_entry hbox hkind hby with
    | ⟨before₀, _, tc, hparts⟩ =>
      let Ksp := diagramSpillSlots w
      let a := (S.inVals o).length
      let q := (S.outVals o).length
      let stkB := bypassOnStack Ksp (maxNat a q) B₀.length
      let lbl := boxLabel i 0 (a + stkB)
      have ha : hsim.before = before₀ :=
        hsim.split.elim fun tail hsp =>
          hparts.2.2.2.head.elim fun _ hhead => by
            have hsp' : b.listing = hsim.before ++ Point.label lbl :: tail := by
              rw [hlgEq] at hsp
              exact hsp
            exact label_split_unique (by rw [← hsp']; exact ctx.nodup) (hsp'.symm.trans hhead)
      let hpos : hsim.before.length + 1 ≡ (before₀ ++ [Point.label lbl]).length :=
        (Identity.cong (· + 1) (identityOfNatEq hsim.before.length before₀.length
          (congrArg List.length ha))).trans
          (lengthAppendSingle (Point.label lbl) before₀).symm
      let hlgId : hsim.lg ≡ ⟨lbl, B.length, a, a + stkB, none⟩ :=
        identityOfLandingEq _ _ hlgEq
      have hlenB : vals.length = B.length + a := by
        have h := hsim.length_eq
        rw [hlgEq] at h
        exact h
      have hdrop : (vals.drop B.length).length = a :=
        length_drop_of_add B.length vals hlenB
      have htake : (vals.take B.length).length = B.length :=
        length_take_of_add B.length vals hlenB
      have hdropMap : ((vals.drop B.length).map enc).length = a :=
        (length_map_eq enc _).trans hdrop
      have hstkBLe : stkB ≤ B.length := hBB₀ ▸ bypassOnStack_le Ksp (maxNat a q) B₀.length
      have hrestLen : (((vals.take B.length).map enc).take stkB).length = stkB :=
        length_take_of_le_local (by rw [length_map_eq, htake]; exact hstkBLe)
      let hsubA : a + stkB - ((vals.drop B.length).map enc).length ≡ stkB :=
        identityOfNatEq _ _ (by rw [hdropMap, add_sub_cancel_left_local])
      let hstk : landingStack enc addr hsim.lg vals ≡
          (WiringDiagram.splitAt (bspec.bypass.portCount 0) vals).2.map enc ++
            ((vals.take B.length).map enc).take stkB :=
        (((Identity.cong (fun lg => landingStack enc addr lg vals) hlgId).trans
          (Identity.cong (List.take (a + stkB)) (mapAppend enc (vals.drop B.length) (vals.take B.length)))).trans
          ((takeAppendOfLe ((vals.drop B.length).map enc) ((vals.take B.length).map enc) (a + stkB)
              (by rw [hdropMap]; exact Nat.le_add_right a stkB)).trans
            (Identity.cong
              (fun k => (vals.drop B.length).map enc ++ ((vals.take B.length).map enc).take k)
              hsubA))).trans
          (Identity.cong
            (fun xs => xs.map enc ++ ((vals.take B.length).map enc).take stkB)
            hsplit₂.symm)
      let hspillLanding : landingSpill enc hsim.lg vals ≡ ((vals.take B.length).map enc).drop stkB :=
        ((Identity.cong (fun lg => landingSpill enc lg vals) hlgId).trans
          (Identity.cong (List.drop (a + stkB))
            (mapAppend enc (vals.drop B.length) (vals.take B.length)))).trans
          ((dropAppendOfLe ((vals.drop B.length).map enc) ((vals.take B.length).map enc) (a + stkB)
              (by rw [hdropMap]; exact Nat.le_add_right a stkB)).trans
            (Identity.cong (fun k => ((vals.take B.length).map enc).drop k) hsubA))
      { before := before₀ ++ [Point.label lbl]
        ψ := Entry.words stkB
        rest := ((vals.take B.length).map enc).take stkB
        spill := hsim.spill
        memHeap := hsim.memHeap
        heap := hsim.heap
        points := hparts.2.2.2.tail.left
        out_eq := hsim.out_eq.trans
          ((Identity.cong
              (fun n => Chain.start b n
                (landingStack enc addr hsim.lg vals, (hsim.memHeap, hsim.heap)))
              hpos).trans
            (Identity.cong
              (fun st => Chain.start b (before₀ ++ [Point.label lbl]).length
                (st, (hsim.memHeap, hsim.heap)))
              hstk))
        spill_len := hsim.spill_len
        mem_star := hsim.mem_star
        rel := hsim.rel
        depth := by
          rw [hsplit₂.toEq, hdrop, hrestLen]
          exact hparts.2.1.2
        cont := @fun routes' r outs d' vals' s' mh' sh' hroutes' hroute hq hnext hMem' hrel' =>
          match transferAt_eq_some hparts.2.2.1 with
          | ⟨r', hr', htr⟩ =>
            have hrr : r' = r := by
              rw [hparts.1] at hroutes'
              cases hroutes'
              rw [hroute] at hr'
              cases hr'
              rfl
            have hnext' : WiringDiagram.routeVals r' (vals.take B.length ++ outs) =
                some (d', vals') := by
              rw [hrr, ← hsplit₁.toEq]
              exact hnext
            have houtsMap : (outs.map enc).length = q := (length_map_eq enc outs).trans hq
            let hsubQ : q + stkB - (outs.map enc).length ≡ stkB :=
              identityOfNatEq _ _ (by rw [houtsMap, add_sub_cancel_left_local])
            let htakePost : ((outs ++ vals.take B.length).map enc).take (q + stkB) ≡
                outs.map enc ++ ((vals.take B.length).map enc).take stkB :=
              ((Identity.cong (List.take (q + stkB)) (mapAppend enc outs (vals.take B.length))).trans
                (takeAppendOfLe (outs.map enc) ((vals.take B.length).map enc) (q + stkB)
                  (by rw [houtsMap]; exact Nat.le_add_right q stkB))).trans
                (Identity.cong (fun k => outs.map enc ++ ((vals.take B.length).map enc).take k) hsubQ)
            let hdropPost : ((outs ++ vals.take B.length).map enc).drop (q + stkB) ≡
                ((vals.take B.length).map enc).drop stkB :=
              ((Identity.cong (List.drop (q + stkB)) (mapAppend enc outs (vals.take B.length))).trans
                (dropAppendOfLe (outs.map enc) ((vals.take B.length).map enc) (q + stkB)
                  (by rw [houtsMap]; exact Nat.le_add_right q stkB))).trans
                (Identity.cong (fun k => ((vals.take B.length).map enc).drop k) hsubQ)
            have hsubEq : B₀.length + q - (q + stkB) = vals.length - hsim.lg.stkSize := by
              rw [hlenB, hlgEq, hBB₀]
              show B₀.length + q - (q + stkB) = B₀.length + a - (a + stkB)
              rw [Nat.add_comm B₀.length q, Nat.add_comm B₀.length a,
                add_sub_add_left_local, add_sub_add_left_local]
            let hspillPost : hsim.spill.take (B₀.length + q - (q + stkB)) ≡
                ((outs ++ vals.take B.length).map enc).drop (q + stkB) :=
              ((Identity.cong (fun k => hsim.spill.take k) (identityOfNatEq _ _ hsubEq)).trans
                (hsim.spill_eq.trans hspillLanding)).trans hdropPost.symm
            match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
                htr hparts.2.2.2.tail.right (htake.trans (congrArg List.length hBB₀)) hq hnext'
                hsim.spill_len hspillPost hMem' hrel' with
            | ⟨out', hgo', hsim'⟩ =>
              ⟨out',
                Identity.transport
                  (fun n => Bytecode.Goes addr (evmSemantics cd) b
                    (Chain.start b n
                      (outs.map enc ++ ((vals.take B.length).map enc).take stkB, (mh', sh')))
                    out')
                  (lengthAppend (before₀ ++ [Point.label lbl])
                    (ops.code o (Entry.words stkB) (.inner i)))
                  (Identity.transport
                    (fun st => Bytecode.Goes addr (evmSemantics cd) b
                      (Chain.start b
                        ((before₀ ++ [Point.label lbl]) ++
                          ops.code o (Entry.words stkB) (.inner i)).length
                        (st, (mh', sh')))
                      out')
                    htakePost hgo'),
                hsim'⟩ }

/-- The bytecode at an operation box is at the code of the operation, with the inputs on top of
its stack; after the code of the operation, the bytecode goes through any shared return and the
route of the box. -/
def BoxesAt.op_entry (ctx : BoxesAt ops w addr b) {i m c : Nat}
    {bspec : BoxSpec S} {o : S.Op} {vals : List (Tagged Val)} {s : State Part}
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hsim : Sim w enc Rel addr b MemF ⟨.box i m c, vals, s⟩ out) :
    OpEntry w ops enc Rel addr cd b MemF i m bspec o vals s out :=
  have hlg' : boxLanding (diagramSpillSlots w) i m bspec = some hsim.lg := by
    have h := hsim.landing_eq
    rw [landing_box, hbox] at h
    exact h
  match boxLanding_op hkind hlg' with
  | ⟨B, hB, .inl ⟨B₀, hby, hlgEq⟩⟩ =>
    opSingleEntry ctx hbox hkind hby m hB hsim hlgEq
  | ⟨B, hB, .inr ⟨B₀, B₁, Bs, hby, hlgEq⟩⟩ =>
    have hportEq : bspec.bypass.portCount m = B.length := by
      unfold Boundary.portCount
      rw [hB]
    let hport : bspec.bypass.portCount m ≡ B.length :=
      identityOfNatEq (bspec.bypass.portCount m) B.length hportEq
    let hsplit : WiringDiagram.splitAt (bspec.bypass.portCount m) vals ≡
        (vals.take B.length, vals.drop B.length) :=
      (Identity.cong (fun k => WiringDiagram.splitAt k vals) hport).trans (splitAtEq B.length vals)
    let hsplit₁ : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ≡ vals.take B.length :=
      Identity.cong Prod.fst hsplit
    let hsplit₂ : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 ≡ vals.drop B.length :=
      Identity.cong Prod.snd hsplit
    match ctx.op_shared_entry hbox hkind hby hB with
    | ⟨before₀, before', _, _, _, hparts⟩ =>
      let Ksp := diagramSpillSlots w
      let a := (S.inVals o).length
      let q := (S.outVals o).length
      let stkB := bypassOnStack Ksp (maxNat a q + 1) B₀.length
      let lbl := sharedLabel i a (q + stkB) stkB
      let albl := afterLabel i m (q + stkB)
      have ha : hsim.before = before₀ :=
        hsim.split.elim fun tail hsp =>
          hparts.2.2.2.2.2.1.head.elim fun _ hhead => by
            have hsp' : b.listing = hsim.before ++ Point.label lbl :: tail := by
              rw [hlgEq] at hsp
              exact hsp
            exact label_split_unique (by rw [← hsp']; exact ctx.nodup) (hsp'.symm.trans hhead)
      let hpos : hsim.before.length + 1 ≡ (before₀ ++ [Point.label lbl]).length :=
        (Identity.cong (· + 1) (identityOfNatEq hsim.before.length before₀.length
          (congrArg List.length ha))).trans
          (lengthAppendSingle (Point.label lbl) before₀).symm
      let hlgId : hsim.lg ≡ ⟨lbl, B.length, a, a + stkB, some albl⟩ :=
        identityOfLandingEq _ _ hlgEq
      have hlenB : vals.length = B.length + a := by
        have h := hsim.length_eq
        rw [hlgEq] at h
        exact h
      have hdrop : (vals.drop B.length).length = a :=
        length_drop_of_add B.length vals hlenB
      have htake : (vals.take B.length).length = B₀.length :=
        (length_take_of_add B.length vals hlenB).trans hparts.2.2.2.1
      have hstkBLe : stkB ≤ B₀.length := bypassOnStack_le Ksp (maxNat a q + 1) B₀.length
      have hYlen : (((vals.take B.length).map enc).take stkB).length = stkB :=
        length_take_of_le_local (by rw [length_map_eq, htake]; exact hstkBLe)
      have hrotLen : (rotateOnce ((vals.drop B.length).map enc)).length = a :=
        (length_rotateOnce_local _).trans ((length_map_eq enc _).trans hdrop)
      let hsubA : a + stkB - a ≡ stkB :=
        identityOfNatEq _ _ (add_sub_cancel_left_local a stkB)
      let hsubRot : a + stkB - (rotateOnce ((vals.drop B.length).map enc)).length ≡ stkB :=
        identityOfNatEq _ _ (by rw [hrotLen, add_sub_cancel_left_local])
      let hstk : landingStack enc addr hsim.lg vals ≡
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.map enc ++
            addr albl :: ((vals.take B.length).map enc).take stkB :=
        ((Identity.cong (fun lg => landingStack enc addr lg vals) hlgId).trans
          (Identity.cong
            (fun k => (vals.drop B.length).map enc ++ addr albl :: ((vals.take B.length).map enc).take k)
            hsubA)).trans
          (Identity.cong
            (fun xs => xs.map enc ++ addr albl :: ((vals.take B.length).map enc).take stkB)
            hsplit₂.symm)
      let hspillLanding : landingSpill enc hsim.lg vals ≡ ((vals.take B.length).map enc).drop stkB :=
        (Identity.cong (fun lg => landingSpill enc lg vals) hlgId).trans
          ((dropAppendOfLe (rotateOnce ((vals.drop B.length).map enc))
              ((vals.take B.length).map enc) (a + stkB)
              (by rw [hrotLen]; exact Nat.le_add_right a stkB)).trans
            (Identity.cong (fun k => ((vals.take B.length).map enc).drop k) hsubRot))
      have hℓmem : albl ∈ afterLabels i (q + stkB) 0 (B₀ :: B₁ :: Bs) := by
        have hm := mem_afterLabels i (q + stkB) 0 (hby ▸ hB)
        rw [Nat.zero_add] at hm
        exact hm
      { before := before₀ ++ [Point.label lbl]
        ψ := .ret (q + stkB) :: Entry.words stkB
        rest := addr albl :: ((vals.take B.length).map enc).take stkB
        spill := hsim.spill
        memHeap := hsim.memHeap
        heap := hsim.heap
        points := hparts.2.2.2.2.2.1.tail.left
        out_eq := hsim.out_eq.trans
          ((Identity.cong
              (fun n => Chain.start b n
                (landingStack enc addr hsim.lg vals, (hsim.memHeap, hsim.heap)))
              hpos).trans
            (Identity.cong
              (fun st => Chain.start b (before₀ ++ [Point.label lbl]).length
                (st, (hsim.memHeap, hsim.heap)))
              hstk))
        spill_len := hsim.spill_len
        mem_star := hsim.mem_star
        rel := hsim.rel
        depth := by
          rw [hsplit₂.toEq, hdrop]
          show a + ops.extra o + ((((vals.take B.length).map enc).take stkB).length + 1) ≤ 1024
          rw [hYlen]
          exact hparts.2.1.2
        cont := @fun routes' r outs d' vals' s' mh' sh' hroutes' hroute hq hnext hMem' hrel' =>
          match transferAt_eq_some hparts.2.2.2.2.1 with
          | ⟨r', hr', htr⟩ =>
            match transfer_eq_some htr with
            | ⟨_, _, _, htrParts⟩ =>
              have hrr : r' = r := by
                rw [hparts.1] at hroutes'
                cases hroutes'
                rw [hroute] at hr'
                cases hr'
                rfl
              have hnext' : WiringDiagram.routeVals r' (vals.take B.length ++ outs) =
                  some (d', vals') := by
                rw [hrr, ← hsplit₁.toEq]
                exact hnext
              have hYbound : (((vals.take B.length).map enc).take stkB).length + 2 ≤ 1024 := by
                rw [hYlen]
                cases (inferInstance : Decidable (Ksp = 0)) with
                | isTrue h0 =>
                    have hbd : B₀.length + q + r'.portSrc.length + 2 ≤ 1024 := by
                      have h := htrParts.2.2.2.2
                      rw [if_pos h0] at h
                      exact h.2.2.1
                    have hstk0 : stkB = B₀.length := by
                      change bypassOnStack Ksp (maxNat a q + 1) B₀.length = B₀.length
                      unfold bypassOnStack
                      rw [if_pos h0]
                    rw [hstk0]
                    exact Nat.le_trans
                      (Nat.succ_le_succ (Nat.succ_le_succ
                        (Nat.le_trans (Nat.le_add_right B₀.length q) (Nat.le_add_right _ _))))
                      hbd
                | isFalse hne =>
                    exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ
                      (bypassOnStack_le_twelve hne (maxNat a q + 1) B₀.length))) (by decide)
              let hgoRet :=
                Identity.transport
                  (fun n => Bytecode.Goes addr (evmSemantics cd) b
                    (Chain.start b n
                      (outs.map enc ++ addr albl :: ((vals.take B.length).map enc).take stkB,
                        (mh', sh')))
                    (Chain.start b (before'.length + 1)
                      (outs.map enc ++ ((vals.take B.length).map enc).take stkB, (mh', sh'))))
                  (lengthAppend (before₀ ++ [Point.label lbl])
                    (ops.code o (.ret (q + stkB) :: Entry.words stkB) (.inner i)))
                  (sharedReturnGoes ctx (enc := enc) (cd := cd)
                    (Y := ((vals.take B.length).map enc).take stkB) (r' := (mh', sh'))
                    hparts.2.2.2.2.2.1.tail.right hparts.2.2.1 hparts.2.2.2.2.2.2.head hℓmem
                    hYbound outs hq)
              have houtsMap : (outs.map enc).length = q := (length_map_eq enc outs).trans hq
              let hsubQ : q + stkB - (outs.map enc).length ≡ stkB :=
                identityOfNatEq _ _ (by rw [houtsMap, add_sub_cancel_left_local])
              let htakePost : ((outs ++ vals.take B.length).map enc).take (q + stkB) ≡
                  outs.map enc ++ ((vals.take B.length).map enc).take stkB :=
                ((Identity.cong (List.take (q + stkB)) (mapAppend enc outs (vals.take B.length))).trans
                  (takeAppendOfLe (outs.map enc) ((vals.take B.length).map enc) (q + stkB)
                    (by rw [houtsMap]; exact Nat.le_add_right q stkB))).trans
                  (Identity.cong (fun k => outs.map enc ++ ((vals.take B.length).map enc).take k) hsubQ)
              let hdropPost : ((outs ++ vals.take B.length).map enc).drop (q + stkB) ≡
                  ((vals.take B.length).map enc).drop stkB :=
                ((Identity.cong (List.drop (q + stkB)) (mapAppend enc outs (vals.take B.length))).trans
                  (dropAppendOfLe (outs.map enc) ((vals.take B.length).map enc) (q + stkB)
                    (by rw [houtsMap]; exact Nat.le_add_right q stkB))).trans
                  (Identity.cong (fun k => ((vals.take B.length).map enc).drop k) hsubQ)
              have hsubEq : B₀.length + q - (q + stkB) = vals.length - hsim.lg.stkSize := by
                rw [hlenB, hlgEq, hparts.2.2.2.1]
                show B₀.length + q - (q + stkB) = B₀.length + a - (a + stkB)
                rw [Nat.add_comm B₀.length q, Nat.add_comm B₀.length a,
                  add_sub_add_left_local, add_sub_add_left_local]
              let hspillPost : hsim.spill.take (B₀.length + q - (q + stkB)) ≡
                  ((outs ++ vals.take B.length).map enc).drop (q + stkB) :=
                ((Identity.cong (fun k => hsim.spill.take k) (identityOfNatEq _ _ hsubEq)).trans
                  (hsim.spill_eq.trans hspillLanding)).trans hdropPost.symm
              match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
                  htr hparts.2.2.2.2.2.2.tail htake hq hnext' hsim.spill_len hspillPost hMem'
                  hrel' with
              | ⟨out', hgo', hsim'⟩ =>
                let hgo'' :=
                  Identity.transport
                    (fun n => Bytecode.Goes addr (evmSemantics cd) b
                      (Chain.start b n
                        (outs.map enc ++ ((vals.take B.length).map enc).take stkB, (mh', sh')))
                      out')
                    (lengthAppendSingle (Point.label albl) before')
                    (Identity.transport
                      (fun st => Bytecode.Goes addr (evmSemantics cd) b
                        (Chain.start b (before' ++ [Point.label albl]).length (st, (mh', sh')))
                        out')
                      htakePost hgo')
                ⟨out', hgoRet.trans hgo'', hsim'⟩ }

/-- The branch step of a bytecode, dispatching directly on the Boolean `bv`. -/
private def branchStepSim (ctx : BoxesAt ops w addr b)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true))
    {i m : Nat} {routes : List (Option WireRoute)} {boolTy : Ty}
    {vals : List (Tagged Val)} {s : State Part} {v : Tagged Val}
    {rt : WireRoute} {d' : Dest} {vals' : List (Tagged Val)}
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    {B : List Ty} {before₀ : List (Point evmTarget EvmLabel)}
    {routes' : List (Option WireRoute)} {tT tF : List (Point evmTarget EvmLabel)}
    (hroutes : nth? w.afterBox i = some routes)
    (hroutes' : nth? w.afterBox i = some routes')
    (hdepth : bypassOnStack (diagramSpillSlots w) 1 B.length + 2 ≤ 1024)
    (hT : transferAt w B.length 0 (bypassOnStack (diagramSpillSlots w) 1 B.length) routes'
      (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT)
    (hF : transferAt w B.length 0 (bypassOnStack (diagramSpillSlots w) 1 B.length) routes'
      (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF)
    (hP : PointsAt b.listing before₀
      (Point.label (boxLabel i m (1 + bypassOnStack (diagramSpillSlots w) 1 B.length)) ::
        Point.jump EvmJump.iftrue (takenLabel i m (bypassOnStack (diagramSpillSlots w) 1 B.length)) ::
        (tF ++ Point.label (takenLabel i m (bypassOnStack (diagramSpillSlots w) 1 B.length)) :: tT)))
    (htake : (vals.take B.length).length = B.length)
    (hnext : WiringDiagram.routeVals rt (vals.take B.length ++ []) = some (d', vals'))
    {spill : List Nat} {mh sh : Heap Nat Nat}
    (hspillLen : spill.length = diagramSpillSlots w)
    (hspillTake : spill.take (B.length + 0 - bypassOnStack (diagramSpillSlots w) 1 B.length) ≡
      ((vals.take B.length).map enc).drop (bypassOnStack (diagramSpillSlots w) 1 B.length))
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh) (hrel : Rel s sh)
    (hout : out ≡ Chain.start b
      (before₀ ++ [Point.label (boxLabel i m (1 + bypassOnStack (diagramSpillSlots w) 1 B.length))]).length
      (enc v :: ((vals.take B.length).map enc).take (bypassOnStack (diagramSpillSlots w) 1 B.length),
        (mh, sh))) :
    (bv : Bool) → asBool v = some bv →
      nth? routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m (if bv then 0 else 1)) =
        some (some rt) →
      (out' : Fragment.Out EvmState EvmStop K (Chain.Pos b)) ×
        Bytecode.Goes addr (evmSemantics cd) b out out' ×
        Sim w enc Rel addr b MemF ⟨d', vals', s⟩ out'
  | false, hbool, hroute =>
    let stkB := bypassOnStack (diagramSpillSlots w) 1 B.length
    have hz : enc v = 0 :=
      match hv : enc v with
      | 0 => rfl
      | _ + 1 =>
        False.elim (nomatch (hasBool v false hbool).mp (fun h => nomatch hv.symm.trans h))
    match transferAt_eq_some hF with
    | ⟨r', hr', htr⟩ =>
      have hrr : r' = rt := by
        rw [hroutes'] at hroutes
        cases hroutes
        change nth? routes (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) =
          some (some rt) at hroute
        rw [hroute] at hr'
        cases hr'
        rfl
      have hYlen : (((vals.take B.length).map enc).take stkB).length + 2 ≤ 1024 := by
        rw [length_take_of_le_local (by rw [length_map_eq, htake]; exact bypassOnStack_le _ 1 _)]
        exact hdepth
      let pLbl : Point evmTarget EvmLabel := Point.label (boxLabel i m (1 + stkB))
      let pJmp : Point evmTarget EvmLabel := Point.jump EvmJump.iftrue (takenLabel i m stkB)
      let hP₁ := hP.tail
      let hskip : Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b (before₀ ++ [pLbl]).length
            (0 :: ((vals.take B.length).map enc).take stkB, (mh, sh)))
          (Chain.start b ((before₀ ++ [pLbl]).length + 1)
            (((vals.take B.length).map enc).take stkB, (mh, sh))) :=
        hP₁.goes_iftrue_skipped hYlen
      let hskip' : Bytecode.Goes addr (evmSemantics cd) b out
          (Chain.start b ((before₀ ++ [pLbl]) ++ [pJmp]).length
            (((vals.take B.length).map enc).take stkB, (mh, sh))) :=
        Identity.transport
          (fun o => Bytecode.Goes addr (evmSemantics cd) b o
            (Chain.start b ((before₀ ++ [pLbl]) ++ [pJmp]).length
              (((vals.take B.length).map enc).take stkB, (mh, sh))))
          hout.symm
          (Identity.transport
            (fun wd => Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b (before₀ ++ [pLbl]).length
                (wd :: ((vals.take B.length).map enc).take stkB, (mh, sh)))
              (Chain.start b ((before₀ ++ [pLbl]) ++ [pJmp]).length
                (((vals.take B.length).map enc).take stkB, (mh, sh))))
            (identityOfNatEq (enc v) 0 hz).symm
            (Identity.transport
              (fun n => Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b (before₀ ++ [pLbl]).length
                  (0 :: ((vals.take B.length).map enc).take stkB, (mh, sh)))
                (Chain.start b n (((vals.take B.length).map enc).take stkB, (mh, sh))))
              (lengthAppendSingle pJmp (before₀ ++ [pLbl])).symm
              hskip))
      match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
          (byp := vals.take B.length) (outs := []) htr hP₁.tail.left htake rfl
          (hrr.symm ▸ hnext) hspillLen hspillTake hMem hrel with
      | ⟨out', hgo', hsim'⟩ => ⟨out', hskip'.trans hgo', hsim'⟩
  | true, hbool, hroute =>
    let stkB := bypassOnStack (diagramSpillSlots w) 1 B.length
    have hnz : enc v ≠ 0 := (hasBool v true hbool).mpr rfl
    match transferAt_eq_some hT with
    | ⟨r', hr', htr⟩ =>
      have hrr : r' = rt := by
        rw [hroutes'] at hroutes
        cases hroutes
        change nth? routes (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) =
          some (some rt) at hroute
        rw [hroute] at hr'
        cases hr'
        rfl
      have hYlen : (((vals.take B.length).map enc).take stkB).length + 2 ≤ 1024 := by
        rw [length_take_of_le_local (by rw [length_map_eq, htake]; exact bypassOnStack_le _ 1 _)]
        exact hdepth
      let pLbl : Point evmTarget EvmLabel := Point.label (boxLabel i m (1 + stkB))
      let pJmp : Point evmTarget EvmLabel := Point.jump EvmJump.iftrue (takenLabel i m stkB)
      let pTkn : Point evmTarget EvmLabel := Point.label (takenLabel i m stkB)
      let hP₁ := hP.tail
      let htaken : Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b (before₀ ++ [pLbl]).length
            (enc v :: ((vals.take B.length).map enc).take stkB, (mh, sh)))
          (Chain.start b ((((before₀ ++ [pLbl]) ++ [pJmp]) ++ tF).length + 1)
            (((vals.take B.length).map enc).take stkB, (mh, sh))) :=
        hP₁.goes_iftrue_taken ctx.closed ctx.nodup hP₁.tail.right.head hnz hYlen
      let htaken' : Bytecode.Goes addr (evmSemantics cd) b out
          (Chain.start b (((((before₀ ++ [pLbl]) ++ [pJmp]) ++ tF) ++ [pTkn]).length)
            (((vals.take B.length).map enc).take stkB, (mh, sh))) :=
        Identity.transport
          (fun o => Bytecode.Goes addr (evmSemantics cd) b o
            (Chain.start b (((((before₀ ++ [pLbl]) ++ [pJmp]) ++ tF) ++ [pTkn]).length)
              (((vals.take B.length).map enc).take stkB, (mh, sh))))
          hout.symm
          (Identity.transport
            (fun n => Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b (before₀ ++ [pLbl]).length
                (enc v :: ((vals.take B.length).map enc).take stkB, (mh, sh)))
              (Chain.start b n (((vals.take B.length).map enc).take stkB, (mh, sh))))
            (lengthAppendSingle pTkn (((before₀ ++ [pLbl]) ++ [pJmp]) ++ tF)).symm
            htaken)
      match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
          (byp := vals.take B.length) (outs := []) htr hP₁.tail.right.tail htake rfl
          (hrr.symm ▸ hnext) hspillLen hspillTake hMem hrel with
      | ⟨out', hgo', hsim'⟩ => ⟨out', htaken'.trans hgo', hsim'⟩

/-- The forward simulation of one step of a wiring diagram by `Chain.advance` of its lowered
bytecode, as a `StepSim`. -/
def BoxesAt.stepSim (ctx : BoxesAt ops w addr b)
    (hexit : b.listing = ctx.exit.1 ++ [Point.label (exitLabel w)])
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true))
    (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o) :
    StepSim (WiringDiagram.Stepped sem asBool w)
      (Prelude.Rel.graph (Chain.advance (fun c => Code.response addr (evmSemantics cd) c) b))
      (Sim w enc Rel addr b MemF) (Ends w enc Rel MemF) where
  exit cfg e p out hsim :=
    match stepView cfg p with
    | .exit k vals s hc hr =>
      let hsim₁ : Sim w enc Rel addr b MemF ⟨.exit k, vals, s⟩ out :=
        Identity.transport (fun c => Sim w enc Rel addr b MemF c out) hc hsim
      match k, hsim₁, hr with
      | _ + 1, hsim₁, _ =>
        False.elim (by
          have h := hsim₁.landing_eq
          cases h)
      | 0, hsim₁, hr =>
        let Ksp := diagramSpillSlots w
        let nOut := w.outerOut.portCount 0
        let nStk := outerStk Ksp nOut
        have hlgEq : hsim₁.lg = ⟨exitLabel w, 0, nOut, nStk, none⟩ :=
          (Option.some.inj hsim₁.landing_eq).symm
        have ha : hsim₁.before = ctx.exit.1 :=
          hsim₁.split.elim fun tail hsp => by
            have hsp' : b.listing = hsim₁.before ++ Point.label (exitLabel w) :: tail := by
              rw [hlgEq] at hsp
              exact hsp
            exact label_split_unique (by rw [← hsp']; exact ctx.nodup) (hsp'.symm.trans hexit)
        have hlenEq : hsim₁.before.length + 1 = b.listing.length :=
          (congrArg (fun xs => xs.length + 1) ha).trans
            ((length_append_add ctx.exit.1 [Point.label (exitLabel w)]).symm.trans
              (congrArg List.length hexit.symm))
        let hlgId : hsim₁.lg ≡ ⟨exitLabel w, 0, nOut, nStk, none⟩ :=
          identityOfLandingEq _ _ hlgEq
        let hstk : landingStack enc addr hsim₁.lg vals ≡ (vals.map enc).take nStk :=
          (Identity.cong (fun lg => landingStack enc addr lg vals) hlgId).trans
            (Identity.cong (fun xs => (xs.map enc).take nStk) (appendNil vals))
        let hspillExit : hsim₁.spill.take (vals.length - nStk) ≡ (vals.map enc).drop nStk :=
          ((Identity.cong (fun lg => hsim₁.spill.take (vals.length - lg.stkSize)) hlgId.symm).trans
            hsim₁.spill_eq).trans
            ((Identity.cong (fun lg => landingSpill enc lg vals) hlgId).trans
              (Identity.cong (fun xs => (xs.map enc).drop nStk) (appendNil vals)))
        have hvalLen : vals.length = nOut := by
          have h := hsim₁.length_eq
          rw [hlgEq] at h
          exact h.trans (Nat.zero_add nOut)
        let hout : out ≡
            Sum.inl (Sum.inr (none, ((vals.map enc).take nStk, (hsim₁.memHeap, hsim₁.heap)))) :=
          ((hsim₁.out_eq.trans
            (Identity.cong
              (fun n => Chain.start b n
                (landingStack enc addr hsim₁.lg vals, (hsim₁.memHeap, hsim₁.heap)))
              (identityOfNatEq _ _ hlenEq))).trans
            (Bytecode.start_length b _)).trans
            (Identity.cong
              (fun st => Sum.inl (Sum.inr (none, (st, (hsim₁.memHeap, hsim₁.heap))))) hstk)
        ⟨.inr (none, ((vals.map enc).take nStk, (hsim₁.memHeap, hsim₁.heap))),
          Loop.exit (Identity.cong
            (Chain.advance (fun c => Code.response addr (evmSemantics cd) c) b) hout),
          Identity.transport
            (fun e' => Ends w enc Rel MemF e'
              (.inr (none, ((vals.map enc).take nStk, (hsim₁.memHeap, hsim₁.heap)))))
            (Identity.inlInject hr).symm
            ⟨hsim₁.memHeap, hsim₁.heap, hsim₁.spill, .refl, hvalLen, .refl, hsim₁.spill_len,
              hspillExit, hsim₁.mem_star, hsim₁.rel⟩⟩
    | .opStop i m k vals s bspec o hc hbox hkind hstop hr =>
      let hsim₁ : Sim w enc Rel addr b MemF ⟨.box i m k, vals, s⟩ out :=
        Identity.transport (fun c => Sim w enc Rel addr b MemF c out) hc hsim
      let ent := ctx.op_entry (cd := cd) hbox.toEq hkind.toEq hsim₁
      let hsound := hops bspec (mem_of_nth? hbox.toEq) o hkind.toEq
      let hgo := hsound.stop (addr := addr) (rest := ent.rest) (mh := ent.memHeap)
        ctx.closed ctx.nodup ent.points hstop ent.rel ent.depth
      let hgo' : Bytecode.Goes addr (evmSemantics cd) b out (.inl (.inl (.inl Halt.stop))) :=
        Identity.transport
          (fun out₀ => Bytecode.Goes addr (evmSemantics cd) b out₀ (.inl (.inl (.inl Halt.stop))))
          ent.out_eq.symm hgo
      ⟨.inl (.inl Halt.stop),
        hgo'.loop,
        Identity.transport (fun e' => Ends w enc Rel MemF e' (.inl (.inl Halt.stop)))
          (Identity.inlInject hr).symm .refl⟩
    | .opNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      (Identity.inlNotInr hr).elim
    | .branchNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      (Identity.inlNotInr hr).elim
  next cfg cfg' p out hsim :=
    match stepView cfg p with
    | .exit _ _ _ _ hr => (Identity.inrNotInl hr).elim
    | .opStop _ _ _ _ _ _ _ _ _ _ _ hr => (Identity.inrNotInl hr).elim
    | .opNext i m k vals s bspec routes o outs s' rt d' vals'
        hc hbox hroutes hkind hout hroute hnext hr =>
      let hsim₁ : Sim w enc Rel addr b MemF ⟨.box i m k, vals, s⟩ out :=
        Identity.transport (fun c => Sim w enc Rel addr b MemF c out) hc hsim
      let ent := ctx.op_entry (cd := cd) hbox.toEq hkind.toEq hsim₁
      let hsound := hops bspec (mem_of_nth? hbox.toEq) o hkind.toEq
      let res := hsound.ok (addr := addr) (rest := ent.rest) (mh := ent.memHeap)
        ctx.closed ctx.nodup ent.points hout ent.rel ent.depth
      let found := OpSem.stepOutcome_ok hout
      have hq : outs.length = (S.outVals o).length :=
        harity o _ _ outs found.1 found.2.1.toEq
      let contRes := ent.cont hroutes.toEq hroute.toEq hq hnext.toEq
        (starResp res.2.2.1 ent.mem_star) res.2.2.2.1
      let hgo₁ : Bytecode.Goes addr (evmSemantics cd) b out
          (Chain.start b (ent.before.length + (ops.code o ent.ψ (.inner i)).length)
            (outs.map enc ++ ent.rest, (res.1, res.2.1))) :=
        Identity.transport
          (fun out₀ => Bytecode.Goes addr (evmSemantics cd) b out₀
            (Chain.start b (ent.before.length + (ops.code o ent.ψ (.inner i)).length)
              (outs.map enc ++ ent.rest, (res.1, res.2.1))))
          ent.out_eq.symm res.2.2.2.2
      ⟨contRes.1,
        hgo₁.trans contRes.2.1,
        Identity.transport (fun c => Sim w enc Rel addr b MemF c contRes.1)
          (Identity.inrInject hr).symm contRes.2.2⟩
    | .branchNext i m k vals s bspec routes boolTy v bv rt d' vals'
        hc hbox hroutes hkind hin hbool hroute hnext hr =>
      let hsim₁ : Sim w enc Rel addr b MemF ⟨.box i m k, vals, s⟩ out :=
        Identity.transport (fun c => Sim w enc Rel addr b MemF c out) hc hsim
      have hlg' : boxLanding (diagramSpillSlots w) i m bspec = some hsim₁.lg := by
        have h := hsim₁.landing_eq
        rw [landing_box, hbox.toEq] at h
        exact h
      match boxLanding_branch hkind.toEq hlg' with
      | ⟨B, hB, hlgEq⟩ =>
        have hportEq : bspec.bypass.portCount m = B.length := by
          unfold Boundary.portCount
          rw [hB]
        let hport : bspec.bypass.portCount m ≡ B.length :=
          identityOfNatEq (bspec.bypass.portCount m) B.length hportEq
        let hsplit : WiringDiagram.splitAt (bspec.bypass.portCount m) vals ≡
            (vals.take B.length, vals.drop B.length) :=
          (Identity.cong (fun k => WiringDiagram.splitAt k vals) hport).trans
            (splitAtEq B.length vals)
        let hdrop : vals.drop B.length ≡ [v] := (Identity.cong Prod.snd hsplit).symm.trans hin
        match ctx.branch_entry hbox.toEq hkind.toEq hB with
        | ⟨before₀, routes', tT, tF, hparts⟩ =>
          let stkB := bypassOnStack (diagramSpillSlots w) 1 B.length
          let lbl := boxLabel i m (1 + stkB)
          let pLbl : Point evmTarget EvmLabel := Point.label lbl
          have ha : hsim₁.before = before₀ :=
            hsim₁.split.elim fun tail hsp =>
              hparts.2.2.2.2.head.elim fun _ hhead => by
                have hsp' : b.listing = hsim₁.before ++ pLbl :: tail := by
                  rw [hlgEq] at hsp
                  exact hsp
                exact label_split_unique (by rw [← hsp']; exact ctx.nodup) (hsp'.symm.trans hhead)
          let hpos : hsim₁.before.length + 1 ≡ (before₀ ++ [pLbl]).length :=
            (Identity.cong (· + 1) (identityOfNatEq hsim₁.before.length before₀.length
              (congrArg List.length ha))).trans
              (lengthAppendSingle pLbl before₀).symm
          let hlgId : hsim₁.lg ≡ ⟨lbl, B.length, 1, 1 + stkB, none⟩ :=
            identityOfLandingEq _ _ hlgEq
          let h1stk : 1 + stkB ≡ stkB + 1 := identityOfNatEq (1 + stkB) (stkB + 1) (Nat.add_comm 1 stkB)
          let hstk : landingStack enc addr hsim₁.lg vals ≡
              enc v :: ((vals.take B.length).map enc).take stkB :=
            ((Identity.cong (fun lg => landingStack enc addr lg vals) hlgId).trans
              (Identity.cong (fun xs => ((xs ++ vals.take B.length).map enc).take (1 + stkB)) hdrop)).trans
              (Identity.cong (fun k => (enc v :: (vals.take B.length).map enc).take k) h1stk)
          let hspillBrLanding : landingSpill enc hsim₁.lg vals ≡
              ((vals.take B.length).map enc).drop stkB :=
            ((Identity.cong (fun lg => landingSpill enc lg vals) hlgId).trans
              (Identity.cong (fun xs => ((xs ++ vals.take B.length).map enc).drop (1 + stkB)) hdrop)).trans
              (Identity.cong (fun k => (enc v :: (vals.take B.length).map enc).drop k) h1stk)
          have hlenB : vals.length = B.length + 1 := by
            have h := hsim₁.length_eq
            rw [hlgEq] at h
            exact h
          have htake : (vals.take B.length).length = B.length :=
            length_take_of_add B.length vals hlenB
          have hsubBr : B.length + 0 - stkB = vals.length - hsim₁.lg.stkSize := by
            rw [hlenB, hlgEq]
            show B.length - stkB = B.length + 1 - (1 + stkB)
            rw [Nat.add_comm B.length 1, add_sub_add_left_local]
          let hspillBr : hsim₁.spill.take (B.length + 0 - stkB) ≡
              ((vals.take B.length).map enc).drop stkB :=
            (Identity.cong (fun k => hsim₁.spill.take k) (identityOfNatEq _ _ hsubBr)).trans
              (hsim₁.spill_eq.trans hspillBrLanding)
          let hout' : out ≡
              Chain.start b (before₀ ++ [pLbl]).length
                (enc v :: ((vals.take B.length).map enc).take stkB, (hsim₁.memHeap, hsim₁.heap)) :=
            hsim₁.out_eq.trans
              ((Identity.cong
                  (fun n => Chain.start b n
                    (landingStack enc addr hsim₁.lg vals, (hsim₁.memHeap, hsim₁.heap)))
                  hpos).trans
                (Identity.cong
                  (fun st => Chain.start b (before₀ ++ [pLbl]).length
                    (st, (hsim₁.memHeap, hsim₁.heap)))
                  hstk))
          have hnext' : WiringDiagram.routeVals rt (vals.take B.length ++ []) = some (d', vals') := by
            have hfst : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 =
                vals.take B.length := (Identity.cong Prod.fst hsplit).toEq
            rw [(appendNil _).toEq, ← hfst]
            exact hnext.toEq
          let res := branchStepSim ctx (MemF := MemF) (boolTy := boolTy) (vals := vals)
            (s := s) (v := v) (rt := rt) (d' := d') (vals' := vals')
            hasBool hroutes.toEq hparts.1 hparts.2.1 hparts.2.2.1 hparts.2.2.2.1 hparts.2.2.2.2
            htake hnext' hsim₁.spill_len hspillBr hsim₁.mem_star hsim₁.rel hout' bv hbool.toEq
            hroute.toEq
          ⟨res.1,
            res.2.1,
            Identity.transport (fun c => Sim w enc Rel addr b MemF c res.1)
              (Identity.inrInject hr).symm res.2.2⟩

/-- A run of a lowered wiring diagram produces a loop run of `Chain.advance` on a closed typed
form of its listing, ending at a response matching `EvmLower.Ends`. -/
def lowerDiagram_loop {l : List (Point evmTarget EvmLabel)}
    (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {spill : List Nat} {mh₀ sh : Heap Nat Nat}
    {c : WiringDiagram.Config Val Part} {e : WiringDiagram.End Val Part}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hspillLen : spill.length = diagramSpillSlots w)
    (hspillTake : spill.take (w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)) ≡
      (inVals.map enc).drop (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh₀)
    (hentry : WiringDiagram.entryConfig w 0 inVals s ≡ some c)
    (hrun : WiringDiagram.Run sem asBool w c e) (hrel : Rel s sh) :
    (y : Response EvmState EvmStop K) ×
      Loop (Prelude.Rel.graph (Chain.advance (fun c => Code.response addr (evmSemantics cd) c) b))
        (Chain.start b 0
          ((inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
            (mh₀, sh))) y ×
      Ends w enc Rel MemF e y :=
  let started := routeConfigSome (nth? w.entry 0) .refl hentry
  let ctx := boxesAt_of_listing (addr := addr) hl hb closed hbound hinj
  have hexit : b.listing = ctx.exit.1 ++ [Point.label (exitLabel w)] :=
    hb.trans ((lowerDiagram_eq_some hl).2.2.2.2.1.trans (list_append_assoc _ _ _).symm)
  let ent := lowerDiagram_entry_sim (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
    hl hb ctx hin started.2.1.toEq started.2.2.2.2.1.toEq hspillLen hspillTake hMem hrel
  let sim₀ : Sim w enc Rel addr b MemF c ent.1 :=
    Identity.transport (fun cfg => Sim w enc Rel addr b MemF cfg ent.1)
      started.2.2.2.2.2.symm ent.2.2
  let body := (ctx.stepSim (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
    hexit hasBool harity hops).run hrun ent.1 sim₀
  ⟨body.1, Loop.afterSteps ent.2.1 body.2.1, body.2.2⟩

/-- A run of a lowered wiring diagram produces a run of a closed typed form of its listing,
ending at a response matching `EvmLower.Ends`. -/
def lowerDiagram_run {l : List (Point evmTarget EvmLabel)}
    (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {spill : List Nat} {mh₀ sh : Heap Nat Nat}
    {c : WiringDiagram.Config Val Part} {e : WiringDiagram.End Val Part}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hspillLen : spill.length = diagramSpillSlots w)
    (hspillTake : spill.take (w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)) ≡
      (inVals.map enc).drop (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh₀)
    (hentry : WiringDiagram.entryConfig w 0 inVals s ≡ some c)
    (hrun : WiringDiagram.Run sem asBool w c e) (hrel : Rel s sh) :
    (y : Response EvmState EvmStop K) ×
      Bytecode.runs addr (evmSemantics cd) b
        (none, ((inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
          (mh₀, sh))) y ×
      Ends w enc Rel MemF e y :=
  let res := lowerDiagram_loop (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
    hl hb closed hbound hinj hasBool harity hops hin hspillLen hspillTake hMem hentry hrun hrel
  ⟨res.1, Bytecode.runsOfLoop res.2.1, res.2.2⟩

end Simulation

/-! ### Relational projections to `Bytecode.Goes` and `EvmMachine` -/

/-- Two binders of a listing after the same number of opcodes are the same binder. -/
theorem label_of_pcAfter_eq (addr : EvmLabel → Nat) {ℓ ℓ' : EvmLabel} :
    ∀ {a a' c c' : List (Point evmTarget EvmLabel)},
      a ++ .label ℓ :: c = a' ++ .label ℓ' :: c' → pcAfter addr a = pcAfter addr a' → ℓ = ℓ'
  | [], [], _, _, h, _ => by
      cases h
      rfl
  | [], p :: a', c, c', h, hpc => by
      have hp : Point.label ℓ = p := (List.cons.inj h).1
      subst hp
      have e : pcAfter addr (Point.label ℓ :: a') = 1 + pcAfter addr a' :=
        pcAfter_append addr [.label ℓ] a'
      rw [e] at hpc
      have h0 : (0 : Nat) = 1 + pcAfter addr a' := hpc
      omega
  | p :: a, [], c, c', h, hpc => by
      have hp : p = Point.label ℓ' := (List.cons.inj h).1
      subst hp
      have e : pcAfter addr (Point.label ℓ' :: a) = 1 + pcAfter addr a :=
        pcAfter_append addr [.label ℓ'] a
      rw [e] at hpc
      have h0 : 1 + pcAfter addr a = (0 : Nat) := hpc
      omega
  | p :: a, p' :: a', c, c', h, hpc => by
      obtain ⟨hp, ht⟩ := List.cons.inj h
      subst hp
      have e : pcAfter addr (p :: a) = pcAfter addr [p] + pcAfter addr a :=
        pcAfter_append addr [p] a
      have e' : pcAfter addr (p :: a') = pcAfter addr [p] + pcAfter addr a' :=
        pcAfter_append addr [p] a'
      rw [e, e'] at hpc
      exact label_of_pcAfter_eq addr ht (Nat.add_left_cancel hpc)

/-- Two binders of a placed listing with the same address are the same binder. -/
theorem Placed.addr_injective {addr : EvmLabel → Nat} {code : List Opcode}
    {pre l : List (Point evmTarget EvmLabel)} (hP : Placed addr code pre l) {ℓ ℓ' : EvmLabel}
    (hℓ : ℓ ∈ binders l) (hℓ' : ℓ' ∈ binders l) (h : addr ℓ' = addr ℓ) : ℓ' = ℓ := by
  obtain ⟨a, c, rfl⟩ := exists_binder hℓ
  obtain ⟨a', c', hs⟩ := exists_binder hℓ'
  have h₁ := (hP.label a ℓ c rfl).2
  have h₂ := (hP.label a' ℓ' c' hs).2
  rw [h, h₁] at h₂
  have hpc : pcAfter addr (pre ++ a) = pcAfter addr (pre ++ a') := Option.some.inj h₂
  rw [pcAfter_append, pcAfter_append] at hpc
  exact (label_of_pcAfter_eq addr hs (Nat.add_left_cancel hpc)).symm

section Theorems

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type} {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
  {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {l pre : List (Point evmTarget EvmLabel)}
  {addr : EvmLabel → Nat} {code : List Opcode} {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
  {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}

/-- Two lists of the same length with equal `nthD` at every index are equal. -/
private theorem list_eq_of_nthD : ∀ {xs ys : List Nat},
    xs.length = ys.length → (∀ j < xs.length, nthD xs j 0 = nthD ys j 0) → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => nomatch h
  | _ :: _, [], h, _ => nomatch h
  | x :: xs, y :: ys, hlen, h => by
      have hx : x = y := h 0 (Nat.zero_lt_succ _)
      have htl : xs = ys :=
        list_eq_of_nthD (Nat.succ.inj hlen) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))
      rw [hx, htl]

/-- Indexing into `MemCells.rangeMap f start n` below `n`. -/
private theorem nthD_rangeMap_lt (f : Nat → Nat) : ∀ (start n j : Nat),
    j < n → nthD (MemCells.rangeMap f start n) j 0 = f (start + j)
  | _, 0, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | start, _ + 1, 0, _ => rfl
  | start, n + 1, j + 1, hj => by
      have ih := nthD_rangeMap_lt f (start + 1) n j (Nat.lt_of_succ_lt_succ hj)
      have hadd : start + 1 + j = start + (j + 1) := Nat.succ_add start j
      rw [hadd] at ih
      exact ih

/-- Indexing into `xs.take k` below `k`. -/
private theorem nthD_take_lt : ∀ (k : Nat) (xs : List Nat) (j : Nat),
    j < k → nthD (xs.take k) j 0 = nthD xs j 0
  | 0, _, _, hj => False.elim (Nat.not_lt_zero _ hj)
  | _ + 1, [], _, _ => rfl
  | _ + 1, _ :: _, 0, _ => rfl
  | k + 1, _ :: xs, j + 1, hj => nthD_take_lt k xs j (Nat.lt_of_succ_lt_succ hj)

/-- Indexing into `xs.drop k`. -/
private theorem nthD_drop_eq : ∀ (k : Nat) (xs : List Nat) (j : Nat),
    nthD (xs.drop k) j 0 = nthD xs (k + j) 0
  | 0, xs, j => by rw [Nat.zero_add]; rfl
  | _ + 1, [], _ => rfl
  | k + 1, _ :: xs, j => by
      have ih := nthD_drop_eq k xs j
      have hadd : k + 1 + j = (k + j) + 1 := Nat.succ_add k j
      rw [hadd]
      exact ih

/-- A run of a diagram is a path of a typed form of its listing with no import: from the first
code point with the stack-resident input words and framed spill buffer to the end of the bytecode
with the stack-resident output words, updated framed spill buffer, and a storage heap related to
the final state. -/
theorem lowerDiagram_goes {MemF : Heap Nat Nat → Type} (hl : lowerDiagram ops w = some l)
    (hb : b.listing = l) (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {spill : List Nat}
    {mh₀ sh : Heap Nat Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hspillLen : spill.length = diagramSpillSlots w)
    (hspillTake : spill.take (w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)) ≡
      (inVals.map enc).drop (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh₀)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hrel : Rel s sh) :
    ∃ mh' sh' spill', spill'.length = diagramSpillSlots w ∧
      outVals.length = w.outerOut.portCount 0 ∧
      Nonempty (spill'.take (outVals.length -
          outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)) ≡
        (outVals.map enc).drop (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0))) ∧
      Nonempty (PRSA.Star (MemCells 0 spill') MemF mh') ∧
      Nonempty (Rel s' sh') ∧
      Nonempty (Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b 0
          ((inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
            (mh₀, sh)))
        (.inl (.inr (none,
          ((outVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)),
            (mh', sh')))))) := by
  obtain ⟨c, hc, ⟨hrun⟩⟩ := WiringDiagram.runs_iff_run.mp hruns
  let res := lowerDiagram_loop (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
    hl hb closed hbound hinj hasBool harity hops hin hspillLen hspillTake hMem (Identity.ofEq hc)
    hrun hrel
  rcases res with ⟨y, hloop, mh', sh', spill', _, houtLen, hy, hspLen', hspTake', hMem', hrel'⟩
  rw [hy.toEq] at hloop
  exact ⟨mh', sh', spill', hspLen', houtLen, ⟨hspTake'⟩, ⟨hMem'⟩, ⟨hrel'⟩,
    ⟨Bytecode.Goes.ofLoop hloop⟩⟩

/-- A run of a diagram to an operation that stops is a path of a typed form of its listing with
no import, from the first code point with the stack-resident input words and framed spill buffer to
a revert. -/
theorem lowerDiagram_goes_stop {MemF : Heap Nat Nat → Type} (hl : lowerDiagram ops w = some l)
    (hb : b.listing = l) (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {spill : List Nat} {mh₀ sh : Heap Nat Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hspillLen : spill.length = diagramSpillSlots w)
    (hspillTake : spill.take (w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)) ≡
      (inVals.map enc).drop (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
    (hMem : PRSA.Star (MemCells 0 spill) MemF mh₀)
    (hstops : w.Stops sem asBool 0 inVals s) (hrel : Rel s sh) :
    Nonempty (Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b 0
        ((inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
          (mh₀, sh)))
      (.inl (.inl (.inl Halt.stop)))) := by
  obtain ⟨c, hc, ⟨hrun⟩⟩ := WiringDiagram.stops_iff_run.mp hstops
  let res := lowerDiagram_loop (enc := enc) (Rel := Rel) (cd := cd) (MemF := MemF)
    hl hb closed hbound hinj hasBool harity hops hin hspillLen hspillTake hMem (Identity.ofEq hc)
    hrun hrel
  rcases res with ⟨y, hloop, hy⟩
  rw [hy.toEq] at hloop
  exact ⟨Bytecode.Goes.ofLoop hloop⟩

omit [DecidableEq Eff] in
/-- The stack-resident input values of a lowered diagram are at most 1024 words. -/
theorem lowerDiagram_entry_stk_le (hl : lowerDiagram ops w = some l) :
    outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) ≤ 1024 := by
  cases (inferInstance : Decidable (diagramSpillSlots w = 0)) with
  | isTrue h0 =>
      obtain ⟨ec, _, hec, _, _, _⟩ := lowerDiagram_eq_some hl
      obtain ⟨r, _, htr⟩ := transferAt_eq_some hec
      obtain ⟨_, _, _, _, _, _, _, hbranch⟩ := transfer_eq_some htr
      rw [if_pos h0] at hbranch
      unfold outerStk
      rw [if_pos h0]
      have h1 : w.outerIn.portCount 0 ≤ 0 + w.outerIn.portCount 0 :=
        Nat.le_of_eq (Nat.zero_add _).symm
      have h2 : 0 + w.outerIn.portCount 0 ≤ 0 + w.outerIn.portCount 0 + r.portSrc.length :=
        Nat.le_add_right _ _
      have h3 : 0 + w.outerIn.portCount 0 + r.portSrc.length ≤
          0 + w.outerIn.portCount 0 + r.portSrc.length + 2 :=
        Nat.le_add_right _ _
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 hbranch.2.2.1))
  | isFalse hne =>
      exact Nat.le_trans (outerStk_le_twelve hne _) (by decide)

omit [DecidableEq Eff] in
/-- Helper connecting an initial machine memory `mem` satisfying `hInit` to `MemCells.rangeMap`. -/
private theorem rangeMap_take_eq_drop {w : WiringDiagram S} {inVals : List (Tagged Val)}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map enc)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0) :
    (MemCells.rangeMap (fun i => memRead mem i) 0 (diagramSpillSlots w)).take
        (w.outerIn.portCount 0 - outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)) =
      (inVals.map enc).drop (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)) := by
  let Ksp := diagramSpillSlots w
  let nIn := w.outerIn.portCount 0
  let nStk := outerStk Ksp nIn
  have hle : nIn - nStk ≤ Ksp := outerInSpill_le_spillSlots w
  have hlenL : ((MemCells.rangeMap (fun i => memRead mem i) 0 Ksp).take (nIn - nStk)).length =
      nIn - nStk :=
    length_take_of_le_local (by rw [MemCells.length_rangeMap]; exact hle)
  have hlenR : ((inVals.map enc).drop nStk).length = nIn - nStk := by
    rw [length_drop_eq_local, length_map_eq, hin]
  apply list_eq_of_nthD (hlenL.trans hlenR.symm)
  intro j hj
  rw [hlenL] at hj
  rw [nthD_take_lt (nIn - nStk) _ j hj,
    nthD_rangeMap_lt (fun i => memRead mem i) 0 Ksp j (Nat.lt_of_lt_of_le hj hle),
    Nat.zero_add, nthD_drop_eq nStk (inVals.map enc) j]
  exact hInit j hj

/-- A run of a diagram is a run of the machine through the placed listing of the diagram:
from the first opcode of the listing with the stack-resident input values and initialized spill
slots to the first opcode after the listing with the stack-resident output values and spill-slot
output values. -/
theorem lowerDiagram_runs_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {sh : Heap Nat Nat}
    {mem : List Nat} {aw : Nat} {σ : Nat → Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map enc)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s')
    (hT : Heap.Total sh σ) (hrel : Rel s sh) :
    ∃ sh' mem' aw' σ', Heap.Total sh' σ' ∧ Nonempty (Rel s' sh') ∧
      outVals.length = w.outerOut.portCount 0 ∧
      (∀ j < outVals.length - outerStk (diagramSpillSlots w) (w.outerOut.portCount 0),
        memRead mem' j = nthD (outVals.map enc)
          (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) + j) 0) ∧
      Machine.Goes cd code
        ⟨pcAfter addr pre,
          (inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
          mem, aw, σ⟩
        ⟨pcAfter addr (pre ++ l),
          (outVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)),
          mem', aw', σ'⟩ := by
  obtain ⟨K, b, hof, closed⟩ := lowerDiagram_typedForm hl
  have hb : b.listing = l := Bytecode.listing_ofListing hof
  obtain ⟨c, hc, ⟨hrun⟩⟩ := WiringDiagram.runs_iff_run.mp hruns
  let f := fun i => memRead mem i
  let Ksp := diagramSpillSlots w
  let hMem₀ := MemCells.ofTotal f Ksp
  have hspTake : (MemCells.rangeMap f 0 Ksp).take
      (w.outerIn.portCount 0 - outerStk Ksp (w.outerIn.portCount 0)) =
      (inVals.map enc).drop (outerStk Ksp (w.outerIn.portCount 0)) :=
    rangeMap_take_eq_drop (enc := enc) hin hInit
  let res := lowerDiagram_run (enc := enc) (Rel := Rel) (cd := cd) (b := b) (addr := addr)
    (MemF := fun h => h ≡ MemCells.tailFromOf f Ksp)
    hl hb closed (fun ℓ hℓ => (hP.binder_target hℓ).1)
    (fun ℓ hℓ ℓ' hℓ' e => hP.addr_injective hℓ hℓ' e) hasBool harity hops hin
    (MemCells.length_rangeMap f 0 Ksp) (Identity.ofEq hspTake) hMem₀ (Identity.ofEq hc)
    hrun hrel
  rcases res with ⟨y, brun, mh', sh', spill', _, houtLen, hy, hspLen', hspTake', hMem', hrel'⟩
  rw [hy.toEq] at brun
  have hP' : Placed addr code pre b.listing := by
    rw [hb]
    exact hP
  have hstkInLen : ((inVals.map enc).take (outerStk Ksp (w.outerIn.portCount 0))).length ≤ 1024 := by
    rw [length_take_of_le_local (by rw [length_map_eq, hin]; exact outerStk_le Ksp _)]
    exact lowerDiagram_entry_stk_le hl
  have hpost := closed_adequate (cd := cd) (aw := aw) b closed pre hP'
    ((inVals.map enc).take (outerStk Ksp (w.outerIn.portCount 0)), (Heap.total f, sh))
    (fun _ => rfl) hT hstkInLen _ brun
  obtain ⟨mem', aw', σ', hM', hT', hgoM, _⟩ := hpost
  rw [hb] at hgoM
  refine ⟨sh', mem', aw', σ', hT', ⟨hrel'⟩, houtLen, ?_, hgoM⟩
  intro j hj
  have hjSpill : j < spill'.length := by
    rw [hspLen']
    exact Nat.lt_of_lt_of_le (houtLen ▸ hj) (outerOutSpill_le_spillSlots w)
  have h1 : memRead mem' j = nthD spill' j 0 := MemCells.memTotal_read hMem' hM' hjSpill
  have h2 : nthD spill' j 0 = nthD (spill'.take (outVals.length - outerStk Ksp (w.outerOut.portCount 0))) j 0 :=
    (nthD_take_lt (outVals.length - outerStk Ksp (w.outerOut.portCount 0)) spill' j hj).symm
  rw [h1, h2, hspTake'.toEq, nthD_drop_eq]

/-- A run of a diagram to an operation that stops is a run of the machine, from the first
opcode of the placed listing of the diagram, that ends with a revert. -/
theorem lowerDiagram_stops_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {sh : Heap Nat Nat}
    {mem : List Nat} {aw : Nat} {σ : Nat → Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map enc)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hstops : w.Stops sem asBool 0 inVals s)
    (hT : Heap.Total sh σ) (hrel : Rel s sh) :
    ∃ g, Machine.Ends cd code
      ⟨pcAfter addr pre,
        (inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
        mem, aw, σ⟩ g none := by
  obtain ⟨K, b, hof, closed⟩ := lowerDiagram_typedForm hl
  have hb : b.listing = l := Bytecode.listing_ofListing hof
  obtain ⟨c, hc, ⟨hrun⟩⟩ := WiringDiagram.stops_iff_run.mp hstops
  let f := fun i => memRead mem i
  let Ksp := diagramSpillSlots w
  let hMem₀ := MemCells.ofTotal f Ksp
  have hspTake : (MemCells.rangeMap f 0 Ksp).take
      (w.outerIn.portCount 0 - outerStk Ksp (w.outerIn.portCount 0)) =
      (inVals.map enc).drop (outerStk Ksp (w.outerIn.portCount 0)) :=
    rangeMap_take_eq_drop (enc := enc) hin hInit
  let res := lowerDiagram_run (enc := enc) (Rel := Rel) (cd := cd) (b := b) (addr := addr)
    (MemF := fun h => h ≡ MemCells.tailFromOf f Ksp)
    hl hb closed (fun ℓ hℓ => (hP.binder_target hℓ).1)
    (fun ℓ hℓ ℓ' hℓ' e => hP.addr_injective hℓ hℓ' e) hasBool harity hops hin
    (MemCells.length_rangeMap f 0 Ksp) (Identity.ofEq hspTake) hMem₀ (Identity.ofEq hc)
    hrun hrel
  rcases res with ⟨y, brun, hy⟩
  rw [hy.toEq] at brun
  have hP' : Placed addr code pre b.listing := by
    rw [hb]
    exact hP
  have hstkInLen : ((inVals.map enc).take (outerStk Ksp (w.outerIn.portCount 0))).length ≤ 1024 := by
    rw [length_take_of_le_local (by rw [length_map_eq, hin]; exact outerStk_le Ksp _)]
    exact lowerDiagram_entry_stk_le hl
  exact closed_adequate (cd := cd) (aw := aw) b closed pre hP'
    ((inVals.map enc).take (outerStk Ksp (w.outerIn.portCount 0)), (Heap.total f, sh))
    (fun _ => rfl) hT hstkInLen _ brun

variable {post : List (Point evmTarget EvmLabel)}

/-- Semantic preservation of the lowering, for a run to the exit. -/
theorem lowerDiagram_runs (hl : lowerDiagram ops w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {sh : Heap Nat Nat}
    {mem : List Nat} {aw : Nat} {σ : Nat → Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map enc)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s')
    (hT : Heap.Total sh σ) (hrel : Rel s sh) :
    ∃ sh' mem' aw' σ', Heap.Total sh' σ' ∧ Nonempty (Rel s' sh') ∧
      outVals.length = w.outerOut.portCount 0 ∧
      (∀ j < outVals.length - outerStk (diagramSpillSlots w) (w.outerOut.portCount 0),
        memRead mem' j = nthD (outVals.map enc)
          (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) + j) 0) ∧
      Machine.Goes cd (assembleAt addr (pre ++ l ++ post))
        ⟨(assembleAt addr pre).length,
          (inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
          mem, aw, σ⟩
        ⟨(assembleAt addr (pre ++ l)).length,
          (outVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)),
          mem', aw', σ'⟩ :=
  lowerDiagram_runs_placed hl (placed_of_labelsAt post hlabels hsize) hasBool harity hops hin
    hInit hruns hT hrel

/-- Semantic preservation of the lowering, for a run that stops. -/
theorem lowerDiagram_stops (hl : lowerDiagram ops w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {sh : Heap Nat Nat}
    {mem : List Nat} {aw : Nat} {σ : Nat → Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map enc)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hstops : w.Stops sem asBool 0 inVals s)
    (hT : Heap.Total sh σ) (hrel : Rel s sh) :
    ∃ g, Machine.Ends cd (assembleAt addr (pre ++ l ++ post))
      ⟨(assembleAt addr pre).length,
        (inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
        mem, aw, σ⟩ g none :=
  lowerDiagram_stops_placed hl (placed_of_labelsAt post hlabels hsize) hasBool harity hops hin
    hInit hstops hT hrel

omit [DecidableEq Eff] in
/-- The listing of a lowered diagram is placed in its machine code. -/
theorem placed_assemble (hl : lowerDiagram ops w = some l) :
    Placed (fun ℓ => labelOffset ℓ 0 l) (assemble l) [] l :=
  placed_listing l (lowerDiagram_binders_nodup hl) (Nat.le_of_lt (lowerDiagram_size hl))

/-- Semantic preservation of the lowering for the program `assemble l`, for a run to the
exit. -/
theorem lowerDiagram_runs_assemble (hl : lowerDiagram ops w = some l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {sh : Heap Nat Nat}
    {mem : List Nat} {aw : Nat} {σ : Nat → Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map enc)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s')
    (hT : Heap.Total sh σ) (hrel : Rel s sh) :
    ∃ sh' mem' aw' σ', Heap.Total sh' σ' ∧ Nonempty (Rel s' sh') ∧
      outVals.length = w.outerOut.portCount 0 ∧
      (∀ j < outVals.length - outerStk (diagramSpillSlots w) (w.outerOut.portCount 0),
        memRead mem' j = nthD (outVals.map enc)
          (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0) + j) 0) ∧
      Machine.Goes cd (assemble l)
        ⟨0, (inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
          mem, aw, σ⟩
        ⟨(assemble l).length,
          (outVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0)),
          mem', aw', σ'⟩ :=
  lowerDiagram_runs_placed hl (placed_assemble hl) hasBool harity hops hin hInit hruns hT hrel

/-- Semantic preservation of the lowering for the program `assemble l`, for a run that stops. -/
theorem lowerDiagram_stops_assemble (hl : lowerDiagram ops w = some l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {sh : Heap Nat Nat}
    {mem : List Nat} {aw : Nat} {σ : Nat → Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hInit : ∀ j < w.outerIn.portCount 0 -
        outerStk (diagramSpillSlots w) (w.outerIn.portCount 0),
      memRead mem j = nthD (inVals.map enc)
        (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0) + j) 0)
    (hstops : w.Stops sem asBool 0 inVals s)
    (hT : Heap.Total sh σ) (hrel : Rel s sh) :
    ∃ g, Machine.Ends cd (assemble l)
      ⟨0, (inVals.map enc).take (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)),
        mem, aw, σ⟩ g none :=
  lowerDiagram_stops_placed hl (placed_assemble hl) hasBool harity hops hin hInit hstops hT hrel

end Theorems

end Sonatina
