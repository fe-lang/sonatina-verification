import Sonatina.Checks.EvmLower
import Sonatina.EvmStructuralSound
import Sonatina.KernelCompare

/-!
# Checks of the lowered shared code in the structural semantics

The listing of `Sonatina.Checks.EvmLower.sharedAdd` from `lowerDiagram`: a branch whose two arms
share the addition of box `1`. Each arm pushes the address of its code after the addition and
jumps to the shared code, and the shared code returns with one `JUMP` to the address on the
stack. The lowering emits this `JUMP` as a return point with a reference to the label after the
box for each of the two bypass cases.

1. The closed typed form of the listing, and its return point.
2. The run of the typed form in the structural semantics from an arbitrary word, memory, and
   heap, for each value of the condition: the product for a true condition and the difference
   for a false one.
3. The run of the machine on the machine code of the listing goes from the start to the end of
   the code with the same word: the instance of `listing_adequate`.
4. Negative check: the listing with a plain `JUMP` for the return point has the same machine
   code and a closed typed form, and the `JUMP` has no step in the structural semantics.
5. Axiom audit.

The kernel compares the two sides of each identity of a run (`kernel_rfl`, `kernel_exact`), and
the elaborator does not run the search.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmLowerStructural

open Prelude
open scoped Prelude
open Sonatina.Checks.EvmLower (sharedAdd listing)

/-! ### 1. The closed typed form -/

abbrev shapeOf : EvmLabel → List Entry := Prod.snd

/-- The machine code of the listing of `sharedAdd`. -/
abbrev code : List Opcode := assemble (listing sharedAdd)

/-- The address of each label in the machine code. -/
abbrev addr (ℓ : EvmLabel) : Nat := labelOffset ℓ 0 (listing sharedAdd)

/-- The closed typed form of a listing from two words to one word. -/
abbrev typedOf (ps : List (Point evmTarget EvmLabel)) :
    Option (Bytecode evmTarget shapeOf [.word, .word] [.word] ⟨[], []⟩) :=
  Bytecode.closedOf (T := evmTarget) shapeOf [.word, .word] [.word] ps

/-- The listing of `sharedAdd` has a closed typed form. -/
theorem typed_isSome : (typedOf (listing sharedAdd)).isSome = true := by decide +kernel

/-- The closed typed form of the listing of `sharedAdd`. -/
def typed : Bytecode evmTarget shapeOf [.word, .word] [.word] ⟨[], []⟩ :=
  (typedOf (listing sharedAdd)).get typed_isSome

theorem typed_eq : typedOf (listing sharedAdd) = some typed :=
  (Option.some_get typed_isSome).symm

/-- The return of the shared code is a return point with the two labels after box `1`. -/
example : (listing sharedAdd).filterMap (fun p =>
    match p with
    | .ret o ℓs => some (o, ℓs.map Prod.fst)
    | .plain _ => none
    | .jump _ _ => none
    | .label _ => none) = [(.jump, [.after 1 0, .after 1 1])] := by decide +kernel

/-! ### 2. The run of the typed form -/

/-- The end of a response of a closed bytecode: a stop, or the state at the end of the code. -/
def endOf : Response EvmState EvmStop (⟨[], []⟩ : Intf EvmLabel) → EvmStop ⊕ EvmState
  | .inl e => .inl e
  | .inr (none, s) => .inr s
  | .inr (some ℓ, _) => nomatch ℓ.2

/-- The end of the run of the closed typed form of a listing from its start, with at most `n`
rounds of each link. -/
def runOf (ps : List (Point evmTarget EvmLabel)) (cd : CallData) (n : Nat) (s : EvmState) :
    Option (Option (EvmStop ⊕ EvmState)) :=
  (typedOf ps).map fun b =>
    (Bytecode.runner (fun ℓ => labelOffset ℓ 0 ps) (evmSemantics cd) n b (none, s)).map
      fun r => endOf r.1

/-- The output for a true condition. -/
abbrev product (b : Nat) : Nat := wrap256 (wrap256 (b + b) * b)

/-- The output for a false condition. -/
abbrev difference (b : Nat) : Nat := wrap256 (wrap256 (b + b) + wordMod - b)

section

variable (cd : CallData) (c b : Nat) (mh h : Heap Nat Nat) (mem : List Nat) (aw : Nat)
  (σ : Nat → Nat)

/-- A true condition: the first arm calls the shared code, and the return leaves to the label
after the bypass case `0`. -/
example : runOf (listing sharedAdd) cd 8 ([c + 1, b], (mh, h)) ≡
    some (some (.inr ([product b], (mh, h)))) := by
  kernel_rfl

/-- A false condition: the return leaves to the label after the bypass case `1`. -/
example : runOf (listing sharedAdd) cd 8 ([0, b], (mh, h)) ≡
    some (some (.inr ([difference b], (mh, h)))) := by
  kernel_rfl

/-! ### 3. The run of the machine -/

/-- The opcode number at the end of the machine code. -/
example : pcAfter addr (listing sharedAdd) = 37 ∧ code.length = 37 := by decide +kernel

/-- The machine reaches the end of the machine code from a true condition. -/
theorem reaches_product :
    AtPc cd code ⟨0, [c + 1, b], mem, aw, σ⟩ (pcAfter addr (listing sharedAdd))
      ([product b], (Heap.total (fun i => memRead mem i), Heap.total σ)) := by
  kernel_exact listing_adequate (cd := cd) (aw := aw) typed_eq (by decide +kernel) (by decide +kernel)
    ([c + 1, b], (Heap.total (fun i => memRead mem i), Heap.total σ))
    (fun _ => rfl) (Heap.total_total σ) (show (2 : Nat) ≤ 1024 by decide) 8

/-- The machine reaches the end of the machine code from a false condition. -/
theorem reaches_difference :
    AtPc cd code ⟨0, [0, b], mem, aw, σ⟩ (pcAfter addr (listing sharedAdd))
      ([difference b], (Heap.total (fun i => memRead mem i), Heap.total σ)) := by
  kernel_exact listing_adequate (cd := cd) (aw := aw) typed_eq (by decide +kernel) (by decide +kernel)
    ([0, b], (Heap.total (fun i => memRead mem i), Heap.total σ))
    (fun _ => rfl) (Heap.total_total σ) (show (2 : Nat) ≤ 1024 by decide) 8

/-- The run of the machine with a true condition: the stack at the end has the product, and the
storage is the storage of the start. -/
theorem goes_product :
    ∃ mem' aw', Machine.Goes cd code ⟨0, [c + 1, b], mem, aw, σ⟩
      ⟨37, [product b], mem', aw', σ⟩ := by
  obtain ⟨mem', aw', σ', _, hT, hg, _⟩ := reaches_product cd c b mem aw σ
  rw [hT.unique (Heap.total_total σ)] at hg
  exact ⟨mem', aw', hg⟩

/-- The run of the machine with a false condition: the stack at the end has the difference. -/
theorem goes_difference :
    ∃ mem' aw', Machine.Goes cd code ⟨0, [0, b], mem, aw, σ⟩
      ⟨37, [difference b], mem', aw', σ⟩ := by
  obtain ⟨mem', aw', σ', _, hT, hg, _⟩ := reaches_difference cd b mem aw σ
  rw [hT.unique (Heap.total_total σ)] at hg
  exact ⟨mem', aw', hg⟩

/-! ### 4. Negative check -/

/-- The code point with a plain instruction for a return point. -/
def plainReturn : Point evmTarget EvmLabel → Point evmTarget EvmLabel
  | .ret o _ => .plain o
  | .plain o => .plain o
  | .jump j ℓ => .jump j ℓ
  | .label ℓ => .label ℓ

/-- The listing with a plain `JUMP` for the return has the same machine code. -/
example : assemble ((listing sharedAdd).map plainReturn) = code := by decide +kernel

/-- The listing with a plain `JUMP` for the return has a closed typed form, and the `JUMP` has
no step in the structural semantics. -/
example : runOf ((listing sharedAdd).map plainReturn) cd 8 ([c + 1, b], (mh, h)) ≡
    some (some (.inl (.inl .fault))) := by
  kernel_rfl

end

end Sonatina.Checks.EvmLowerStructural

/-! ### 5. Axiom audit -/

/-- info: 'Sonatina.EvmLower.returnCode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.returnCode

/-- info: 'Sonatina.EvmLower.afterLabels' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmLower.afterLabels

/-- info: 'Sonatina.Entry.returnOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.returnOn

/-- info: 'Sonatina.Bytecode.closedOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.closedOf

/-- info: 'Sonatina.listing_adequate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.listing_adequate

/-- info: 'Sonatina.Checks.EvmLowerStructural.typed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerStructural.typed

/-- info: 'Sonatina.Checks.EvmLowerStructural.runOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmLowerStructural.runOf
