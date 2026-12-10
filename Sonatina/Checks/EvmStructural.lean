import Sonatina.EvmStructuralSound
import Sonatina.KernelCompare

/-!
# Checks of the structural semantics of the EVM on a shared code with a return point

Two calls of a shared code that adds one to the word below the address, and the store of the
result at the key `0`. A call pushes the address of the label after it and jumps to the shared
code, and the shared code returns with one `JUMP` to the address on the stack. The return is a
return point with a reference to each of the two labels after a call.

1. The typed form of the listing is closed, the machine code has one `JUMP` for the return, and
   the addresses of the labels.
2. The run of the typed form in the structural semantics from an arbitrary word, memory, and
   storage, and the run of the machine with a program counter on the machine code: the same
   end.
3. The verified bytecode of the fifteen code points, at the compositions that the decision
   finds. The condition of the shared code has the address of the label after the call, and
   the return leaves to the label of this address.
4. The evidence of the condition of the end at the run that the search finds is the
   reflexivity.
5. The run of the machine on the machine code ends with the result: the instance of
   `closed_adequate`. The target of each reference is from `Bytecode.references_closed`.
6. Negative checks: a return with no reference to the label after the first call, a `JUMP`
   with no reference, a return with a reference to a label of another stack shape (no type),
   a return with a reference to a label with no binder, a heap with no key `0`, a condition
   that a step does not give, and a reference at an address with a variable.
7. Axiom audit.

The kernel compares the two sides of each identity. A check of a run gives its term to the
kernel with `kernel_rfl` or `kernel_exact`, and the elaborator does not run the search. A check
where the elaborator compares two terms has `smartUnfolding false`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.EvmStructural

open Prelude
open scoped Prelude

/-! ### The listing -/

abbrev shapeOf : EvmLabel → List Entry := Prod.snd

/-- The label after the call `m`: one word. -/
def after (m : Nat) : EvmLabel := (.after 0 m, [.word])

/-- The label of the shared code: the address of a label of one word, above one word. -/
def shared : EvmLabel := (.shared 0, [.ret 1, .word])

def swap1 : Opcode := .swap ⟨0, by decide⟩

def push1 (v : Nat) : Opcode := .push ⟨0, by decide⟩ v

/-- The listing with a code point `ret` at the return of the shared code. -/
def listingWith (ret : Point evmTarget EvmLabel) : List (Point evmTarget EvmLabel) :=
  [ .jump .pushLabel (after 0),
    .jump .goto shared,
    .label (after 0),
    .jump .pushLabel (after 1),
    .jump .goto shared,
    .label shared,
    .plain swap1,
    .plain (push1 1),
    .plain .add,
    .plain swap1,
    ret,
    .label (after 1),
    .plain .push0,
    .plain .sstore,
    .plain .stop ]

/-- The listing: the return has a reference to each label after a call. -/
def listing : List (Point evmTarget EvmLabel) :=
  listingWith (.ret .jump [after 0, after 1])

/-- The machine code. -/
def code : List Opcode := assemble listing

/-- The address of each label in the machine code. -/
def addr (ℓ : EvmLabel) : Nat := labelOffset ℓ 0 listing

/-! ### 1. The typed form, the machine code, and the addresses -/

/-- The typed form of the listing. -/
def typed : Option ((K : Intf EvmLabel) × Bytecode evmTarget shapeOf [.word] [] K) :=
  Bytecode.ofListing (T := evmTarget) shapeOf [.word] [] listing

set_option smartUnfolding false in
/-- The typed form is closed: each reference of the return has its binder. -/
example : typed.map (fun r => r.1) ≡ some ⟨[], []⟩ := .refl

/-- The machine code: the return is one `JUMP`. -/
example : code =
    [pushAddress 7, pushAddress 15, .jump, .jumpdest, pushAddress 22, pushAddress 15, .jump,
      .jumpdest, swap1, push1 1, .add, swap1, .jump, .jumpdest, .push0, .sstore, .stop] := by
  decide

example : addr (after 0) = 7 ∧ addr (after 1) = 22 ∧ addr shared = 15 := by decide

/-! ### 2. The run of the typed form and the run of the machine -/

/-- The stop of a response. -/
def stopOf {K : Intf EvmLabel} : Response EvmState EvmStop K → Option EvmStop
  | .inl e => some e
  | .inr _ => none

/-- The stop of the run of the typed form of a listing from its start, with at most `n` rounds
of each link. -/
def runOf (ps : List (Point evmTarget EvmLabel)) (cd : CallData) (n : Nat) (s : EvmState) :
    Option (Option EvmStop) :=
  match Bytecode.ofListing (T := evmTarget) shapeOf [.word] [] ps with
  | none => none
  | some b =>
    (Bytecode.runner addr (evmSemantics cd) n b.2 (none, s)).map fun r => stopOf r.1

/-- The word after one call of the shared code. -/
abbrev inc (x : Nat) : Nat := wrap256 (1 + x)

/-- The end of the two calls on the machine: no returned word, and the storage with the result
at the key `0`. -/
abbrev result (x : Nat) (σ : Nat → Nat) : Option (List Nat × (Nat → Nat)) :=
  some ([], fun j => if j = 0 then inc (inc x) else σ j)

/-- The heap at the end of the two calls. -/
abbrev resultHeap (x : Nat) (σ : Nat → Nat) : Heap Nat Nat :=
  PMap.set (Heap.total σ) 0 (inc (inc x))

section

variable (cd : CallData) (x : Nat) (mh : Heap Nat Nat) (mem : List Nat) (aw : Nat) (σ : Nat → Nat)

/-- The run of the typed form: each call returns to the label after it. -/
example : runOf listing cd 8 ([x], (mh, Heap.total σ)) ≡
    some (some (.inr ([], (mh, resultHeap x σ)))) := by
  kernel_rfl

/-- The run of the machine on the machine code has the same end. -/
example : (Machine.run cd code 30 ⟨0, [x], mem, aw, σ⟩).map (fun p => p.2) = some (result x σ) := by
  kernel_rfl

end

/-! ### 3. The verified bytecode -/

/-- The codes of the conditions: a stack with a heap, and a stack for each of the two calls. -/
inductive Assn where
  | state (st : List Nat) (h : Heap Nat Nat)
  | call (f : Bool → List Nat)

/-- The label after a call. -/
def afterOf : Bool → EvmLabel
  | false => after 0
  | true => after 1

section

variable (cd : CallData) (x : Nat) (mh : Heap Nat Nat) (σ : Nat → Nat)

/-- The argument of a call. -/
def arg : Bool → Nat
  | false => x
  | true => inc x

def holds : Assn → EvmState → Type
  | .state st h, s => s ≡ (st, (mh, h))
  | .call f, s => (m : Bool) × (s ≡ (f m, (mh, Heap.total σ)))

/-- A stack with the heap of the start. -/
abbrev stack (st : List Nat) : Assn := .state st (Heap.total σ)

/-- The end: no word, and the heap with the result at the key `0`. -/
abbrev stored : Assn := .state [] (resultHeap x σ)

/-- The condition of the shared code: the address of the label after the call, over the
argument of the call. -/
def atShared : Assn := .call fun m => [addr (afterOf m), arg x m]

/-- The condition of each label. -/
def specOf (ℓ : EvmLabel) : Assn :=
  if ℓ = shared then atShared x
  else if ℓ = after 0 then stack σ [inc x]
  else if ℓ = after 1 then stack σ [inc (inc x)]
  else stack σ []

/-- The end of the run has no word and the heap of the result. No run has a revert, and no run
has a state with no step. -/
def StopC : EvmStop → Type
  | .inr z => z ≡ ([], (mh, resultHeap x σ))
  | .inl _ => Empty

/-- The verified code points of the example. -/
abbrev VP : List Entry × Assn → List Entry × Assn → Intf EvmLabel → Type :=
  VerifiedPoint shapeOf addr (evmSemantics cd) (holds mh σ) (specOf x σ) (StopC x mh σ)

variable {cd x mh σ}

/-- A condition of each state with a stack and a heap, from the condition of this state. -/
def ofState {st : List Nat} {h : Heap Nat Nat} {M : EvmState → Type} (v : M (st, (mh, h))) :
    (s : EvmState) → holds mh σ (.state st h) s → M s :=
  fun _ e => Identity.transport M e.symm v

/-- A condition of each state with the stack of a call, from the condition at each call. -/
def ofCall {f : Bool → List Nat} {M : EvmState → Type}
    (v : (m : Bool) → M (f m, (mh, Heap.total σ))) :
    (s : EvmState) → holds mh σ (.call f) s → M s :=
  fun _ e => Identity.transport M e.2.symm (v e.1)

/-- The two calls. -/
def byCall {M : Bool → Type} (first : M false) (second : M true) : (m : Bool) → M m
  | false => first
  | true => second

variable (cd x mh σ)

/-- The verified point of an instruction with no label. -/
def vPlain (ψ₁ ψ₂ : List Entry) (P Q : Assn) (o : Opcode)
    (h : evmTarget.PlainTyped o ψ₁ ψ₂)
    (v : (s : EvmState) → holds mh σ P s →
      VerifiedPoint.PlainPost (holds mh σ) (StopC x mh σ) (evmSemantics cd).stuck Q
        ((evmSemantics cd).plain o s)) :
    VP cd x mh σ (ψ₁, P) (ψ₂, Q) ⟨[], []⟩ :=
  VerifiedPoint.plain (T := evmTarget) (stackOf := shapeOf) (addr := addr) (sem := evmSemantics cd)
    (holds := holds mh σ) (specOf := specOf x σ) (Stop := StopC x mh σ) o h v

/-- The verified point of an instruction with a reference. -/
def vJump (ψ₁ ψ₂ : List Entry) (P Q : Assn) (j : EvmJump) (ℓ : EvmLabel)
    (h : evmTarget.JumpTyped j (shapeOf ℓ) ψ₁ ψ₂)
    (v : (s : EvmState) → holds mh σ P s →
      VerifiedPoint.JumpPost (holds mh σ) (specOf x σ) (StopC x mh σ) Q ℓ
        ((evmSemantics cd).jump j (addr ℓ) s)) :
    VP cd x mh σ (ψ₁, P) (ψ₂, Q) ⟨[], [ℓ]⟩ :=
  VerifiedPoint.jump (T := evmTarget) (stackOf := shapeOf) (addr := addr) (sem := evmSemantics cd)
    (holds := holds mh σ) (specOf := specOf x σ) (Stop := StopC x mh σ) j ℓ h
    (Import.imports .refl) v

/-- The verified point of a binder. -/
def vLabel (P Q : Assn) (ℓ : EvmLabel)
    (fall : (s : EvmState) → holds mh σ P s → holds mh σ Q s)
    (enter : (s : EvmState) → holds mh σ (specOf x σ ℓ) s → holds mh σ Q s) :
    VP cd x mh σ (shapeOf ℓ, P) (shapeOf ℓ, Q) ⟨[ℓ], []⟩ :=
  VerifiedPoint.label (T := evmTarget) (stackOf := shapeOf) (addr := addr) (sem := evmSemantics cd)
    (holds := holds mh σ) (specOf := specOf x σ) (Stop := StopC x mh σ) ℓ
    (Export.exports .refl) fall enter

/-- The verified point of a return to the label of one of the references `ℓs`. -/
def vRet (ψ₁ ψ₂ : List Entry) (P Q : Assn) (o : Opcode) (ℓs : List EvmLabel)
    (h : evmTarget.RetTyped o (ℓs.map shapeOf) ψ₁ ψ₂)
    (v : (s : EvmState) → holds mh σ P s →
      Fragment.Post (holds mh σ) (specOf x σ) (StopC x mh σ) Q (K := ⟨[], ℓs⟩)
        (plainResponse addr (evmSemantics cd) ℓs .refl ((evmSemantics cd).plain o s))) :
    VP cd x mh σ (ψ₁, P) (ψ₂, Q) ⟨[], ℓs⟩ :=
  VerifiedPoint.ret (T := evmTarget) (stackOf := shapeOf) (addr := addr) (sem := evmSemantics cd)
    (holds := holds mh σ) (specOf := specOf x σ) (Stop := StopC x mh σ) o ℓs h
    (Import.imports .refl) v

/-- The verified code points of the listing. The condition of the shared code has the address
of the label after the call, and the return leaves to the label of this address. -/
def points : Unlinked (VP cd x mh σ) ([.word], stack σ [x]) ([], stored x σ) :=
  .cons (vJump cd x mh σ [.word] [.ret 1, .word] (stack σ [x]) (stack σ [addr (after 0), x])
      .pushLabel (after 0) rfl (ofState Identity.refl)) <|
  .cons (vJump cd x mh σ [.ret 1, .word] [.word] (stack σ [addr (after 0), x])
      (stack σ [inc x]) .goto shared trivial (ofState (Sigma.mk false Identity.refl))) <|
  .cons (vLabel cd x mh σ (stack σ [inc x]) (stack σ [inc x]) (after 0)
      (fun _ h => h) (fun _ h => h)) <|
  .cons (vJump cd x mh σ [.word] [.ret 1, .word] (stack σ [inc x])
      (stack σ [addr (after 1), inc x]) .pushLabel (after 1) rfl (ofState Identity.refl)) <|
  .cons (vJump cd x mh σ [.ret 1, .word] [.ret 1, .word] (stack σ [addr (after 1), inc x])
      (atShared x) .goto shared trivial (ofState (Sigma.mk true Identity.refl))) <|
  .cons (vLabel cd x mh σ (atShared x) (atShared x) shared (fun _ h => h) (fun _ h => h)) <|
  .cons (vPlain cd x mh σ [.ret 1, .word] [.word, .ret 1] (atShared x)
      (.call fun m => [arg x m, addr (afterOf m)]) swap1 rfl
      (ofCall fun m => Sigma.mk m Identity.refl)) <|
  .cons (vPlain cd x mh σ [.word, .ret 1] [.word, .word, .ret 1]
      (.call fun m => [arg x m, addr (afterOf m)])
      (.call fun m => [1, arg x m, addr (afterOf m)]) (push1 1) rfl
      (ofCall fun m => Sigma.mk m Identity.refl)) <|
  .cons (vPlain cd x mh σ [.word, .word, .ret 1] [.word, .ret 1]
      (.call fun m => [1, arg x m, addr (afterOf m)])
      (.call fun m => [inc (arg x m), addr (afterOf m)]) .add rfl
      (ofCall fun m => Sigma.mk m Identity.refl)) <|
  .cons (vPlain cd x mh σ [.word, .ret 1] [.ret 1, .word]
      (.call fun m => [inc (arg x m), addr (afterOf m)])
      (.call fun m => [addr (afterOf m), inc (arg x m)]) swap1 rfl
      (ofCall fun m => Sigma.mk m Identity.refl)) <|
  .cons (vRet cd x mh σ [.ret 1, .word] [.word]
      (.call fun m => [addr (afterOf m), inc (arg x m)]) (stack σ [inc (inc x)])
      .jump [after 0, after 1] trivial (ofCall (byCall Identity.refl Identity.refl))) <|
  .cons (vLabel cd x mh σ (stack σ [inc (inc x)]) (stack σ [inc (inc x)]) (after 1)
      (fun _ h => h) (fun _ h => h)) <|
  .cons (vPlain cd x mh σ [.word] [.word, .word] (stack σ [inc (inc x)])
      (stack σ [0, inc (inc x)]) .push0 rfl (ofState Identity.refl)) <|
  .cons (vPlain cd x mh σ [.word, .word] [] (stack σ [0, inc (inc x)]) (stored x σ)
      .sstore rfl (ofState Identity.refl)) <|
  .cons (vPlain cd x mh σ [] [] (stored x σ) (stored x σ) .stop trivial
      (ofState Identity.refl)) <|
  .nil

/-- The interfaces of the code points of the listing. -/
def intfs : List (Intf EvmLabel) := listing.map Point.intf

/-- The compositions of the interfaces, from the decision. -/
def links : (K : Intf EvmLabel) × Links intfs K := (Links.find [] intfs).get rfl

/-- The verified bytecode: the chain of the verified code points at the compositions of their
interfaces. -/
def verified : VerifiedBytecode shapeOf addr (evmSemantics cd) (holds mh σ) (specOf x σ)
    (StopC x mh σ) ([.word], stack σ [x]) ([], stored x σ) links.1 :=
  (points cd x mh σ).chain links.2

/-- The verified bytecode is closed. -/
example : links.1 ≡ ⟨[], []⟩ := .refl

/-- The listing of the code points of the verified bytecode is the listing. -/
example : (VerifiedBytecode.plain (verified cd x mh σ)).listing = listing := rfl

/-! ### 4. The evidence at the run that the search finds -/

/-- The evidence of the condition of the end, at the run that the search finds. -/
def evidence : (([] : List Nat), (mh, resultHeap x σ)) ≡ ([], (mh, resultHeap x σ)) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (verified cd x mh σ))
    (VerifiedBytecode.runner 8 (verified cd x mh σ)) (none, ([x], (mh, Heap.total σ)))
    Identity.refl

/-- The evidence is the reflexivity: the run of the chain of fifteen code points has fifteen
links, one in the other. -/
example : evidence cd x mh σ ≡ .refl := by kernel_rfl

/-! ### 5. The run of the machine on the machine code -/

/-- The code points of the verified bytecode are placed in the machine code. -/
theorem placed : Placed addr code [] (VerifiedBytecode.plain (verified cd x mh σ)).listing :=
  placed_listing listing (by decide) (by decide)

/-- The run of the machine on the machine code of the verified bytecode ends with the result.
The run that the search finds in the structural semantics is a run of the machine. -/
theorem ends (mem : List Nat) (aw : Nat) :
    ∃ g, Machine.Ends cd code ⟨0, [x], mem, aw, σ⟩ g (result x σ) := by
  have h : StopOk cd code ⟨0, [x], mem, aw, σ⟩
      (.inr ([], (Heap.total (fun i => memRead mem i), resultHeap x σ))) := by
    kernel_exact runner_adequate (cd := cd) (aw := aw)
      (VerifiedBytecode.plain (verified cd x (Heap.total (fun i => memRead mem i)) σ)) rfl
      (placed cd x (Heap.total (fun i => memRead mem i)) σ)
      ([x], (Heap.total (fun i => memRead mem i), Heap.total σ))
      (fun _ => rfl) (Heap.total_total σ)
      (show (1 : Nat) ≤ 1024 by decide) 8
  exact h.ends ((Heap.total_total σ).set 0 (inc (inc x)))

/-! ### 6. Negative checks -/

/-- A return with no reference to the label after the first call: the first return has no
step. -/
example : runOf (listingWith (.ret .jump [after 1])) cd 8 ([x], (mh, Heap.total σ)) ≡
    some (some (.inl .fault)) := by
  kernel_rfl

/-- A `JUMP` with no reference: the typed form is closed, and the `JUMP` has no step. -/
example : runOf (listingWith (.plain .jump)) cd 8 ([x], (mh, Heap.total σ)) ≡
    some (some (.inl .fault)) := by
  kernel_rfl

/-- The type of the return: the shape below the address is one word, and the label after each
call has the shape of one word. -/
example : evmTarget.RetTyped .jump ([after 0, after 1].map shapeOf) [.ret 1, .word] [.word] :=
  trivial

/-- A return with a reference to a label of another stack shape has no type: the shape of the
label of the shared code is an address above one word. -/
example : ¬ evmTarget.RetTyped .jump ([after 0, shared].map shapeOf) [.ret 1, .word] [.word] :=
  id

set_option smartUnfolding false in
/-- The listing with this return has no typed form. -/
example : (Bytecode.ofListing (T := evmTarget) shapeOf [.word] []
    (listingWith (.ret .jump [after 0, shared]))).map (fun r => r.1) ≡ none := .refl

/-- A return with no reference has no type on the stack shape of the return: it has no label
to leave to. -/
example : ¬ evmTarget.RetTyped .jump [] [.ret 1, .word] [.word] := id

/-- A return with no reference has no type on any stack shape. -/
example (ψ₁ ψ₂ : List Entry) : ¬ evmTarget.RetTyped .jump [] ψ₁ ψ₂ := id

set_option smartUnfolding false in
/-- The listing with a return with no reference has no typed form. -/
example : (Bytecode.ofListing (T := evmTarget) shapeOf [.word] []
    (listingWith (.ret .jump []))).map (fun r => r.1) ≡ none := .refl

/-- An opcode other than `JUMP` is no return point. -/
example : ¬ evmTarget.RetTyped .stop ([after 0].map shapeOf) [.ret 1, .word] [.word] := id

set_option smartUnfolding false in
/-- A return with a reference to a label with no binder: the typed form is not closed. -/
example : (Bytecode.ofListing (T := evmTarget) shapeOf [.word] []
    (listingWith (.ret .jump [after 0, after 1, after 2]))).map (fun r => r.1) ≡
      some ⟨[], [after 2]⟩ := .refl

/-- A heap with no key `0`: the `SSTORE` has no step. -/
example : runOf listing cd 8 ([x], (mh, (PRSA.unit : Heap Nat Nat))) ≡
    some (some (.inl .fault)) := by
  kernel_rfl

/-- The push of the address of the first label does not give the address of the second. -/
example : True := by
  fail_if_success
    have : VP cd x mh σ ([.word], stack σ [x]) ([.ret 1, .word], stack σ [addr (after 1), x])
        ⟨[], [after 0]⟩ :=
      vJump cd x mh σ [.word] [.ret 1, .word] (stack σ [x]) (stack σ [addr (after 1), x])
        .pushLabel (after 0) rfl (ofState Identity.refl)
  trivial

/-- The return has no verification with the first reference only: the second call leaves to an
address with no reference, a state with no step. -/
example : True := by
  fail_if_success
    have : VP cd x mh σ ([.ret 1, .word], .call fun m => [addr (afterOf m), inc (arg x m)])
        ([.word], stack σ [inc (inc x)]) ⟨[], [after 0]⟩ :=
      vRet cd x mh σ [.ret 1, .word] [.word]
        (.call fun m => [addr (afterOf m), inc (arg x m)]) (stack σ [inc (inc x)])
        .jump [after 0] trivial (ofCall (byCall Identity.refl Identity.refl))
  trivial

end

/-! ### 6b. Constructive memory cell operations -/

section MemCellsChecks

private def memStored (v : Nat) :
    MemCells 0 [0, v, 0] (PMap.set (MemCells.ofZeroTotal 3).left 1 v) :=
  MemCells.store [0, 0, 0] 1 v (by decide) (MemCells.ofZeroTotal 3).px

set_option smartUnfolding false in
example (v : Nat) : MemCells.readSlice [0, v, 0] (memStored v) ≡ .refl := by
  kernel_rfl

set_option smartUnfolding false in
example (v : Nat) :
    (MemCells.load [0, v, 0] 1 (Nat.lt_succ_of_lt (Nat.lt_succ_self 1)) (memStored v)).1 ≡ .refl := by
  kernel_rfl

end MemCellsChecks

/-- A call after a shared code: the push of the label after the call, the jump, and the binder
of the label. -/
def callSite : List (Point evmTarget EvmLabel) :=
  [ .jump .pushLabel (after 0),
    .jump .goto shared,
    .label (after 0),
    .plain .pop,
    .plain .stop ]

set_option smartUnfolding false in
/-- The interface of the call has no export: the label after the call is not in the interface
of the code that has its only reference. -/
example : (Bytecode.ofListing (T := evmTarget) shapeOf [.word] [] callSite).map (fun r => r.1) ≡
    some ⟨[], [shared]⟩ := .refl

set_option smartUnfolding false in
/-- The reference at a closed address: the decision of the equality of the two addresses
computes. -/
example : firstAt addr (addr (after 1)) [after 0, after 1] ≡ some ⟨after 1, .there .here⟩ :=
  .refl

/-- The reference at an address with a variable: the decision of the equality of the address
with itself does not compute. -/
example : True := by
  fail_if_success
    have : (a : EvmLabel → Nat) → (ℓ : EvmLabel) → firstAt a (a ℓ) [ℓ] ≡ some ⟨ℓ, .here⟩ :=
      fun _ _ => .refl
  trivial

end Sonatina.Checks.EvmStructural

/-! ### 7. Axiom audit -/

/-- info: 'Sonatina.evmSemantics' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmSemantics

/-- info: 'Sonatina.evmSemanticsLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmSemanticsLocal

/-- info: 'Sonatina.Bytecode.ofListing' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.ofListing

/-- info: 'Sonatina.SoundP.up' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.SoundP.up

/-- info: 'Sonatina.Bytecode.references_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Bytecode.references_closed

/-- info: 'Sonatina.Placed.binder_target' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Sonatina.Placed.binder_target

/-- info: 'Sonatina.chain_adequate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.chain_adequate

/-- info: 'Sonatina.closed_adequate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.closed_adequate

/-- info: 'Sonatina.Checks.EvmStructural.typed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStructural.typed

/-- info: 'Sonatina.Checks.EvmStructural.runOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStructural.runOf

/-- info: 'Sonatina.Checks.EvmStructural.verified' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStructural.verified

/-- info: 'Sonatina.Checks.EvmStructural.evidence' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStructural.evidence

/-- info: 'Sonatina.Checks.EvmStructural.ends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Sonatina.Checks.EvmStructural.ends

/-- info: 'Sonatina.Target.RetTyped' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Target.RetTyped

/-- info: 'Sonatina.Entry.returnOn' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Entry.returnOn

/-- info: 'Sonatina.evmRetPost' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.evmRetPost

/-- info: 'Sonatina.VerifiedPoint.ret' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedPoint.ret

/-- info: 'Sonatina.Heap.total' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.total

/-- info: 'Sonatina.prodPRSA' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.prodPRSA

/-- info: 'Sonatina.starResp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.starResp

/-- info: 'Sonatina.EvmState.mloadStepOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmState.mloadStepOk

/-- info: 'Sonatina.EvmState.mstoreStepOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EvmState.mstoreStepOk

/-- info: 'Sonatina.MemCells' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MemCells

/-- info: 'Sonatina.MemCells.load' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MemCells.load

/-- info: 'Sonatina.MemCells.store' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MemCells.store

/-- info: 'Sonatina.MemCells.readSlice' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MemCells.readSlice

/-- info: 'Sonatina.MemCells.split' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MemCells.split

/-- info: 'Sonatina.MemCells.join' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MemCells.join

/-- info: 'Sonatina.MemCells.ofZeroTotal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.MemCells.ofZeroTotal
