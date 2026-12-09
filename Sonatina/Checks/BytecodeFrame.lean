import Sonatina.BytecodeFrame
import Sonatina.HeapMachine
import Sonatina.KernelCompare

/-!
# Checks of the frame rule of verified bytecode

A loop takes the cell of the key `5` of a heap down to zero: the binder of its head, the read
of the cell, the decrement, the write of the cell, a jump to the head when the word is not
zero, and the end of the run. The state is a stack and a heap, and the end of a run has the
stack and the heap.

1. The steps are local at each frame of the heap: the calls of the heap by the locality of its
   machine, and each step of the stack has no use of the heap.
2. The verified loop on a heap with the key `5` only, and the evidence of the end at the run
   from the cell with `2`.
3. The frame rule at a frame: the same code points, with the frame at each condition. The run
   is on a heap with the keys `5` and `7`, at an arbitrary word of the key `7`. The checks
   eliminate the part of the last heap, its composition with the frame, and the evidence of
   the conditions.
4. The frame rule with a predicate: the same code points, at each frame with the predicate.
   The end of each run from `5 ↦ n + 1` with a frame of a predicate `F` has `5 ↦ 0` with a
   frame of `F`, at each `n` and each `F`. The run on the heap with the keys `5` and `7` has
   the evidence of the predicate that it had at the start.
5. Negative checks: a frame with the key of the loop does not compose with the part, the run
   on the frame alone is a state with no step, and a read of a key with no condition has no
   verification.
6. Axiom audit.

The kernel compares the two sides of each identity. A check of a run gives its term to the
kernel with `kernel_rfl` or `kernel_exact`, and the elaborator does not run the search. The
composition of the part of a last heap with the frame is a function to `PRSA.Join`, a case
analysis of the cells of the part, so the evidence of a run goes whole to a function with an
identity as its result (`keptOf`, `Heap.starCell`).
-/

set_option autoImplicit false

namespace Sonatina.Checks.BytecodeFrame

open Prelude Prelude.Container
open scoped Prelude

/-! ### A target with a heap -/

inductive Op where
  /-- The value of the cell of a key, on the stack. -/
  | fetch (k : Nat)
  /-- The word at the top minus one. -/
  | dec
  /-- The word at the top in the cell of a key. The stack keeps the word. -/
  | keep (k : Nat)
  /-- The end of the run. -/
  | halt

inductive Jmp where
  /-- A jump when the word at the top is not zero. The word goes away. -/
  | ifnz

def target : Target where
  Entry := Unit
  Plain := Op
  Jump := Jmp
  Out := Unit
  plainPost := fun _ ψ => some (some ψ)
  jumpPost := fun _ _ ψ => some (some ψ)
  retPost := fun _ _ _ => none
  plainSize := fun _ => 1
  jumpSize := fun _ => 1
  labelSize := 1
  plainOut := fun _ => [()]
  jumpOut := fun _ _ => [()]
  labelOut := [()]

abbrev H : Type := Heap Nat Nat

/-- The state: a stack and a heap. -/
abbrev St : Type := List Nat × H

/-- The stops: a state with no step, or the end of a run with the stack and the heap. -/
abbrev End : Type := Unit ⊕ (List Nat × H)

/-- A step on the stack: a state with no step, the end of the run, or a next stack with a
value. -/
abbrev Pure (B : Type) : Type := Unit ⊕ (List Nat ⊕ (B × List Nat))

/-- The read of a key: a call of the heap. -/
def fetchStep (k : Nat) (x : List Nat) (p : H) : End ⊕ (Option Nat × St) :=
  afterCall (fun _ : Unit => ()) (fun v : Nat => (.inr (.inr (none, v :: x)) : Pure (Option Nat)))
    (Heap.machine (.load k, p))

def decStep : List Nat → Pure (Option Nat)
  | [] => .inl ()
  | v :: t => .inr (.inr (none, (v - 1) :: t))

/-- The write of a key: a call of the heap. -/
def keepStep (k : Nat) : List Nat → H → End ⊕ (Option Nat × St)
  | [], _ => .inl (.inl ())
  | v :: t, p =>
    afterCall (fun _ : Unit => ())
      (fun _ : PUnit => (.inr (.inr (none, v :: t)) : Pure (Option Nat)))
      (Heap.machine (.store k v, p))

def nonzero : Nat → Bool
  | 0 => false
  | _ + 1 => true

def ifnzStep : List Nat → Pure Bool
  | [] => .inl ()
  | v :: t => .inr (.inr (nonzero v, t))

/-- The steps: a call of the heap at a key that the heap does not own is a state with no step,
and an instruction on an empty stack is a state with no step. -/
def sem : target.Semantics St End where
  plain
    | .fetch k, s => fetchStep k s.1 s.2
    | .dec, s => keepResource s.2 (decStep s.1)
    | .keep k, s => keepStep k s.1 s.2
    | .halt, s => keepResource s.2 (.inr (.inl s.1))
  jump := fun _ _ s => keepResource s.2 (ifnzStep s.1)
  stuck := .inl ()

/-! ### 1. Locality -/

/-- A state with no step on a part of the heap has no condition on the whole heap. -/
abbrev Fault : Unit → Type := fun _ => Unit

section Local

variable {s₂ r₁ r : H} (σ : PRSA.Sep r₁ s₂ r)

def fetchLocal (k : Nat) (x : List Nat) :
    LocalAt Fault s₂ (splitResource (fetchStep k x r₁)) (splitResource (fetchStep k x r)) :=
  afterCallLocal (Bad' := fun _ : Unit => Unit) (stop := fun _ : Unit => ()) (fun _ b => b)
    (fun v : Nat => (.inr (.inr (none, v :: x)) : Pure (Option Nat))) _ _
    (Heap.machineLocal σ (.load k))

def keepLocal (k : Nat) : (x : List Nat) →
    LocalAt Fault s₂ (splitResource (keepStep k x r₁)) (splitResource (keepStep k x r))
  | [] => .inr .refl
  | v :: t =>
    afterCallLocal (Bad' := fun _ : Unit => Unit) (stop := fun _ : Unit => ()) (fun _ b => b)
      (fun _ : PUnit => (.inr (.inr (none, v :: t)) : Pure (Option Nat))) _ _
      (Heap.machineLocal σ (.store k v))

end Local

/-- The steps are local at each frame. -/
def semLocal (s₂ : H) : sem.Local Fault s₂ where
  plain σ p x :=
    match p with
    | .fetch k => fetchLocal σ k x
    | .dec => keepResourceLocal σ (decStep x)
    | .keep k => keepLocal σ k x
    | .halt => keepResourceLocal σ (.inr (.inl x))
  jump σ _ _ x := keepResourceLocal σ (ifnzStep x)
  stuck := ⟨(), .refl⟩

/-! ### 2. The verified loop -/

inductive Lbl where
  | head
  deriving DecidableEq

/-- The codes of the conditions: the head of the loop, the points after the read, the
decrement, and the write, and the end. -/
inductive Assn where
  | inv
  | loaded
  | lower
  | stored
  | done

def holds : Assn → St → Type
  | .inv, s => (n : Nat) × (s.1 ≡ []) × Heap.PointsTo 5 (n + 1) s.2
  | .loaded, s => (n : Nat) × (s.1 ≡ [n + 1]) × Heap.PointsTo 5 (n + 1) s.2
  | .lower, s => (n : Nat) × (s.1 ≡ [n]) × Heap.PointsTo 5 (n + 1) s.2
  | .stored, s => (n : Nat) × (s.1 ≡ [n]) × Heap.PointsTo 5 n s.2
  | .done, s => (s.1 ≡ []) × Heap.PointsTo 5 0 s.2

abbrev specOf : Lbl → Assn := fun _ => .inv

/-- The end of a run has no word and the cell with zero. No run has a state with no step. -/
def Stop : End → Type
  | .inl _ => Empty
  | .inr z => (z.1 ≡ []) × Heap.PointsTo 5 0 z.2

abbrev shape : Lbl → List target.Entry := fun _ => []

abbrev addr : Lbl → Nat := fun _ => 0

theorem plainTyped (o : Op) : target.PlainTyped o [] [] := rfl

theorem jumpTyped (ℓ : Lbl) : target.JumpTyped Jmp.ifnz (shape ℓ) [] [] := rfl

/-- A condition of a state, from the condition at its stack. -/
def atStack {st : List Nat} {M : St → Type} (s : St) (e : s.1 ≡ st) (v : M (st, s.2)) : M s :=
  Identity.transport (fun x => M (x, s.2)) e.symm v

abbrev PlainOk (Q : Assn) (o : Op) (s : St) : Type :=
  VerifiedPoint.PlainPost holds Stop sem.stuck Q (sem.plain o s)

def fetchOk (s : St) (h : holds .inv s) : PlainOk .loaded (.fetch 5) s :=
  atStack (M := PlainOk .loaded (.fetch 5)) s h.2.1
    (afterCallOk (stop := fun _ : Unit => ())
      (next := fun v : Nat => (.inr (.inr (none, [v])) : Pure (Option Nat)))
      (Q := Heap.LoadPost 5 (h.1 + 1))
      (M := VerifiedPoint.PlainPost holds Stop sem.stuck .loaded)
      (fun _ e => e)
      (fun y read =>
        Identity.transport
          (fun v => holds .loaded ([v], y.2)) read.1.symm
          (Sigma.mk h.1 (Identity.refl, read.2)))
      _ (Heap.evidence (.load 5, s.2) ⟨h.1 + 1, h.2.2⟩))

def decOk (s : St) (h : holds .loaded s) : PlainOk .lower .dec s :=
  atStack (M := PlainOk .lower .dec) s h.2.1 (Sigma.mk h.1 (Identity.refl, h.2.2))

def keepOk (s : St) (h : holds .lower s) : PlainOk .stored (.keep 5) s :=
  atStack (M := PlainOk .stored (.keep 5)) s h.2.1
    (afterCallOk (stop := fun _ : Unit => ())
      (next := fun _ : PUnit => (.inr (.inr (none, [h.1])) : Pure (Option Nat)))
      (Q := Heap.StorePost 5 h.1)
      (M := VerifiedPoint.PlainPost holds Stop sem.stuck .stored)
      (fun _ e => e)
      (fun _ written => Sigma.mk h.1 (Identity.refl, written))
      _ (Heap.evidence (.store 5 h.1, s.2) ⟨h.1 + 1, h.2.2⟩))

def ifnzPost : (n : Nat) → (p : H) → Heap.PointsTo 5 n p →
    VerifiedPoint.JumpPost holds specOf Stop .done Lbl.head (keepResource p (ifnzStep [n]))
  | 0, _, h => (Identity.refl, h)
  | n + 1, _, h => Sigma.mk n (Identity.refl, h)

def ifnzOk (s : St) (h : holds .stored s) :
    VerifiedPoint.JumpPost holds specOf Stop .done Lbl.head (sem.jump .ifnz (addr .head) s) :=
  atStack
    (M := fun s => VerifiedPoint.JumpPost holds specOf Stop .done Lbl.head
      (sem.jump .ifnz (addr .head) s))
    s h.2.1 (ifnzPost h.1 s.2 h.2.2)

def haltOk (s : St) (h : holds .done s) : PlainOk .done .halt s := h

abbrev VP : List Unit × Assn → List Unit × Assn → Intf Lbl → Type :=
  VerifiedPoint shape addr sem holds specOf Stop

def vHead : VP ([], .inv) ([], .inv) ⟨[Lbl.head], []⟩ :=
  VerifiedPoint.label Lbl.head (Export.exports .refl) (fun _ h => h) (fun _ h => h)

def vFetch : VP ([], .inv) ([], .loaded) ⟨[], []⟩ :=
  VerifiedPoint.plain (Op.fetch 5) (plainTyped _) fetchOk

def vDec : VP ([], .loaded) ([], .lower) ⟨[], []⟩ :=
  VerifiedPoint.plain Op.dec (plainTyped _) decOk

def vKeep : VP ([], .lower) ([], .stored) ⟨[], []⟩ :=
  VerifiedPoint.plain (Op.keep 5) (plainTyped _) keepOk

def vIfnz : VP ([], .stored) ([], .done) ⟨[], [Lbl.head]⟩ :=
  VerifiedPoint.jump Jmp.ifnz Lbl.head (jumpTyped _) (Import.imports .refl) ifnzOk

def vHalt : VP ([], .done) ([], .done) ⟨[], []⟩ :=
  VerifiedPoint.plain Op.halt (plainTyped _) haltOk

/-- The six code points of the loop. -/
def points : Unlinked VP ([], .inv) ([], .done) :=
  .cons vHead <| .cons vFetch <| .cons vDec <| .cons vKeep <| .cons vIfnz <| .cons vHalt .nil

/-- The compositions of the interfaces of the code points, from the decision. -/
def links : (K : Intf Lbl) × Links points.intfs K := (Links.find [] points.intfs).get rfl

example : links.1 ≡ ⟨[], []⟩ := .refl

/-- The verified loop. -/
def loop : VerifiedBytecode shape addr sem holds specOf Stop ([], .inv) ([], .done) links.1 :=
  points.chain links.2

/-- The part: the cell of the key `5` with the word `2`. -/
abbrev part : H := PMap.single 5 2

/-- The heap after the two rounds of the loop on a heap. -/
abbrev after (p : H) : H := PMap.set (PMap.set p 5 1) 5 0

/-- The condition of the head at the part. -/
def partPre : holds .inv ([], part) := ⟨1, .refl, PRSA.eqvRefl part⟩

/-- The evidence of the end at the run of the loop on the part: two rounds, to the cell with
zero. -/
def onPart : ([] : List Nat) ≡ [] × Heap.PointsTo 5 0 (after part) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound loop) (VerifiedBytecode.runner 6 loop)
    (none, ([], part)) partPre

example : onPart.1 ≡ .refl := by kernel_rfl

/-- The condition of the cell at the end, at the key `5`. -/
def partCell : some 0 ≡ some 0 := onPart.2 5

example : partCell ≡ .refl := by kernel_rfl

/-! ### 3. The frame rule at a frame -/

/-- No state with no step has a condition of a stop. -/
def safe : (e : Unit) → Stop (.inl e) → Fault e → Empty := fun _ h _ => h

/-- The verified loop with a frame: the same code points, with the frame at each condition. -/
def framed (s₂ : H) :
    VerifiedBytecode shape addr sem (framedHolds holds s₂) specOf (framedStop Stop s₂)
      ([], .inv) ([], .done) links.1 :=
  VerifiedBytecode.frame (semLocal s₂) safe loop

/-- The frame keeps the code points. -/
example (s₂ : H) : VerifiedBytecode.plain (framed s₂) ≡ VerifiedBytecode.plain loop := by
  kernel_rfl

section Checks

variable (u : Nat)

/-- The frame: the cell of the key `7` with an arbitrary word. -/
abbrev other : H := PMap.single 7 u

/-- The whole heap. -/
abbrev whole : H := PMap.set (other u) 5 2

/-- The part and the frame compose into the whole heap. -/
def wholeSep : PRSA.Sep part (other u) (whole u) := PMap.singleSep 5 2 (other u) .refl

/-- The key of the frame is not the key of the loop. -/
def differ : Refute ((7 : Nat) ≡ 5) :=
  fun e => Identity.transport (fun n => bif Nat.beq n 7 then Unit else Empty) e ()

/-- The condition of the head with the frame, at the whole heap. -/
def wholePre : framedHolds holds (other u) .inv ([], whole u) :=
  Sigma.mk part (wholeSep u, partPre)

/-- The evidence of the end at the run of the loop with the frame on the whole heap: a part of
the last heap, its composition with the frame, and the condition of the end at the part. -/
def onWhole :
    (r₁ : H) × PRSA.Sep r₁ (other u) (after (whole u)) ×
      (([] : List Nat) ≡ [] × Heap.PointsTo 5 0 r₁) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (framed (other u)))
    (VerifiedBytecode.runner 6 (framed (other u))) (none, ([], whole u)) (wholePre u)

/-- The last heap has the cell of the loop with zero and the cell of the frame with its
word. -/
example : after (whole u) 5 ≡ some 0 := by kernel_rfl

example : after (whole u) 7 ≡ some u := by kernel_rfl

/-- The part of the last heap has the cell of the loop, and it does not have the cell of the
frame. -/
example : (onWhole u).1 5 ≡ some 0 := by kernel_rfl

example : (onWhole u).1 7 ≡ none := by kernel_rfl

/-- The part of the last heap of the run with the frame is the last heap of the run on the
part. -/
example : (onWhole u).1 ≡ after part := by kernel_rfl

/-- The key of the frame has the cell of the frame in each heap with a part that has the key of
the loop only and that composes with the frame. -/
def keptOf {q : H}
    (x : (r₁ : H) × PRSA.Sep r₁ (other u) q × (([] : List Nat) ≡ [] × Heap.PointsTo 5 0 r₁)) :
    q 7 ≡ other u 7 :=
  Heap.frameCell x.2.1 (x.2.2.2.free differ)

/-- The key of the frame has its cell in the last heap. -/
def wholeKept : after (whole u) 7 ≡ other u 7 := keptOf u (onWhole u)

example : wholeKept u ≡ .refl := by kernel_rfl

/-- The evidence of the stack at the end. -/
example : (onWhole u).2.2.1 ≡ .refl := by kernel_rfl

/-- The condition of the cell of the loop at the end, at the key `5`. -/
def wholeCell : some 0 ≡ some 0 := by kernel_exact (onWhole u).2.2.2 5

example : wholeCell u ≡ .refl := by kernel_rfl

end Checks

/-! ### 4. The frame rule with a predicate -/

/-- The verified loop with a frame of a predicate: the same code points, with the separating
conjunction of each condition and the predicate. -/
def starred (F : H → Type) :
    VerifiedBytecode shape addr sem (starHolds holds F) specOf (starStop Stop F)
      ([], .inv) ([], .done) links.1 :=
  VerifiedBytecode.star F semLocal safe loop

example (F : H → Type) : VerifiedBytecode.plain (starred F) ≡ VerifiedBytecode.plain loop := by
  kernel_rfl

/-- The end of each run of the loop from its start, on each heap with `5 ↦ n + 1` and a frame
of the predicate `F`: no word, and a heap with `5 ↦ 0` and a frame of `F`. -/
def starEnd (F : H → Type) (n : Nat) {p : H} (pre : PRSA.Star (Heap.PointsTo 5 (n + 1)) F p)
    {z : List Nat × H}
    (run : VerifiedBytecode.runs (starred F) (none, ([], p)) (.inl (.inr z))) :
    PRSA.Star (fun r₁ => (z.1 ≡ []) × Heap.PointsTo 5 0 r₁) F z.2 :=
  VerifiedBytecode.sound (starred F) (none, ([], p)) (.inl (.inr z))
    { px := Sigma.mk n (Identity.refl, pre.px), sep := pre.sep, qx := pre.qx } run

/-- At the end of each run of the loop from its start, on each heap with `5 ↦ n + 1` and a
frame with the cell `c` at the key `7`, the key `7` has the cell `c`. -/
def keptEnd (c : Option Nat) (n : Nat) {p : H}
    (pre : PRSA.Star (Heap.PointsTo 5 (n + 1)) (fun r => r 7 ≡ c) p) {z : List Nat × H}
    (run : VerifiedBytecode.runs (starred fun r => r 7 ≡ c) (none, ([], p)) (.inl (.inr z))) :
    z.2 7 ≡ c :=
  let post := starEnd (fun r => r 7 ≡ c) n pre run
  (Heap.starCell 7 (A := fun r₁ => (z.1 ≡ []) × Heap.PointsTo 5 0 r₁)
    (fun h => h.2.free differ) post).trans post.qx

section Checks

variable (u : Nat)

/-- A frame with the word `u` at the key `7`. -/
abbrev HasCell (r : H) : Type := r 7 ≡ some u

/-- The conjunction of the condition of the head and the predicate, at the whole heap. -/
def starPre : PRSA.Star (fun r₁ => holds .inv ([], r₁)) (HasCell u) (whole u) :=
  { px := partPre, sep := wholeSep u, qx := Heap.singleSelf 7 u }

/-- The evidence of the end at the run of the loop with the predicate on the whole heap. -/
def onStar :
    PRSA.Star (fun r₁ => ([] : List Nat) ≡ [] × Heap.PointsTo 5 0 r₁) (HasCell u)
      (after (whole u)) := by
  kernel_exact Fragment.found (VerifiedBytecode.sound (starred (HasCell u)))
    (VerifiedBytecode.runner 6 (starred (HasCell u))) (none, ([], whole u)) (starPre u)

/-- The two parts of the last heap. -/
example : (onStar u).left ≡ after part := by kernel_rfl

example : (onStar u).right ≡ other u := by kernel_rfl

/-- The evidence of the predicate at the end is its evidence at the start. -/
def starFrame : some u ≡ some u := by kernel_exact (onStar u).qx

example : starFrame u ≡ .refl := by kernel_rfl

example : (onStar u).px.1 ≡ .refl := by kernel_rfl

/-- The key `7` has the word of the frame in the last heap. -/
def starKept : after (whole u) 7 ≡ some u :=
  (Heap.starCell 7 (A := fun r₁ => ([] : List Nat) ≡ [] × Heap.PointsTo 5 0 r₁)
    (fun h => h.2.free differ) (onStar u)).trans (onStar u).qx

example : starKept u ≡ .refl := by kernel_rfl

end Checks

/-! ### 5. Negative checks -/

/-- A frame with the cell of the loop does not compose with the part. -/
example : True := by
  fail_if_success
    have : (u : Nat) → PRSA.Sep part (PMap.single 5 u) (PMap.set (PMap.single 5 u) 5 2) :=
      fun u => PMap.singleSep 5 2 (PMap.single 5 u) .refl
  trivial

/-- The run of the loop on the frame alone: the read of the key `5` is a state with no
step. -/
example (u : Nat) :
    (VerifiedBytecode.runner 6 loop (none, ([], other u))).map (fun r => r.1) ≡
      some (.inl (.inl ())) := by
  kernel_rfl

/-- The read of the key `7` has no verification from the condition of the head. -/
example : True := by
  fail_if_success
    have : VP ([], .inv) ([], .loaded) ⟨[], []⟩ :=
      VerifiedPoint.plain (Op.fetch 7) (plainTyped _) fetchOk
  trivial

end Sonatina.Checks.BytecodeFrame

/-! ### 6. Axiom audit -/

/-- info: 'Sonatina.keepResourceLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.keepResourceLocal

/-- info: 'Sonatina.afterCallLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.afterCallLocal

/-- info: 'Sonatina.afterCallOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.afterCallOk

/-- info: 'Sonatina.frameOk' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.frameOk

/-- info: 'Sonatina.starPre' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.starPre

/-- info: 'Sonatina.starPost' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.starPost

/-- info: 'Sonatina.plainResponseLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.plainResponseLocal

/-- info: 'Sonatina.jumpResponseLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.jumpResponseLocal

/-- info: 'Sonatina.Code.responseLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Code.responseLocal

/-- info: 'Sonatina.VerifiedPoint.frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedPoint.frame

/-- info: 'Sonatina.VerifiedBytecode.frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedBytecode.frame

/-- info: 'Sonatina.VerifiedPoint.star' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedPoint.star

/-- info: 'Sonatina.VerifiedBytecode.star' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.VerifiedBytecode.star

/-- info: 'Sonatina.Heap.frameCell' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.frameCell

/-- info: 'Sonatina.Heap.starCell' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Heap.starCell

/-- info: 'Sonatina.Checks.BytecodeFrame.semLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.semLocal

/-- info: 'Sonatina.Checks.BytecodeFrame.loop' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.loop

/-- info: 'Sonatina.Checks.BytecodeFrame.framed' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.framed

/-- info: 'Sonatina.Checks.BytecodeFrame.starred' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.starred

/-- info: 'Sonatina.Checks.BytecodeFrame.onPart' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.onPart

/-- info: 'Sonatina.Checks.BytecodeFrame.onWhole' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.onWhole

/-- info: 'Sonatina.Checks.BytecodeFrame.wholeKept' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.wholeKept

/-- info: 'Sonatina.Checks.BytecodeFrame.starEnd' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.starEnd

/-- info: 'Sonatina.Checks.BytecodeFrame.keptEnd' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.keptEnd

/-- info: 'Sonatina.Checks.BytecodeFrame.onStar' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.onStar

/-- info: 'Sonatina.Checks.BytecodeFrame.starKept' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.BytecodeFrame.starKept
