import Prelude

/-! The frame rule of specifications with a runtime.

The runtime has two cells of numbers, each with at most one owner. Its separation algebra is
the algebra of the functions from the two keys to cells. The interface has a read and a write
of a cell, and its machine stops at a cell that the runtime does not own. The specification
has a small footprint: a call needs the owner of its cell only.

The first group has the machine, its locality, and the evidence of the specification. The
frame rule gives the evidence of the specification with each frame.

The second group has a program: a write of `9` at the first cell, and then a read of it. Its
evidence is from the part with the first cell. The frame rule moves it to the whole runtime,
with a condition of the frame that depends on the second cell, and the run on the machine
gives the evidence at the result. Each check eliminates a part of that evidence at arbitrary
values of the two cells: the part of the last runtime, the composition with the frame, and the
two identities of the postcondition.

The third group has a verified implementation: a call that adds one to the first cell and
returns its value before. The frame rule gives the verified implementation with the frame, and
the machine of the implementation has its evidence. The machine of the implementation is local.

The fourth group has a loop: a round adds one to the first cell, and a counter gives the number
of the rounds after the first. The body is local, and the frame rule moves a run of two rounds
from the part to the whole runtime. -/

set_option autoImplicit false
set_option genInjectivity false

open Prelude Container
open scoped Prelude

namespace PreludeTests.Frame

open PRSA (Sep Star Join)

/-! ### The machine of two cells -/

/-- Two cells of numbers. -/
abbrev Cells : Type := Bool → Option Nat

/-- The calls: a read and a write of a cell. -/
inductive Op : Type where
  | get (b : Bool)
  | put (b : Bool) (v : Nat)

/-- The interface of the two cells. -/
abbrev Store : Container.{0, 0} where
  Shape := Op
  Pos
    | .get _ => Nat
    | .put _ _ => PUnit

/-- The cell `c` after a write of `v` at the cell `b`. -/
def putCell (v : Nat) (x : Option Nat) : Bool → Bool → Option Nat
  | true, true => some v
  | false, false => some v
  | true, false => x
  | false, true => x

/-- The cells after a write. -/
def write (p : Cells) (b : Bool) (v : Nat) : Cells := fun c => putCell v (p c) b c

/-- The response of a read, from the cell. -/
def getOut (x : Option Nat) (p : Cells) : Unit ⊕ (Nat × Cells) :=
  match x with
  | some v => .inr (v, p)
  | none => .inl ()

/-- The response of a write, from the cell. -/
def putOut (x : Option Nat) (p' : Cells) : Unit ⊕ (PUnit × Cells) :=
  match x with
  | some _ => .inr (⟨⟩, p')
  | none => .inl ()

/-- The machine: a call at a cell with no owner stops. -/
def store : Machine Store Cells Unit
  | (.get b, p) => getOut (p b) p
  | (.put b v, p) => putOut (p b) (write p b v)

def getLocal {p₁ p₂ p : Cells} (σ : Sep p₁ p₂ p) :
    (x₁ x₂ x : Option Nat) → Join x₁ x₂ x →
      LocalAt (fun _ : Unit => Unit) p₂ (getOut x₁ p₁) (getOut x p)
  | none, _, _, _ => .inl ()
  | some v, none, _, j => ⟨p, σ, Identity.transport (fun x => getOut x p ≡ .inr (v, p)) j .refl⟩
  | some _, some _, _, j => j.elim

/-- A write at a cell that the frame does not own keeps the composition. -/
def putJoin (v : Nat) {x₁ x₂ x : Option Nat} :
    (b c : Bool) → Join x₁ x₂ x → (c ≡ b → x₂ ≡ none) →
      Join (putCell v x₁ b c) x₂ (putCell v x b c)
  | true, true, _, free =>
      Identity.transport (fun y => Join (some v) y (some v)) (free .refl).symm (Join.owned v)
  | false, false, _, free =>
      Identity.transport (fun y => Join (some v) y (some v)) (free .refl).symm (Join.owned v)
  | true, false, j, _ => j
  | false, true, j, _ => j

def putLocal {p₁ p₂ p : Cells} (σ : Sep p₁ p₂ p) (b : Bool) (v : Nat) :
    (x₁ x₂ x : Option Nat) → p₂ b ≡ x₂ → Join x₁ x₂ x →
      LocalAt (fun _ : Unit => Unit) p₂ (putOut x₁ (write p₁ b v)) (putOut x (write p b v))
  | none, _, _, _, _ => .inl ()
  | some _, none, _, free, j =>
      ⟨write p b v,
        fun c => putJoin v b c (σ c)
          (fun same => Identity.transport (fun i => p₂ i ≡ none) same.symm free),
        Identity.transport (fun x => putOut x (write p b v) ≡ .inr (⟨⟩, write p b v)) j .refl⟩
  | some _, some _, _, _, j => j.elim

/-- The machine is local: a stop on a part has no condition on the whole. -/
def storeLocal : store.Local (fun _ => Unit) :=
  fun {p₁ p₂ p} σ a =>
    match a with
    | .get b => getLocal σ (p₁ b) (p₂ b) (p b) (σ b)
    | .put b v => putLocal σ b v (p₁ b) (p₂ b) (p b) .refl (σ b)

/-- The condition at the response of a read. -/
def GetPost (b : Bool) (w : Nat) : Unit ⊕ (Nat × Cells) → Type
  | .inl _ => Empty
  | .inr y => (y.1 ≡ w) × (y.2 b ≡ some w)

/-- The condition at the response of a write. -/
def PutPost (b : Bool) (v : Nat) : Unit ⊕ (PUnit × Cells) → Type
  | .inl _ => Empty
  | .inr y => y.2 b ≡ some v

/-- The specification with the owner of the cell of each call. -/
def owns : DepPoly (Store.runtime Cells Unit) where
  Pre
    | (.get b, p) => (w : Nat) × (p b ≡ some w)
    | (.put b _, p) => (w : Nat) × (p b ≡ some w)
  Post
    | (.get b, _), pre => GetPost b pre.1
    | (.put b v, _), _ => PutPost b v

def writeSelf (p : Cells) (v : Nat) : (b : Bool) → write p b v b ≡ some v
  | true => .refl
  | false => .refl

/-- The machine has the evidence of the specification. -/
def ownsEvidence : Evidence owns store
  | (.get b, p), ⟨w, h⟩ =>
      Identity.transport (fun x => GetPost b w (getOut x p)) h.symm (.refl, h)
  | (.put b v, p), ⟨_, h⟩ =>
      Identity.transport (fun x => PutPost b v (putOut x (write p b v))) h.symm (writeSelf p v b)

/-- No postcondition of the specification holds at a stop. -/
def ownsSafe : (a : (Store.runtime Cells Unit).Shape) → (pre : owns.Pre a) → (stopped : Unit) →
    owns.Post a pre (.inl stopped) → Unit → Empty
  | (.get _, _), _, _, post, _ => post
  | (.put _ _, _), _, _, post, _ => post

/-- The frame rule of machines: the evidence of the specification with each frame. -/
def ownsFramed (F : Cells → Type) : Evidence (owns.frame F) store :=
  Evidence.frame F storeLocal ownsSafe ownsEvidence

/-! ### A program on a part of the runtime, and the frame -/

/-- The part with the first cell. -/
def first (v : Nat) : Cells
  | true => some v
  | false => none

/-- The part with the second cell. -/
def second (w : Nat) : Cells
  | true => none
  | false => some w

/-- The two cells. -/
def both (v w : Nat) : Cells
  | true => some v
  | false => some w

def bothSep (v w : Nat) : Sep (first v) (second w) (both v w)
  | true => .refl
  | false => .refl

/-- A write of `9` at the first cell, and then a read of it. -/
def prog : Free Store Nat :=
  .request (.put true 9) fun _ => .request (.get true) fun x => .pure x

/-- The evidence of the program from the part with the first cell. -/
def progEvidence (v : Nat) : FreeDep owns (GetPost true 9) (prog.thread (E := Unit) (first v)) :=
  FreeDep.request (r := owns) (shape := (.put true 9, first v)) ⟨v, .refl⟩ fun b =>
    match b with
    | .inl _ => fun post => post.elim
    | .inr y => fun post =>
        FreeDep.request (r := owns) (shape := (.get true, y.2)) ⟨9, post⟩ fun b' =>
          match b' with
          | .inl _ => fun post' => post'.elim
          | .inr _ => fun post' => .pure post'

/-- A condition of the frame that depends on the frame part: the word of the second cell. -/
abbrev Second (w : Nat) : Cells → Type := fun q => q false ≡ some w

/-- The frame rule of computations: the evidence of the program from the two cells. -/
def progFramed (v w : Nat) :
    FreeDep (owns.frame (Second w)) (Framed (GetPost true 9) (second w))
      (prog.thread (both v w)) :=
  FreeDep.frame prog (bothSep v w) .refl (progEvidence v)

/-- The run of the program from the two cells. -/
def progRun (v w : Nat) : store.run prog (both v w) ≡ .inr (9, write (both v w) true 9) := .refl

/-- The evidence at the result of the run: a part of the last runtime, its composition with
the frame part, and the postcondition at that part. -/
def progResult (v w : Nat) :
    (part : Cells) × Sep part (second w) (write (both v w) true 9) ×
      ((9 : Nat) ≡ 9) × (part true ≡ some 9) :=
  (progFramed v w).run (ownsFramed (Second w))

set_option smartUnfolding false in
def progPartFirst (v w : Nat) : (progResult v w).1 true ≡ some 9 := .refl

set_option smartUnfolding false in
def progPartSecond (v w : Nat) : (progResult v w).1 false ≡ none := .refl

set_option smartUnfolding false in
/-- The composition with the frame part at the second cell. -/
def progJoin (v w : Nat) : some w ≡ some w := (progResult v w).2.1 false

set_option smartUnfolding false in
def progJoinRefl (v w : Nat) : progJoin v w ≡ .refl := .refl

set_option smartUnfolding false in
def progValueRefl (v w : Nat) : (progResult v w).2.2.1 ≡ .refl := .refl

set_option smartUnfolding false in
/-- The identity of the first cell of the part. -/
def progCell (v w : Nat) : some 9 ≡ some 9 := (progResult v w).2.2.2

set_option smartUnfolding false in
def progCellRefl (v w : Nat) : progCell v w ≡ .refl := .refl

/-! ### A verified implementation with the frame -/

/-- The interface of one call that returns a number. -/
abbrev Bump : Container.{0, 0} := ⟨Unit, fun _ => Nat⟩

/-- Add one to the first cell, and return its value before. -/
def bump : Impl Bump Store := fun _ =>
  .request (.get true) fun v => .request (.put true (v + 1)) fun _ => .pure v

/-- The condition at the response of the call. -/
def BumpPost (w : Nat) : Unit ⊕ (Nat × Cells) → Type
  | .inl _ => Empty
  | .inr y => (y.1 ≡ w) × (y.2 true ≡ some (w + 1))

/-- The specification of the call: the runtime owns the first cell. -/
def bumps : DepPoly (Bump.runtime Cells Unit) where
  Pre a := (w : Nat) × (a.2 true ≡ some w)
  Post _ pre := BumpPost pre.1

/-- The implementation is verified, with the owner of the cell of each call as the
assumption. -/
def bumpDep : ImplDep bumps owns bump.thread := fun a pre =>
  FreeDep.request (r := owns) (shape := (.get true, a.2)) pre fun b =>
    match b with
    | .inl _ => fun post => post.elim
    | .inr y => fun post =>
        FreeDep.request (r := owns) (shape := (.put true (y.1 + 1), y.2)) ⟨pre.1, post.2⟩
          fun b' =>
            match b' with
            | .inl _ => fun post' => post'.elim
            | .inr _ => fun post' =>
                .pure (post.1,
                  Identity.transport (fun n => _ ≡ some (n + 1)) post.1 post')

/-- The frame rule of implementations, and the evidence of the machine of the
implementation. -/
def bumpFramed (F : Cells → Type) : Evidence (bumps.frame F) (store.impl bump) :=
  (ImplDep.frame F bumpDep).run (ownsFramed F)

/-- The machine of the implementation is local. -/
def bumpLocal : (store.impl bump).Local (fun _ => Unit) := storeLocal.impl bump

def bumpRun (v w : Nat) :
    store.impl bump ((), both v w) ≡ .inr (v, write (both v w) true (v + 1)) := .refl

/-- The evidence at the response of the call from the two cells. -/
def bumpResult (v w : Nat) :
    (part : Cells) × Sep part (second w) (write (both v w) true (v + 1)) ×
      (v ≡ v) × (part true ≡ some (v + 1)) :=
  bumpFramed (Second w) ((), both v w) { px := ⟨v, .refl⟩, sep := bothSep v w, qx := .refl }

set_option smartUnfolding false in
def bumpPartFirst (v w : Nat) : (bumpResult v w).1 true ≡ some (v + 1) := .refl

set_option smartUnfolding false in
/-- The composition with the frame part at the second cell. -/
def bumpJoin (v w : Nat) : some w ≡ some w := (bumpResult v w).2.1 false

set_option smartUnfolding false in
def bumpJoinRefl (v w : Nat) : bumpJoin v w ≡ .refl := .refl

set_option smartUnfolding false in
/-- The identity of the first cell of the part. -/
def bumpCell (v w : Nat) : some (v + 1) ≡ some (v + 1) := (bumpResult v w).2.2.2

set_option smartUnfolding false in
def bumpCellRefl (v w : Nat) : bumpCell v w ≡ .refl := .refl

/-- The relation of the two responses of the machine of the implementation, from its
locality. -/
def bumpLocalAt (v w : Nat) :
    (whole : Cells) × Sep (write (first v) true (v + 1)) (second w) whole ×
      (store.impl bump ((), both v w) ≡ .inr (v, whole)) :=
  bumpLocal (bothSep v w) ()

set_option smartUnfolding false in
def bumpLocalWhole (v w : Nat) : (bumpLocalAt v w).1 false ≡ some w := .refl

set_option smartUnfolding false in
def bumpLocalSame (v w : Nat) : (bumpLocalAt v w).2.2 ≡ .refl := .refl

/-! ### A loop with the frame -/

/-- One round, from the counter and the response of the call: the counter `0` exits, and the
counter `n + 1` continues with `n`. -/
def Round : Nat → Unit ⊕ (Nat × Cells) → (Unit × Cells) ⊕ (Nat × Cells) → Type
  | 0, .inr y, .inl z => y.2 ≡ z.2
  | 0, .inr _, .inr _ => Empty
  | 0, .inl _, _ => Empty
  | n + 1, .inr y, .inr x => (n ≡ x.1) × (y.2 ≡ x.2)
  | _ + 1, .inr _, .inl _ => Empty
  | _ + 1, .inl _, _ => Empty

/-- The body of the loop: a round with the machine of the implementation. -/
def body : Rel (Nat × Cells) ((Unit × Cells) ⊕ (Nat × Cells)) :=
  fun x out => Round x.1 (store.impl bump ((), x.2)) out

/-- A round on the whole runtime, from the relation of the two responses. -/
def roundLocal {s₂ : Cells} : (n : Nat) → (small big : Unit ⊕ (Nat × Cells)) →
    LocalAt (fun _ : Unit => Unit) s₂ small big → (out₁ : (Unit × Cells) ⊕ (Nat × Cells)) →
    Round n small out₁ →
      (out : (Unit × Cells) ⊕ (Nat × Cells)) × Round n big out × RoundFramed s₂ out₁ out
  | 0, .inr _, _, ⟨s', σ', same⟩, .inl _, r =>
      ⟨.inl ((), s'),
        Identity.transport (fun b => Round 0 b (.inl ((), s'))) same.symm .refl,
        (.refl, Identity.transport (fun q => Sep q s₂ s') r σ')⟩
  | 0, .inr _, _, _, .inr _, r => r.elim
  | 0, .inl _, _, _, _, r => r.elim
  | n + 1, .inr _, _, ⟨s', σ', same⟩, .inr _, r =>
      ⟨.inr (n, s'),
        Identity.transport (fun b => Round (n + 1) b (.inr (n, s'))) same.symm (.refl, .refl),
        (r.1.symm, Identity.transport (fun q => Sep q s₂ s') r.2 σ')⟩
  | _ + 1, .inr _, _, _, .inl _, r => r.elim
  | _ + 1, .inl _, _, _, _, r => r.elim

/-- The body is local. -/
def bodyLocal (s₂ : Cells) : Rel.LocalBody body s₂ :=
  fun {s₁ s} σ n out₁ r =>
    roundLocal n (store.impl bump ((), s₁)) (store.impl bump ((), s)) (bumpLocal σ ()) out₁ r

/-- A run of two rounds from the part with the first cell: the counter `1`, and then `0`. -/
def twoRounds (v : Nat) :
    Loop body (1, first v) ((), write (write (first v) true (v + 1)) true (v + 1 + 1)) :=
  .next (a' := (0, write (first v) true (v + 1))) (.refl, .refl) (.exit .refl)

/-- The frame rule of the loop: the run from the two cells. -/
def twoRoundsFramed (v w : Nat) :
    (last : Cells) × Loop body (1, both v w) ((), last) ×
      Sep (write (write (first v) true (v + 1)) true (v + 1 + 1)) (second w) last :=
  Loop.frame (bodyLocal (second w)) (twoRounds v) (bothSep v w)

set_option smartUnfolding false in
def loopLastFirst (v w : Nat) : (twoRoundsFramed v w).1 true ≡ some (v + 1 + 1) := .refl

set_option smartUnfolding false in
def loopLastSecond (v w : Nat) : (twoRoundsFramed v w).1 false ≡ some w := .refl

set_option smartUnfolding false in
def loopLength (v w : Nat) : (twoRoundsFramed v w).2.1.length ≡ 2 := .refl

set_option smartUnfolding false in
/-- The composition of the last part with the frame part at the second cell. -/
def loopJoin (v w : Nat) : some w ≡ some w := (twoRoundsFramed v w).2.2 false

set_option smartUnfolding false in
def loopJoinRefl (v w : Nat) : loopJoin v w ≡ .refl := .refl

end PreludeTests.Frame

/-! ### Axioms -/

/-- info: 'Prelude.PRSA' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA

/-- info: 'Prelude.PRSA.idRight' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.idRight

/-- info: 'Prelude.PRSA.idRightInv' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.idRightInv

/-- info: 'Prelude.PRSA.assocLeft' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.assocLeft

/-- info: 'Prelude.PRSA.Emp' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.Emp

/-- info: 'Prelude.PRSA.Star' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.Star

/-- info: 'Prelude.PRSA.Star.comm' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.Star.comm

/-- info: 'Prelude.PRSA.Star.map' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.Star.map

/-- info: 'Prelude.PRSA.cell' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.cell

/-- info: 'Prelude.PRSA.pi' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.pi

/-- info: 'Prelude.PRSA.Star.assoc' does not depend on any axioms -/
#guard_msgs in
#print axioms Prelude.PRSA.Star.assoc

/-- info: 'PreludeTests.Frame.ownsFramed' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Frame.ownsFramed

/-- info: 'PreludeTests.Frame.progResult' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Frame.progResult

/-- info: 'PreludeTests.Frame.progCellRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Frame.progCellRefl

/-- info: 'PreludeTests.Frame.bumpFramed' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Frame.bumpFramed

/-- info: 'PreludeTests.Frame.bumpLocal' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Frame.bumpLocal

/-- info: 'PreludeTests.Frame.bumpCellRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Frame.bumpCellRefl

/-- info: 'PreludeTests.Frame.twoRoundsFramed' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Frame.twoRoundsFramed

/-- info: 'PreludeTests.Frame.loopJoinRefl' does not depend on any axioms -/
#guard_msgs in
#print axioms PreludeTests.Frame.loopJoinRefl
