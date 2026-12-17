import Prelude

/-! The frame rule of specifications with a runtime. -/

set_option autoImplicit false
set_option genInjectivity false

open Prelude Container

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
    | .put _ _ => PUnit.{1}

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
def putOut (x : Option Nat) (p' : Cells) : Unit ⊕ (PUnit.{1} × Cells) :=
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
  | some v, none, _, j =>
      ⟨⟨p, σ, Eq.rec (motive := fun y _ => getOut y p = .inr (v, p)) rfl j.down.down⟩⟩
  | some _, some _, _, j => j.elim

/-- A write at a cell that the frame does not own keeps the composition. -/
def putJoin (v : Nat) {x₁ x₂ x : Option Nat} :
    (b c : Bool) → Join x₁ x₂ x → (c = b → x₂ = none) →
      Join (putCell v x₁ b c) x₂ (putCell v x b c)
  | true, true, _, free =>
      Eq.rec (motive := fun y _ => Join (some v) y (some v)) (Join.owned v) (free rfl).symm
  | false, false, _, free =>
      Eq.rec (motive := fun y _ => Join (some v) y (some v)) (Join.owned v) (free rfl).symm
  | true, false, j, _ => j
  | false, true, j, _ => j

def putLocal {p₁ p₂ p : Cells} (σ : Sep p₁ p₂ p) (b : Bool) (v : Nat) :
    (x₁ x₂ x : Option Nat) → p₂ b = x₂ → Join x₁ x₂ x →
      LocalAt (fun _ : Unit => Unit) p₂ (putOut x₁ (write p₁ b v)) (putOut x (write p b v))
  | none, _, _, _, _ => .inl ()
  | some _, none, _, free, j =>
      ⟨⟨write p b v,
        fun c => putJoin v b c (σ c)
          (fun same => same ▸ free),
        Eq.rec (motive := fun y _ => putOut y (write p b v) = .inr (⟨⟩, write p b v))
          rfl j.down.down⟩⟩
  | some _, some _, _, _, j => j.elim

/-- The machine is local: a stop on a part has no condition on the whole. -/
def storeLocal : store.Local (fun _ => Unit) :=
  fun {p₁ p₂ p} σ a =>
    match a with
    | .get b => getLocal σ (p₁ b) (p₂ b) (p b) (σ b)
    | .put b v => putLocal σ b v (p₁ b) (p₂ b) (p b) rfl (σ b)

/-- The condition at the response of a read. -/
def GetPost (b : Bool) (w : Nat) : Unit ⊕ (Nat × Cells) → Type
  | .inl _ => Empty
  | .inr y => PLift (y.1 = w) × PLift (y.2 b = some w)

/-- The condition at the response of a write. -/
def PutPost (b : Bool) (v : Nat) : Unit ⊕ (PUnit.{1} × Cells) → Type
  | .inl _ => Empty
  | .inr y => PLift (y.2 b = some v)

/-- The specification with the owner of the cell of each call. -/
def owns : DepPoly (Store.runtime Cells Unit) where
  Pre
    | (.get b, p) => { w : Nat // p b = some w }
    | (.put b _, p) => { w : Nat // p b = some w }
  Post
    | (.get b, _), pre => GetPost b pre.1
    | (.put b v, _), _ => PutPost b v

theorem writeSelf (p : Cells) (v : Nat) : (b : Bool) → write p b v b = some v
  | true => rfl
  | false => rfl

/-- The machine has the evidence of the specification. -/
def ownsEvidence : Evidence owns store
  | (.get b, p), ⟨w, h⟩ =>
      @Eq.rec (Option Nat) (some w) (fun x _ => GetPost b w (getOut x p))
        (⟨rfl⟩, ⟨h⟩) (p b) h.symm
  | (.put b v, p), ⟨w, h⟩ =>
      @Eq.rec (Option Nat) (some w) (fun x _ => PutPost b v (putOut x (write p b v)))
        ⟨writeSelf p v b⟩ (p b) h.symm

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
  | true => ⟨⟨rfl⟩⟩
  | false => ⟨⟨rfl⟩⟩

/-- A write of `9` at the first cell, and then a read of it. -/
def prog : Free Store Nat :=
  .request (.put true 9) fun _ => .request (.get true) fun x => .pure x

/-- The evidence of the program from the part with the first cell. -/
def progEvidence (v : Nat) : FreeDep owns (GetPost true 9) (prog.thread (E := Unit) (first v)) :=
  FreeDep.request (r := owns) (shape := (.put true 9, first v)) ⟨v, rfl⟩ fun b =>
    match b with
    | .inl _ => fun post => post.elim
    | .inr y => fun post =>
        FreeDep.request (r := owns) (shape := (.get true, y.2)) ⟨9, post.down⟩ fun b' =>
          match b' with
          | .inl _ => fun post' => post'.elim
          | .inr _ => fun post' => .pure post'

/-- A condition of the frame that depends on the frame part: the word of the second cell. -/
abbrev Second (w : Nat) : Cells → Type := fun q => PLift (q false = some w)

/-- The frame rule of computations: the evidence of the program from the two cells. -/
def progFramed (v w : Nat) :
    FreeDep (owns.frame (Second w)) (Framed (GetPost true 9) (second w))
      (prog.thread (both v w)) :=
  FreeDep.frame prog (bothSep v w) ⟨rfl⟩ (progEvidence v)

/-- The run of the program from the two cells. -/
theorem progRun (v w : Nat) : store.run prog (both v w) = .inr (9, write (both v w) true 9) := rfl

/-- The evidence at the result of the run: a part of the last runtime, its composition with
the frame part, and the postcondition at that part. -/
def progResult (v w : Nat) :
    (part : Cells) × Sep part (second w) (write (both v w) true 9) ×
      PLift ((9 : Nat) = 9) × PLift (part true = some 9) :=
  (progFramed v w).run (ownsFramed (Second w))

theorem progPartFirst (v w : Nat) : (progResult v w).1 true = some 9 := rfl

theorem progPartSecond (v w : Nat) : (progResult v w).1 false = none := rfl

/-- The composition with the frame part at the second cell. -/
theorem progJoin (v w : Nat) : some w = some w := ((progResult v w).2.1 false).down.down

theorem progJoinRefl (v w : Nat) : (progResult v w).2.1 false = ⟨⟨rfl⟩⟩ := rfl

theorem progValueRefl (v w : Nat) : (progResult v w).2.2.1 = ⟨rfl⟩ := rfl

/-- The equality of the first cell of the part. -/
theorem progCell (v w : Nat) : some 9 = some 9 := (progResult v w).2.2.2.down

theorem progCellRefl (v w : Nat) : (progResult v w).2.2.2 = ⟨rfl⟩ := rfl

/-! ### A verified implementation with the frame -/

/-- The interface of one call that returns a number. -/
abbrev Bump : Container.{0, 0} := ⟨Unit, fun _ => Nat⟩

/-- Add one to the first cell, and return its value before. -/
def bump : Impl Bump Store := fun _ =>
  .request (.get true) fun v => .request (.put true (v + 1)) fun _ => .pure v

/-- The condition at the response of the call. -/
def BumpPost (w : Nat) : Unit ⊕ (Nat × Cells) → Type
  | .inl _ => Empty
  | .inr y => PLift (y.1 = w) × PLift (y.2 true = some (w + 1))

/-- The specification of the call: the runtime owns the first cell. -/
def bumps : DepPoly (Bump.runtime Cells Unit) where
  Pre a := { w : Nat // a.2 true = some w }
  Post _ pre := BumpPost pre.1

/-- The implementation is verified, with the owner of the cell of each call as the
assumption. -/
def bumpDep : ImplDep bumps owns bump.thread := fun a pre =>
  FreeDep.request (r := owns) (shape := (.get true, a.2)) pre fun b =>
    match b with
    | .inl _ => fun post => post.elim
    | .inr y => fun post =>
        FreeDep.request (r := owns) (shape := (.put true (y.1 + 1), y.2)) ⟨pre.1, post.2.down⟩
          fun b' =>
            match b' with
            | .inl _ => fun post' => post'.elim
            | .inr _ => fun post' =>
                .pure (post.1, ⟨post.1.down ▸ post'.down⟩)

/-- The frame rule of implementations, and the evidence of the machine of the
implementation. -/
def bumpFramed (F : Cells → Type) : Evidence (bumps.frame F) (store.impl bump) :=
  (ImplDep.frame F bumpDep).run (ownsFramed F)

/-- The machine of the implementation is local. -/
def bumpLocal : (store.impl bump).Local (fun _ => Unit) := storeLocal.impl bump

theorem bumpRun (v w : Nat) :
    store.impl bump ((), both v w) = .inr (v, write (both v w) true (v + 1)) := rfl

/-- The evidence at the response of the call from the two cells. -/
def bumpResult (v w : Nat) :
    (part : Cells) × Sep part (second w) (write (both v w) true (v + 1)) ×
      PLift (v = v) × PLift (part true = some (v + 1)) :=
  bumpFramed (Second w) ((), both v w) { px := ⟨v, rfl⟩, sep := bothSep v w, qx := ⟨rfl⟩ }

theorem bumpPartFirst (v w : Nat) : (bumpResult v w).1 true = some (v + 1) := rfl

/-- The composition with the frame part at the second cell. -/
theorem bumpJoin (v w : Nat) : some w = some w := ((bumpResult v w).2.1 false).down.down

theorem bumpJoinRefl (v w : Nat) : (bumpResult v w).2.1 false = ⟨⟨rfl⟩⟩ := rfl

/-- The equality of the first cell of the part. -/
theorem bumpCell (v w : Nat) : some (v + 1) = some (v + 1) := (bumpResult v w).2.2.2.down

theorem bumpCellRefl (v w : Nat) : (bumpResult v w).2.2.2 = ⟨rfl⟩ := rfl

/-- The relation of the two responses of the machine of the implementation, from its
locality. -/
def bumpLocalAt (v w : Nat) :
    LocalStep (second w) (v, write (first v) true (v + 1)) (store.impl bump ((), both v w)) :=
  (bumpLocal (bothSep v w) ()).down

theorem bumpLocalWhole (v w : Nat) : (bumpLocalAt v w).whole false = some w := rfl

namespace Providers

private def parts : Bool → Container
  | false => Store
  | true => Bump

private def machines : (i : Bool) → Machine (parts i) Cells Unit
  | false => store
  | true => store.impl bump

private def specs : (i : Bool) → DepPoly ((parts i).runtime Cells Unit)
  | false => owns
  | true => bumps

private def proofs : (i : Bool) → Evidence (specs i) (machines i)
  | false => ownsEvidence
  | true => bumpDep.run ownsEvidence

private def locality : (i : Bool) → (machines i).Local (fun _ => Unit)
  | false => storeLocal
  | true => bumpLocal

private def server := Machine.copair machines
private def contract := DepPoly.sigmaRuntime specs

private def checked : Evidence contract server := Evidence.copair proofs
private def loc : server.Local (fun _ => Unit) := Machine.Local.copair locality

/-- The update from one summand is visible to the next request in the other. -/
theorem shared (v : Nat) :
    let program : Free (Container.sigma parts) Nat :=
      .request ⟨true, ()⟩ fun _ => .call (C := Container.sigma parts) ⟨false, Op.get true⟩
    server.run program (first v) = .inr (v+1, write (first v) true (v+1)) := rfl

theorem renamedFault :
    server.mapStop (fun _ => false) (⟨false, Op.get false⟩, first 0) = .inl false := rfl

theorem retained (v w : Nat) :
    let preserved : (server.mapStop (fun _ => false)).Local (fun b => PLift (b = false)) :=
      loc.mapStop _ (fun _ _ => ⟨rfl⟩)
    (preserved (bothSep v w) ⟨true, ()⟩).down.whole false = some w := rfl

def readAfterRename (v : Nat) : GetPost true v (.inr (v, first v)) :=
  (checked.mapStop (fun _ => false) (⟨false, Op.get true⟩, first v) ⟨v, rfl⟩).down

/-- Even if two stop tags collapse to one, the original tag and the ticket
chosen at admission remain available. -/
theorem stopReceipt (b : Bool) (ticket : Nat) :
    let m : Machine Bump Cells Bool := fun _ => .inl b
    let t : DepPoly (Bump.runtime Cells Bool) := ⟨fun _ => Nat, fun _ n _ => { k : Nat // k = n }⟩
    let ev : Evidence t m := fun _ n => ⟨n, rfl⟩
    let receipt := ev.mapStop (fun _ => ()) ((), first 0) ticket
    receipt.1.val = b ∧ receipt.2.val = ticket := ⟨rfl, rfl⟩

/-- Pass two separate frame witnesses to one saturated provider, and
decompose its reply back into the original nested receipts. -/
theorem associated (v w : Nat) :
    let top := fun _ : Cells => PUnit.{1}
    let toOne := (owns.frameAssoc top (Second w)).trans
      (DepPoly.frameMap (DepPoly.Map.id owns) (F' := top) (fun _ => ⟨⟩))
    let proof := Evidence.map toOne (ownsFramed top) (.put true 8, both v w)
      { px := { px := ⟨v, rfl⟩, sep := PRSA.idRight (first v), qx := ⟨⟩ },
        sep := bothSep v w, qx := ⟨rfl⟩ }
    proof.1 false = none ∧ proof.2.2.1 true = some 8 := ⟨rfl,rfl⟩

end Providers

theorem bumpLocalSame (v w : Nat) :
    store.impl bump ((), both v w) = .inr (v, (bumpLocalAt v w).whole) :=
  (bumpLocalAt v w).eq

/-! ### A loop with the frame -/

/-- One round, from the counter and the response of the call: the counter `0` exits, and the
counter `n + 1` continues with `n`. -/
def Round : Nat → Unit ⊕ (Nat × Cells) → (Unit × Cells) ⊕ (Nat × Cells) → Type
  | 0, .inr y, .inl z => PLift (y.2 = z.2)
  | 0, .inr _, .inr _ => Empty
  | 0, .inl _, _ => Empty
  | n + 1, .inr y, .inr x => PLift (n = x.1) × PLift (y.2 = x.2)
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
  | 0, .inr y, big, ⟨⟨s', σ', same⟩⟩, .inl _, r =>
      ⟨.inl ((), s'),
        @Eq.rec (Unit ⊕ Nat × Cells) (.inr (y.1, s')) (fun b _ => Round 0 b (.inl ((), s')))
          ⟨rfl⟩ big same.symm,
        ⟨rfl, Eq.rec (motive := fun q _ => Sep q s₂ s') σ' r.down⟩⟩
  | 0, .inr _, _, _, .inr _, r => r.elim
  | 0, .inl _, _, _, _, r => r.elim
  | n + 1, .inr y, big, ⟨⟨s', σ', same⟩⟩, .inr _, r =>
      ⟨.inr (n, s'),
        @Eq.rec (Unit ⊕ Nat × Cells) (.inr (y.1, s')) (fun b _ => Round (n + 1) b (.inr (n, s')))
          (⟨rfl⟩, ⟨rfl⟩) big same.symm,
        ⟨r.1.down.symm, Eq.rec (motive := fun q _ => Sep q s₂ s') σ' r.2.down⟩⟩
  | _ + 1, .inr _, _, _, .inl _, r => r.elim
  | _ + 1, .inl _, _, _, _, r => r.elim

/-- The body is local. -/
def bodyLocal (s₂ : Cells) : Rel.LocalBody body s₂ :=
  fun {s₁ s} σ n out₁ r =>
    roundLocal n (store.impl bump ((), s₁)) (store.impl bump ((), s)) (bumpLocal σ ()) out₁ r

/-- A run of two rounds from the part with the first cell: the counter `1`, and then `0`. -/
def twoRounds (v : Nat) :
    Loop body (1, first v) ((), write (write (first v) true (v + 1)) true (v + 1 + 1)) :=
  .next (a' := (0, write (first v) true (v + 1))) (⟨rfl⟩, ⟨rfl⟩) (.exit ⟨rfl⟩)

/-- The frame rule of the loop: the run from the two cells. -/
def twoRoundsFramed (v w : Nat) :
    (last : Cells) × Loop body (1, both v w) ((), last) ×
      Sep (write (write (first v) true (v + 1)) true (v + 1 + 1)) (second w) last :=
  Loop.frame (bodyLocal (second w)) (twoRounds v) (bothSep v w)

theorem loopLastFirst (v w : Nat) : (twoRoundsFramed v w).1 true = some (v + 1 + 1) := rfl

theorem loopLastSecond (v w : Nat) : (twoRoundsFramed v w).1 false = some w := rfl

theorem loopLength (v w : Nat) : (twoRoundsFramed v w).2.1.length = 2 := rfl

/-- The composition of the last part with the frame part at the second cell. -/
theorem loopJoin (v w : Nat) : some w = some w := ((twoRoundsFramed v w).2.2 false).down.down

theorem loopJoinRefl (v w : Nat) : (twoRoundsFramed v w).2.2 false = ⟨⟨rfl⟩⟩ := rfl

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
