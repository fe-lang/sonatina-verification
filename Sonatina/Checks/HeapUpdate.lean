import Sonatina.Resources.HeapMachine
import Sonatina.Checks.StateSeparation

/-! Lower a single owned-cell update to ordinary heap operations. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.HeapUpdate

open Prelude PRSA PRSA.Poly StateSeparation.HiddenRead
open Container.FixedProvider (actual withResult runWithResult)
open PRSA.Poly.Retain (keeps)
open Heap (outside protects avoids)

universe k v w
variable {K : Type k} {V : Type v}

private def writeBack (i : K) (y : V) : Container.Free (Heap.container K V) V :=
  .request (.store i y) fun _ => .pure y

/-- Only the key and the fixed update function are inputs to code generation. -/
def body (f : V → V) (i : K) : Container.Free (Heap.container K V) V :=
  .request (.load i) fun x => writeBack i (f x)

variable [DecidableEq K]

/-- Send one cell and receive that key back with the returned value. -/
abbrev update (K : Type k) (V : Type v) [DecidableEq K] : Poly (Heap K V) where
  Pre p := (i : K) × (old : V) × Heap.PointsTo i old p
  Post _ cmd p := (y : V) × Heap.PointsTo cmd.1 y p

def contract (K : Type k) [DecidableEq K] (f : V → V) : (update K V).Contract :=
  fun _ => { Pre := fun _ => Unit, Post := fun cmd _ d => PLift (d.2.1 = f cmd.2.1) }

variable {t t' F : Heap K V} {i : K} {old : V}

def emit (f : V → V) (s : (update K V).Issue t) := body f s.cmd.1

theorem sameCode (f : V → V) (s : (update K V).Issue t) (s' : (update K V).Issue t')
    (key : s.cmd.1 = s'.cmd.1) : emit f s = emit f s' :=
  congrArg (body f) key

omit [DecidableEq K] in
private theorem free {p r : Heap K V} (σ : Sep p r t) (h : p i = some old) : r i = none :=
  PMap.frameFree (σ i) fun e => nomatch e.symm.trans h

/-- The abstract operation updates the sent piece and reassembles it with the same frame. -/
def provider (f : V → V) : Container.Section (Container.sigma (update K V).signature) :=
  fun ⟨t, s⟩ =>
    let i := s.cmd.1
    let y := f s.cmd.2.1
    let own := s.cmd.2.2
    ⟨t.set i y, { received := s.sent.set i y
                  split := comm (PMap.setSep s.split i y (free s.split own.cell))
                  value := ⟨y, own.set y⟩ }⟩

def conforms (f : V → V) (F : Heap K V) :
    Container.Evidence (Container.DepPoly.sigma (keeps F (contract K f).framed)) (provider f) :=
  fun _ _ => ⟨rfl⟩

private theorem runAt (f : V → V) (h : t i = some old) :
    Heap.machine.run (body f i) t = .inr (f old, t.set i (f old)) :=
  (congrArg (fun c => Heap.afterLoad (fun x => writeBack i (f x)) c t) h).trans
    (congrArg (fun c => Heap.afterStore (fun _ => .pure (f old)) c (t.set i (f old))) h)

theorem missing (f : V → V) (h : t i = none) : Heap.machine.run (body f i) t = .inl () :=
  congrArg (fun c => Heap.afterLoad (fun x => writeBack i (f x)) c t) h

theorem execution (f : V → V) (s : (update K V).Issue t) :
    let d := (Free.call s).run (provider f)
    Heap.machine.run (emit f s) t = .inr (d.2.value.1, d.1) :=
  let own := s.cmd.2.2.cell
  runAt f ((Heap.frameCell (comm s.split) (free s.split own)).trans own)

variable {s : (update K V).Issue t}
  {D : (u : Heap K V) → (update K V).Reply s u → Type w}

/-- The proof names the source reply, including its split. The machine returns just data. -/
structure Result (f : V → V) (s : (update K V).Issue t)
    (D : (u : Heap K V) → (update K V).Reply s u → Type w) (out : Unit ⊕ (V × Heap K V)) where
  outEq : let d := (Free.call s).run (provider f); out = .inr (d.2.value.1, d.1)
  evidence : let d := (Free.call s).run (provider f); D d.1 d.2

/-- One proof for the actual machine path, its exact result and the caller's evidence. -/
def lower (f : V → V) (h : Free.Verified (keeps F (contract K f).framed) D (Free.call s)) :
    Container.FreeDep (outside F) (Result f s D) ((emit f s).thread t) :=
  let access := protects s h.parts.1.2 (emit f s) (runAt f s.cmd.2.2.cell)
  withResult (S := outside F) Heap.machine _ access ⟨execution f s, h.run (conforms f F)⟩

theorem runLower (f : V → V) (h : Free.Verified (keeps F (contract K f).framed) D (Free.call s)) :
    (lower f h).run (actual (outside F) Heap.machine) =
      ⟨execution f s, h.run (conforms f F)⟩ :=
  runWithResult (S := outside F) Heap.machine _
    (protects s h.parts.1.2 (emit f s) (runAt f s.cmd.2.2.cell)) _

/-! Change the retained cell and the runtime load independently. -/

def issue (n b : Nat) : (update Bool Nat).Issue (whole n b) :=
  { cmd := ⟨false, n, Heap.PointsTo.single false n⟩, split := split n b }

theorem vary (n b m c : Nat) :
    (emit Nat.succ (issue n b) = emit Nat.succ (issue m c)) ∧
    (Heap.machine.run (emit Nat.succ (issue n b)) (whole m c) =
      .inr (m + 1, (whole m c).set false (m + 1))) :=
  let same := sameCode Nat.succ (issue n b) (issue m c) rfl
  ⟨same, (congrArg (fun code => Heap.machine.run code (whole m c)) same).trans
    (execution _ (issue m c))⟩

structure Receipt (n b : Nat) (u : Heap Bool Nat) (d : (update Bool Nat).Reply (issue n b) u) where
  valEq : d.value.1 = n + 1
  frameEq : u true = some b
  tag : Nat

private def caller (n b : Nat) (record : Nat → Nat) :
    Free.Verified (keeps (kept b) (contract Bool Nat.succ).framed)
      (Receipt n b) (Free.call (issue n b)) :=
  .request ⟨(), _, idLeft _⟩ fun d post =>
    let vacant : d.2.received true = none := d.2.value.2.free (fun h => nomatch h)
    .pure ⟨post.down, Heap.frameCell (comm d.2.split) vacant, record d.2.value.1⟩

theorem recorded (n b : Nat) (record : Nat → Nat) :
    ((lower Nat.succ (caller n b record)).run (actual (outside (kept b)) Heap.machine)).evidence.tag =
      record (n + 1) :=
  congrArg (fun z => z.evidence.tag) (runLower Nat.succ (caller n b record))

/-! Either half of the lowering check can fail independently. -/

def peek (n b : Nat) : Container.Free (Heap.container Bool Nat) Nat :=
  .request (.load true) fun _ => emit Nat.succ (issue n b)

/-- Even agreement on the entire final heap cannot excuse reading the retained cell. -/
theorem hiddenRead (n b : Nat) :
    (Heap.machine.run (peek n b) (whole n b) =
      Heap.machine.run (emit Nat.succ (issue n b)) (whole n b)) ∧
    (Heap.machine.run (peek n b) (sent n) = .inl ()) ∧
    (Container.FreeDep (outside (kept b)) (Result Nat.succ (issue n b) (Receipt n b))
      ((peek n b).thread (whole n b)) → False) :=
  ⟨rfl, rfl, fun bad => nomatch bad.parts.1.down⟩

def skipStore : Container.Free (Heap.container Bool Nat) Nat :=
  .request (.load false) fun x => .pure (x + 1)

/-- All accesses are allowed and the value is right, but the owned cell is stale. -/
def droppedStore (n b : Nat) :
    PLift (Heap.machine.run skipStore (whole n b) = .inr (n + 1, whole n b)) ×
    Container.FreeDep (outside (kept b)) (fun _ => Unit) (skipStore.thread (whole n b)) ×
    PLift (Container.FreeDep (outside (kept b)) (Result Nat.succ (issue n b) (Receipt n b))
      (skipStore.thread (whole n b)) → False) :=
  ⟨⟨rfl⟩, avoids skipStore (split n b) (out := (n + 1, sent n)) rfl, ⟨fun bad => by
    have final := (bad.run (actual (outside (kept b)) Heap.machine)).outEq
    have hpair : (n + 1, whole n b) = (n + 1, (whole n b).set false (n + 1)) := Sum.inr.inj final
    have cells : some n = some (n + 1) := congrArg (fun p => p.2 false) hpair
    exact Nat.ne_of_lt (Nat.lt_succ_self n) (Option.some.inj cells)⟩⟩

end Sonatina.Checks.HeapUpdate
