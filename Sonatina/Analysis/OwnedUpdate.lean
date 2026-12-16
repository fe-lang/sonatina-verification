import Sonatina.Sequent.Heap

/-!
# Lowering an owned-cell update

The command captures the visible key and a pure producer on one input.
The owned cell, retained frame and source reply belong to its proof.
`useDecision` covers a single owned-cell update whose postcondition ignores
which grant admitted the call. Lowering multiple calls or changing an
admission on which the postcondition depends remains open.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Sequent.OwnedUpdate

open Prelude PRSA PRSA.Poly
open Container.FixedProvider (along actual withResult runWithResult)
open PRSA.Poly.Retain (keeps)

universe u w
variable {A : Ty Unit} {t t' F : Heap Nat Cell} {i : Nat}

/-- A call sends one typed cell and gets the same key back. -/
abbrev update (A : Ty Unit) : Poly (Heap Nat Cell) where
  Pre p := (i : Nat) × (x : Val HeapSig A) × Heap.PointsTo i ⟨A, x⟩ p
  Post _ cmd p := (y : Val HeapSig A) × Heap.PointsTo cmd.1 ⟨A, y⟩ p

/-- The admission is indexed by the visible key. The update consumes
the value read at runtime. -/
def contract (Grant : Nat → Type u) (f : Producer HeapSig A [A]) : (update A).Contract :=
  fun _ => { Pre := fun cmd => Grant cmd.1
             Post := fun cmd _ d => PLift (d.2.1 = f.run ⟨cmd.2.1, ⟨⟩⟩) }

private theorem free {p r : Heap Nat Cell} {x : Cell}
    (σ : Sep p r t) (h : p i = some x) : r i = none :=
  PMap.frameFree (σ i) fun e => nomatch e.symm.trans h

/-- The source provider changes the sent cell and rejoins the original frame. -/
def provider (f : Producer HeapSig A [A]) : Container.Section (Container.sigma (update A).signature) :=
  fun ⟨t, s⟩ =>
    let i := s.cmd.1
    let y := f.run ⟨s.cmd.2.1, ⟨⟩⟩
    let own := s.cmd.2.2
    ⟨t.set i ⟨A, y⟩, { received := s.sent.set i ⟨A, y⟩
                       split := comm (PMap.setSep s.split i ⟨A, y⟩ (free s.split own.cell))
                       value := ⟨y, own.set ⟨A, y⟩⟩ }⟩

abbrev spec (Grant : Nat → Type u) (f : Producer HeapSig A [A]) (F : Heap Nat Cell) :=
  Container.DepPoly.sigma (keeps F (contract Grant f).framed)

def conforms (Grant : Nat → Type u) (f : Producer HeapSig A [A]) (F : Heap Nat Cell) :
    Container.Evidence (spec Grant f F) (provider f) :=
  fun _ _ => ⟨rfl⟩

variable {Grant : Nat → Type u} (d : (i : Nat) → Dec (Grant i))

private def granted {G : Type u} : (check : Dec G) → G → {g // check = .yes g}
  | .yes g, _ => ⟨g, rfl⟩
  | .no no, old => (no old).elim

/-- At each reached issue, only the key determines the executable grant.
The source contract's `Post` ignores the grant. After specialization,
`along` asks for the fixed provider's exact reply under either admission,
so the existing split and continuation can be reused. -/
def useDecision (f : Producer HeapSig A [A]) (F : Heap Nat Cell)
    (p : Container.Section (Container.sigma (update A).signature)) :
    let S := along (spec Grant f F) p
    S.Map S :=
  fun q h => ⟨⟨(granted (d q.2.cmd.1) h.1).val, h.2⟩, fun _ eq => eq⟩

variable {p : Container.Section (Container.sigma (update A).signature)}
  {s : (update A).Issue t} {D : (u : Heap Nat Cell) → (update A).Reply s u → Type w}

/-- Rechecking a fixed path preserves its actual result witness, including
data computed from the admission in the original proof. -/
theorem runDecision (f : Producer HeapSig A [A])
    (h : Container.FreeDep (along (spec Grant f F) p)
      (fun z => D z.1 z.2) (Free.call s).toFree) :
    let e := actual (spec Grant f F) p
    (Container.FreeDep.mapSpec (useDecision d f F p) _ h).run e = h.run e :=
  Container.FreeDep.runMapSpec (useDecision d f F p) (actual (spec Grant f F) p) _ h

private def receive (f : Producer HeapSig A [A]) (key : Nat) :
    Consumer HeapSig .eff (.sum A .one) [.sum A .one] [] :=
  .caseSum
    (.muTilde (.cut f (.left .nil)
      (.dup (.perform HeapOp.store (.pair (.key key) (.right .nil) .var) (.left (.right .nil))
        (.drop (.cut (.inl .var) (.left .nil) (.covar .here)))))))
    (.muTilde (.cut (.inr .var) (.left .nil) (.covar .here)))

/-- Load the owned cell once. On success, duplicate the pure result for
the store and the return. The mismatch arm needs neither a store nor a copy. -/
def body (f : Producer HeapSig A [A]) (key : Nat) : Command HeapSig .eff [.sum A .one] [] :=
  .perform (HeapOp.load A) (.key key) .nil (receive f key)

/-- Admission and emitted command depend only on the visible key and
producer. A negative decision emits no command. -/
def compile (f : Producer HeapSig A [A]) (key : Nat) :
    Option (Grant key × Command HeapSig .eff [.sum A .one] []) :=
  match d key with
  | .yes permit => some (permit, body f key)
  | .no _ => none

/-- Every admitted path uses the compiler's decision, even when the
given verification consulted the provider to choose its own admission. -/
theorem atRequest (f : Producer HeapSig A [A])
    (h : Container.FreeDep (along (spec Grant f F) p)
      (fun z => D z.1 z.2) (Free.call s).toFree) :
    let checked := Container.FreeDep.mapSpec (useDecision d f F p) _ h
    compile d f s.cmd.1 = some (checked.parts.1.1, body f s.cmd.1) := by
  unfold compile
  rw [(granted (d s.cmd.1) h.parts.1.1).property]
  rfl

/-- The visible action includes refusal, the grant and the emitted program.
Only the key varies for a given policy and producer. -/
theorem sameCode {B : Type w} (project : (i : Nat) → Grant i → B)
    (f : Producer HeapSig A [A]) (s : (update A).Issue t) (s' : (update A).Issue t')
    (key : s.cmd.1 = s'.cmd.1) :
    let action := fun i => (compile d f i).map (fun z => (project i z.1, z.2))
    action s.cmd.1 = action s'.cmd.1 :=
  congrArg (fun i => (compile d f i).map (fun z => (project i z.1, z.2))) key

abbrev Output (A : Ty Unit) := ExitVal HeapSig [.sum A .one] × List Cell

def returned (x : Val HeapSig A) : Output A := (⟨.here, Sum.inl x⟩, [])

def emit (f : Producer HeapSig A [A]) (key : Nat) := (body f key).lower ⟨⟩

private theorem runAt (f : Producer HeapSig A [A]) {x : Val HeapSig A} (h : t i = some ⟨A, x⟩) :
    let y := f.run ⟨x, ⟨⟩⟩
    Heap.machine.run (emit f i) t = .inr (returned y, t.set i ⟨A, y⟩) := by
  let y := f.run ⟨x, ⟨⟩⟩
  let next : Heap Nat Cell := t.set i ⟨A, y⟩
  change Heap.afterLoad (fun c => lowerRequests ((receive f i).eval ⟨⟩ (Cell.read A c)) [])
    (t i) t = _
  rw [h]
  change Heap.machine.run (lowerRequests ((receive f i).eval ⟨⟩ (Cell.read A ⟨A, x⟩)) []) t = _
  rw [Cell.read_same]
  change Heap.afterStore (fun _ => .pure (returned y)) (t i) next = _
  rw [h]
  rfl

theorem missing (f : Producer HeapSig A [A]) (h : t i = none) :
    Heap.machine.run (emit f i) t = .inl () :=
  congrArg (fun c => Heap.afterLoad
    (fun x => lowerRequests ((receive f i).eval ⟨⟩ (Cell.read A x)) []) c t) h

theorem execution (f : Producer HeapSig A [A]) (s : (update A).Issue t) :
    let z := (Free.call s).run (provider f)
    Heap.machine.run (emit f s.cmd.1) t = .inr (returned z.2.value.1, z.1) :=
  let own := s.cmd.2.2.cell
  runAt f ((Heap.frameCell (comm s.split) (free s.split own)).trans own)

/-- The machine observation fixes the whole heap, return occurrence, value
and publication log. The receipt stays indexed by the source reply and split. -/
structure Result (f : Producer HeapSig A [A]) (s : (update A).Issue t)
    (D : (u : Heap Nat Cell) → (update A).Reply s u → Type w)
    (out : Unit ⊕ (Output A × Heap Nat Cell)) where
  outEq : let z := (Free.call s).run (provider f); out = .inr (returned z.2.value.1, z.1)
  evidence : let z := (Free.call s).run (provider f); D z.1 z.2

def link (f : Producer HeapSig A [A])
    (h : Free.Verified (keeps F (contract Grant f).framed) D (Free.call s)) :=
  Container.FreeDep.mapSpec (Container.FixedProvider.specialize (conforms Grant f F)) _ h

/-- The sent fragment suffices for the actual path. Protect the fixed
frame at every access and carry the caller's exact evidence. -/
def lower (f : Producer HeapSig A [A])
    (h : Free.Verified (keeps F (contract Grant f).framed) D (Free.call s)) :
    Container.FreeDep (Heap.outside F) (Result f s D) ((emit f s.cmd.1).thread t) :=
  let checked := Container.FreeDep.mapSpec (useDecision d f F (provider f)) _ (link f h)
  let access := Heap.protects s checked.parts.1.2 (emit f s.cmd.1) (runAt f s.cmd.2.2.cell)
  withResult (S := Heap.outside F) Heap.machine _ access
    ⟨execution f s, checked.run (actual (spec Grant f F) (provider f))⟩

theorem runLower (f : Producer HeapSig A [A])
    (h : Free.Verified (keeps F (contract Grant f).framed) D (Free.call s)) :
    let checked := Container.FreeDep.mapSpec (useDecision d f F (provider f)) _ (link f h)
    compile d f s.cmd.1 = some (checked.parts.1.1, body f s.cmd.1) ∧
    (lower d f h).run (actual (Heap.outside F) Heap.machine) =
      ⟨execution f s, h.run (conforms Grant f F)⟩ := by
  refine ⟨atRequest d f (link f h), ?_⟩
  unfold lower
  rw [runWithResult]
  exact congrArg (fun z => Result.mk (f := f) (s := s) (D := D) (execution f s) z)
    ((runDecision d f (link f h)).trans
      (Container.FixedProvider.runSpecialize (conforms Grant f F) _ h))

end Sonatina.Sequent.OwnedUpdate
