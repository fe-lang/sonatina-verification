import Sonatina.Sequent.Fuel
import Sonatina.Sequent.Verify
import Sonatina.Resources.HeapMachine

/-! # Local writes and rollback through loop and join boundaries -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.LoopFrame

open Prelude Sonatina.Sequent Sonatina.Binding

abbrev Word : Ty Unit := .base ()
abbrev Bit : Ty Unit := .sum .one .one

inductive Pure : Ty Unit → Ty Unit → Type where
  | literal (n : Nat) : Pure .one Word
  | predecessor : Pure Word (.sum .one Word)

inductive Op : Ty Unit → Ty Unit → Type where
  | store : Op (.tensor Bit Word) .one
  | revert : Op .one .zero

abbrev Lang : Sig := ⟨Unit, Pure, Op⟩
abbrev V : Unit → Type := fun _ => Nat

def ops : PureOp Lang V
  | _, _, .literal n, _ => n
  | _, _, .predecessor, Nat.zero => .inl ()
  | _, _, .predecessor, Nat.succ n => .inr n

abbrev Mem := Heap Bool Nat
abbrev Stop := Unit ⊕ Unit

def Bad : Stop → Type
  | .inl () => Unit
  | .inr () => Empty

private def address : Val V Bit → Bool
  | .inl _ => false
  | .inr _ => true

open Container

/-- The summed interface has ordinary heap requests and one explicit rollback. -/
private def parts : Bool → Container
  | false => Heap.container Bool Nat
  | true => ⟨Unit, fun _ => PEmpty⟩

private def providers : (tag : Bool) → Machine (parts tag) Mem Stop
  | false => Heap.machine.mapStop Sum.inl
  | true => fun _ => .inl (.inr ())

private def locality : (tag : Bool) → (providers tag).Local Bad
  | false => Heap.machineLocal.mapStop Sum.inl (fun _ _ => ())
  | true => fun _ _ => .inr ⟨⟨rfl⟩⟩

set_option backward.match.sparseCases false in
private def calls : Impl (Eff Lang V) (Container.sigma parts)
  | ⟨.store, x⟩ => Free.call (C := Container.sigma parts) ⟨false, Heap.Op.store (address x.1) x.2⟩
  | ⟨.revert, _⟩ => Free.call (C := Container.sigma parts) ⟨true, ()⟩

/-- A missing slot faults. Only the explicit abort produces a clean stop. -/
def machine : Machine (Eff Lang V) Mem Stop :=
  (Machine.copair providers).impl calls

def localMachine : machine.Local Bad :=
  Machine.Local.impl (m := Machine.copair providers) (Machine.Local.copair locality) calls

abbrev relation := ElgotModel.rel machine ops
abbrev executable := ElgotModel.fuel machine ops

def bit : Bool → Producer Lang Bit []
  | false => .inl .unit
  | true => .inr .unit

def abort {D} : Command Lang D [] := .perform .revert .unit .nil .absurd

def write {D} (k : Bool) (d : Command Lang D []) : Command Lang D [] :=
  .perform .store (.pair (bit k) .nil (.const (.literal 42))) .nil (.drop d)

def done : Command Lang [Word,.one] [] := .cut .unit .nil (.covar (.there .here))

/-- The skipped handler would fault on the small heap. -/
def handler : Consumer Lang .one [Word,.one] [] := .drop (write true done)

def rollback : Command Lang [Word,.one] [] := .join abort .nil handler

theorem deadHandler :
    Relational.Agree (rollback.eval relation ⟨⟩)
      ((abort (D := [Word,.one])).eval relation ⟨⟩) :=
  Command.performAbortJoin (LawfulElgotModel.rel machine ops) .revert .unit .nil handler ⟨⟩

/-- The counter is decremented, written into the owned slot and sent back
to the loop head. At zero control goes to the supplied exit. -/
private def round (finish : Command Lang [Word,.one] []) : Consumer Lang Word [Word,.one] [] :=
  .muTilde (.cut (.prim .predecessor .var) (.left .nil)
    (.caseSum (.drop finish) .nil
      (.muTilde (.perform .store (.pair (bit false) (.right .nil) .var)
        (.both .nil) (.drop (.cut .var (.left .nil) (.covar .here)))))))

def count (finish : Command Lang [Word,.one] []) : Command Lang [.one] [Word] :=
  .loop .var (.left .nil) (round finish)

def sent : Mem := PMap.single false 9
def frame : Mem := PMap.single true 77
def whole : Mem := frame.set false 9
def split : PRSA.Sep sent frame whole := PMap.singleSep false 9 frame rfl

def writes : Nat → Mem → Mem
  | 0, t => t
  | n+1, t => writes n (t.set false n)

theorem three :
    (count done).eval executable ⟨(3 : Nat),⟨⟩⟩ whole 4 =
      some (.inr (.inl (),writes 3 whole)) := rfl

theorem changed : writes 3 whole false = some 0 := rfl
theorem preserved : writes 3 whole true = some 77 := rfl

theorem clean :
    (count rollback).eval executable ⟨(3 : Nat),⟨⟩⟩ sent 4 = some (.inl (.inr ())) := rfl

theorem cleanWhole :
    (count rollback).eval executable ⟨(3 : Nat),⟨⟩⟩ whole 4 = some (.inl (.inr ())) := rfl

private theorem storeStep {s : Mem} (k : Val V Bit) (own : s (address k) ≠ none) (n : Nat) :
    machine (⟨.store,(k,n)⟩,s) = .inr ((),s.set (address k) n) := by
  have step : Machine.copair providers (⟨false, Heap.Op.store (address k) n⟩, s) =
      .inr ((),s.set (address k) n) := by
    change Sum.map Sum.inl id (Heap.storeOut (s (address k)) (s.set (address k) n)) = _
    cases h : s (address k) with
    | none => exact (own h).elim
    | some _ => rfl
  change (Free.resume (C := Container.sigma parts) (E := Stop) Free.pure
    (Machine.copair providers (⟨false, Heap.Op.store (address k) n⟩, s))).run
      (Machine.copair providers) = _
  rw [step]
  rfl

/-- Prepend the actual sequence of writes to either kind of exit. -/
def rounds (finish : Command Lang [Word,.one] [])
    {out : Relational.Out Mem Stop (ExitVal V [.one])} :
    (n : Nat) → (s : Mem) → s false ≠ none →
    finish.eval relation ⟨⟩ (writes n s) (Relational.pack (.inl out)) →
    (count finish).eval relation ⟨n,⟨⟩⟩ s out
  | 0, _, _, last => .exit last
  | n+1, s, own, last => by
    have keep : (s.set false n) false ≠ none := by
      rw [PMap.set_same]
      exact fun h => nomatch h
    refine .next (a' := (n,s.set false n)) ?_ (rounds finish n _ keep last)
    change Relational.resume (fun _ => Relational.ret (Sum.inl n))
      (machine (⟨.store,(Sum.inl (),n)⟩,s)) _
    rw [storeStep (.inl ()) own n]
    exact ⟨⟨rfl⟩⟩

/-- Every bound, every disjoint frame. A successful loop leaves the same
frame beside the heap obtained by all the writes on the sent portion. -/
def framed {s f t : Mem} (σ : PRSA.Sep s f t) (own : s false ≠ none) (n : Nat) :
    (whole' : Mem) × PRSA.Sep (writes n s) f whole' ×
      (count done).eval relation ⟨n,⟨⟩⟩ t (.inr (.inl (),whole')) :=
  (count done).localEval localMachine ops ⟨n,⟨⟩⟩ σ
    (rounds done (out := .inr (.inl (),writes n s)) n s own ⟨⟨rfl⟩⟩)

/-- The same lift through all iterations applies to the clean exit of a
nested join. It cannot be used for a fault on a missing slot. -/
def framedAbort {s f t : Mem} (σ : PRSA.Sep s f t) (own : s false ≠ none) (n : Nat) :
    (count rollback).eval relation ⟨n,⟨⟩⟩ t (.inl (.inr ())) :=
  (count rollback).localEval localMachine ops ⟨n,⟨⟩⟩ σ
    (rounds rollback (out := .inl (.inr ())) n s own
      ⟨.inl (.inr ()),⟨⟨rfl⟩⟩,⟨⟨rfl⟩⟩⟩) (fun bad => nomatch bad)

/-- Three writes and a stopping round. Pairing the four steps of the
framed run keeps its clean stop and lets us recover the exact path. -/
theorem groupedAbort :
    let path := framedAbort split (fun h => nomatch h) 3
    let iso := Loop.unrolling _ _ _
    Loop.length path = 4 ∧ Loop.length (iso.to path) = 2 ∧ iso.inv (iso.to path) = path :=
  ⟨rfl,rfl,(Loop.unrolling _ _ _).invTo _⟩

/-- A successful store has no observable post-state after rollback. -/
theorem rollbackOwned {s : Mem} (own : s false ≠ none)
    (out : Relational.Out Mem Stop (ExitVal V [.one])) :
    Nonempty ((write false abort).eval relation ⟨⟩ s out) ↔
      Nonempty ((abort (D := [.one])).eval relation ⟨⟩ s out) := by
  change Nonempty (Relational.resume (fun _ => (abort (D := [.one])).eval relation ⟨⟩)
    (machine (⟨.store,(Sum.inl (),(42 : Nat))⟩,s)) out) ↔ _
  rw [storeStep (.inl ()) own]
  exact Iff.rfl

theorem faultBeforeRevert :
    (write true (abort (D := [.one]))).eval executable ⟨⟩ sent 0 =
      some (.inl (.inl ())) := rfl

theorem faultDiffers :
    ¬ Relational.Agree ((write true abort).eval relation ⟨⟩)
      ((abort (D := [.one])).eval relation ⟨⟩) := by
  intro h
  obtain ⟨bad⟩ := (h sent (.inl (.inr ()))).mpr ⟨⟨⟨rfl⟩⟩⟩
  cases bad.down.down

/-! ## Checking a loop invariant against the primitive contract -/

open Relational

private def abortPost : Stop ⊕ (PEmpty × Mem) → Type
  | .inl (.inr ()) => Unit
  | .inl (.inl ()) => Empty
  | .inr (x, _) => PEmpty.elim x

set_option backward.match.sparseCases false in
/-- A store owns exactly its destination. Only an explicit abort may stop. -/
def spec : DepPoly ((Eff Lang V).runtime Mem Stop) where
  Pre
    | (⟨.store, x⟩, s) => (v : Nat) × Heap.PointsTo (address x.1) v s
    | (⟨.revert, _⟩, _) => Unit
  Post
    | (⟨.store, x⟩, _), _, .inr (_, t) => Heap.PointsTo (address x.1) x.2 t
    | (⟨.store, _⟩, _), _, .inl _ => Empty
    | (⟨.revert, _⟩, _), _, o => abortPost o

private def contracts : (tag : Bool) → DepPoly ((parts tag).runtime Mem Stop)
  | false => Heap.spec.mapStop Sum.inl
  | true => ⟨fun _ => Unit, fun _ _ => abortPost⟩

private def provided : (tag : Bool) → Evidence (contracts tag) (providers tag)
  | false => Heap.evidence.mapStop Sum.inl
  | true => fun _ _ => ()

/-- The store contract rules out the original fault even after the two
providers have acquired a shared stop type. -/
private def verifiedCalls : ImplDep spec (DepPoly.sigmaRuntime contracts) calls.thread := by
  intro req pre
  obtain ⟨⟨op, arg⟩, s⟩ := req
  cases op with
  | revert =>
    refine .request pre ?_
    intro o post
    cases o <;> exact .pure post
  | store =>
    refine .request pre ?_
    intro o post
    cases o with
    | inl => exact PEmpty.elim post.2
    | inr => exact .pure post.down

def evidence : Evidence spec machine :=
  verifiedCalls.run (Evidence.copair (m := providers) (t := contracts) provided)

def safe : ∀ req pre e, spec.Post req pre (.inl e) → Bad e → Empty := by
  intro req pre e post bad
  obtain ⟨⟨op, arg⟩, s⟩ := req
  cases op with
  | store => exact post
  | revert =>
    cases e with
    | inl => exact post
    | inr => exact bad

def rejectsFrame (pre : spec.Pre (⟨.store,(Sum.inr (), (42 : Nat))⟩, sent)) : Empty := by
  obtain ⟨v, h⟩ := pre
  exact nomatch h.cell

def noFrameWrite {tot : Bool} {Q : Out Mem Stop (ExitVal V [.one]) → Type} :
    Command.Verify ops spec tot Q (write true abort) ⟨⟩ sent → Empty
  | .perform pre _ _ => rejectsFrame pre

/-- With zero iterations the initial cell survives. Otherwise the last write is zero. -/
def finalWord : Nat → Nat
  | 0 => 9
  | _ + 1 => 0

/-- Track the number of writes as data, separately from the value in the cell. -/
structure Progress (initial left : Nat) (s : Mem) where
  writes : Nat
  total : left + writes = initial
  last : Nat
  owns : Heap.PointsTo false last s
  final : left = 0 → last = finalWord initial

def Written (n : Nat) : Out Mem Stop (ExitVal V [.one]) → Type
  | .inl _ => Empty
  | .inr (_, t) => Progress n 0 t

def Rolled (n : Nat) : Out Mem Stop (ExitVal V [.one]) → Type
  | .inl (.inr ()) => {ticks : Nat // 0 + ticks = n}
  | .inl (.inl ()) => Empty
  | .inr _ => Empty

/-- The final round chooses the exit. Every earlier round preserves the same invariant. -/
private def verifyCount (n : Nat) {finish : Command Lang [Word,.one] []}
    {Q : Out Mem Stop (ExitVal V [.one]) → Type}
    (exit : ∀ t, Progress n 0 t →
      Command.Verify ops spec false (D := [Word,.one]) (StepPost (Progress n) Q) finish ⟨⟩ t) :
    Command.Verify ops spec false Q (count finish) ⟨(n : Nat), ⟨⟩⟩ sent := by
  refine .loop (Progress n) ⟨0, rfl, 9, Heap.PointsTo.single false 9,
    fun h => congrArg finalWord h.symm⟩ ?_
  intro a s h
  refine .muTilde (.cut ?_)
  cases a with
  | zero => exact .inl (.drop (exit s h))
  | succ x =>
    refine .inr (.muTilde (.perform ⟨h.last, h.owns⟩ (fun _ bad => Empty.elim bad) ?_))
    intro _ t post
    exact .drop (.cut (.covar ⟨h.writes+1, (Nat.succ_add x h.writes).symm.trans h.total,
      x, post, fun hx => by rw [← h.total, Nat.succ_add]; exact hx⟩))

def verifyDone (n : Nat) :
    Command.Verify ops spec false (Written n) (count done) ⟨(n : Nat), ⟨⟩⟩ sent :=
  verifyCount n fun _ h => .cut (.covar h)

def verifyRollback (n : Nat) :
    Command.Verify ops spec false (Rolled n) (count rollback) ⟨(n : Nat), ⟨⟩⟩ sent := by
  refine verifyCount n fun t h =>
    .join (fun _ _ => Empty) (.perform () ?_ (fun _ _ _ => .absurd))
      (fun _ _ impossible => impossible.elim)
  intro e post
  cases e with
  | inl => exact Empty.elim post
  | inr => exact ⟨h.writes, h.total⟩

section Unroll

private abbrev top : Mem → Type := fun _ => PUnit

private def grouped (finish : Command Lang [Word,.one] []) : Command Lang [.one] [Word] :=
  .loop .var (.left .nil) (round finish).twice

private def groupedProof {tot : Bool} {finish : Command Lang [Word,.one] []}
    {Q : Out Mem Stop (ExitVal V [.one]) → Type} {ρ : Env V [Word]} :
    Command.Verify ops spec tot Q (count finish) ρ sent →
      Command.Verify ops spec tot Q (grouped finish) ρ sent
  | .loop inv entry step => .loop inv entry (Consumer.Verify.twice (body := round finish) step)
  | .loopCount inv n entry step =>
    .loopCount inv n entry (Consumer.Verify.twiceCount (body := round finish) step)

/-- Two steps share one invariant, and both disjoint extensions use the same
provider contract. The inner empty frame and the outer caller remain distinct. -/
private def groupReceipt {tot : Bool} {finish : Command Lang [Word,.one] []}
    {Q : Out Mem Stop (ExitVal V [.one]) → Type} {ρ : Env V [Word]}
    (proof : Command.Verify ops spec tot Q (count finish) ρ sent)
    {out : Out Mem Stop (ExitVal V [.one])}
    (path : (grouped finish).eval relation ρ whole out) :
    Framed (Framed Q PRSA.unit) frame out := by
  let saturated := (groupedProof proof).frame (F := top) (PRSA.idRight sent) ⟨⟩
  exact (saturated.frameIn split).run (Evidence.frame top localMachine safe evidence) path

/-- Two stores, then a successful exit in the first half of the last group. -/
theorem doubleSuccess :
    let run : (grouped done).eval relation ⟨(2 : Nat), ⟨⟩⟩ whole (.inr (.inl (), writes 2 whole)) :=
      .next (a' := ((0 : Nat), writes 2 whole))
        ⟨.inr (.inl (1 : Nat), whole.set false 1), ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩
        (.exit ⟨.inr (.inr (.inr (.inl ())), writes 2 whole), ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩)
    let receipt := groupReceipt (verifyDone 2) run
    receipt.1 true = none ∧ receipt.2.2.1 false = some 0 ∧ receipt.2.2.2.2.writes = 2 :=
  ⟨rfl, rfl, rfl⟩

/-- A stop in the nested join of the second half preserves the write count. -/
theorem doubleRollback :
    let run : (grouped rollback).eval relation ⟨(1 : Nat), ⟨⟩⟩ whole (.inl (.inr ())) :=
      .exit ⟨.inr (.inl (0 : Nat), writes 1 whole), ⟨⟨rfl⟩⟩,
        ⟨.inl (.inr ()), ⟨⟨rfl⟩⟩, ⟨⟨rfl⟩⟩⟩⟩
    (groupReceipt (verifyRollback 1) run).down.down.val = 1 := (rfl)

end Unroll

abbrev caller : Mem → Type := Heap.PointsTo true 77

def framedEvidence : Evidence (spec.frame caller) machine :=
  Evidence.frame caller localMachine safe evidence

/-- Recover the cells from the framed receipt for any final heap. -/
theorem receiptCells {initial : Nat} {t : Mem}
    (receipt : Framed (Written initial) frame (.inr (.inl (), t))) :
    t false = some (finalWord initial) ∧ t true = some 77 := by
  obtain ⟨part, sep, completed⟩ := receipt
  have own : Heap.PointsTo false (finalWord initial) part := completed.final rfl ▸ completed.owns
  exact ⟨(Heap.frameCell (PRSA.comm sep) (k := false) rfl).trans own.cell,
    (Heap.frameCell sep (own.free (k := true) (fun h => nomatch h))).trans rfl⟩

/-- Every finite path carries the write count. A successful path also
supplies the split at its actual final heap. -/
def doneReceipt {out : Out Mem Stop (ExitVal V [.one])} (n : Nat)
    (path : (count done).eval relation ⟨n, ⟨⟩⟩ whole out) :
    Framed (Written n) frame out :=
  let cert := (verifyDone n).frame (F := caller) split (Heap.PointsTo.single true 77)
  cert.run framedEvidence path

/-- A clean stop retains a dependent write count but exposes no final heap. -/
def rollbackReceipt {out : Out Mem Stop (ExitVal V [.one])} (n : Nat)
    (path : (count rollback).eval relation ⟨n, ⟨⟩⟩ whole out) :
    Framed (Rolled n) frame out :=
  let cert := (verifyRollback n).frame (F := caller) split (Heap.PointsTo.single true 77)
  cert.run framedEvidence path

theorem counted (n : Nat) {t : Mem}
    (path : (count done).eval relation ⟨n, ⟨⟩⟩ whole (.inr (.inl (), t))) :
    t false = some (finalWord n) ∧ t true = some 77 :=
  receiptCells (doneReceipt n path)

theorem threeCounts :
    let success := framed split (fun h => nomatch h) 3
    let stop := framedAbort split (fun h => nomatch h) 3
    success.1 false = some 0 ∧ success.1 true = some 77 ∧
    (doneReceipt 3 success.2.2).2.2.writes = 3 ∧ (rollbackReceipt 3 stop).down.val = 3 := by
  have cells := counted 3 (framed split (fun h => nomatch h) 3).2.2
  exact ⟨cells.1, cells.2, rfl, rfl⟩

private def store {D} (v : Nat) : Command Lang (.one :: D) [] :=
  .perform .store (.pair (bit false) .nil (.const (.literal v))) .nil (.covar .here)

/-- The join handler must receive the ownership witness established by the first write. -/
def writeTwice : Command Lang [.one] [] :=
  .join (store 42) .nil (.drop (store 84))

def Tagged : Out Mem Stop (ExitVal V [.one]) → Type
  | .inl _ => Empty
  | .inr (_, t) => Nat × Heap.PointsTo false 84 t

def freeTwice (tag : Nat) :
    FreeDep spec Tagged ((writeTwice.evalFree V ops ⟨trivial, trivial⟩ ⟨⟩).thread sent) :=
  .request ⟨(9 : Nat), Heap.PointsTo.single false 9⟩ fun res post => by
    cases res with
    | inl => exact Empty.elim post
    | inr =>
      refine .request ⟨(42 : Nat), post⟩ fun result updated => ?_
      cases result with
      | inl => exact Empty.elim updated
      | inr => exact .pure ⟨tag, updated⟩

def twiceRun :
    writeTwice.eval relation ⟨⟩ sent (machine.run (writeTwice.evalFree V ops ⟨trivial, trivial⟩ ⟨⟩) sent) :=
  writeTwice.freePath machine ops ⟨trivial, trivial⟩ ⟨⟩ sent

/-- The same requests and result may carry any tag. The whole receipt,
including the tag chosen by the source proof, survives the embedding. -/
theorem exactTag (tag : Nat) :
    (Command.Verify.ofFreeDep ops writeTwice ⟨trivial, trivial⟩ ⟨⟩ sent (freeTwice tag)).run
      evidence twiceRun = (freeTwice tag).run evidence :=
  Command.Verify.run_ofFreeDep ops writeTwice ⟨trivial, trivial⟩ ⟨⟩ sent (freeTwice tag) evidence twiceRun

/-- Projecting a joined proof back to the free tree retains the original
tag. Neither the final cell nor the syntax determines that tag. -/
theorem roundTrip (tag : Nat) :
    let h := Command.Verify.ofFreeDep ops writeTwice ⟨trivial, trivial⟩ ⟨⟩ sent (freeTwice tag)
    (h.toFreeDep ⟨trivial, trivial⟩).run evidence = (freeTwice tag).run evidence := by
  intro h
  exact (h.run_toFreeDep _ evidence twiceRun).trans (exactTag tag)

end Sonatina.Checks.LoopFrame
