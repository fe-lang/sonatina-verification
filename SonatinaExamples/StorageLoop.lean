import SonatinaExamples.StorageLoop.Compiler
import Backend.Evm.Lower
import Backend.Evm.Driver

/-! # Selecting a storage loop or rollback implementation

A candidate supplies a path on every admitted local heap. Its observation
includes the whole local result, distinguishing clean rollback from fault.
The selected path gives confinement on the target. Verification of the
source supplies the receipt for that same observation. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Typed

structure Input where
  cd : CallData
  old : Nat
  frame : Mem
  whole : Mem
  split : PRSA.Sep (PMap.single 0 old : Mem) frame whole
  grants : Access → Prop

def Input.sent (x : Input) : Mem := PMap.single 0 x.old
def Input.n (x : Input) : Nat := wrap256 (x.cd.word 0)
def Input.flag (x : Input) : Flag := if wrap256 (x.cd.word 32) = 0 then .inl () else .inr ()

theorem Input.bound (x : Input) : x.n < wordMod := Nat.mod_lt _ (by decide : 0 < wordMod)
theorem Input.owns (x : Input) : x.sent 0 ≠ none := fun eq => nomatch eq

/-- Ownership and the caller's write permission are independent requirements.
The same policy admits both the original and a write-free alternative. -/
def Input.allowed (x : Input) (a : Access) :=
  WordStorage.permits False (fun q => x.sent q ≠ none ∧ x.frame q = none) a ∧ x.grants a

theorem Input.permits (x : Input) (write : x.grants (.sstore 0)) (a : Access) (h : runtime.Allowed x.sent a) : x.allowed a := by
  refine ⟨WordStorage.permitsFrame (reads := False) x.split a h, ?_⟩
  cases a with
  | log => exact False.elim h
  | sload => exact h.1.elim
  | sstore q =>
    by_cases eq : q = 0
    · cases eq; exact write
    · exact (h (PMap.single_other (A := fun _ : Nat => Nat) eq x.old)).elim

abbrev entry (st : Nat → Nat) : Machine := ⟨0, [], World.entry st⟩

structure Program where
  Γ : Ctx Unit
  input : Lower.Input Γ
  term : Command L [T] Γ
  observe : Input → Result
  runs : ∀ x, Nonempty (term.eval relation (input.read x.cd) x.sent (observe x))
  checked : ∀ x : Input, Nonempty (Command.Verify ops spec (fun _ => Unit) term (input.read x.cd) x.sent)

def loopProgram : Program :=
  ⟨_,Lower.wordFlag,count,fun x => result x.flag (writes x.n x.sent),
    fun x => ⟨path x.n x.bound x.flag x.sent x.owns⟩,
    fun x => ⟨(verify (Heap.PointsTo.single 0 x.old) x.n x.bound x.flag).mapQ (fun _ _ => ())⟩⟩

def rollbackProgram : Program :=
  ⟨_,.empty,writeAbort .zero,fun _ => .inl (.inr ()),
    fun x => ⟨pathWriteAbort x.sent x.owns⟩,
    fun x => ⟨(verifyWriteAbort (Heap.PointsTo.single 0 x.old)).mapQ (fun _ _ => ())⟩⟩

def deadProgram : Program :=
  ⟨_,.empty,abort,fun _ => .inl (.inr ()),fun _ => ⟨⟨⟨rfl⟩⟩⟩,
    fun x => ⟨(verifyAbort x.sent).mapQ (fun _ _ => ())⟩⟩

def lower (p : Program) :=
  Lower.compileRel.{_,_,_,_,_,0} compilePure compileEffect ⟨0,by decide⟩ p.input p.term

def target : Driver.Target Program (Option Nat) where
  Lowered d := Lower.StateProgram.{_,_,_,_,_,0} runtime ops d.input d.term
  lower := lower
  fragment p := p.fragment
  gas p := p.gas

abbrev Artifact := Driver.Artifact target
abbrev prepare := target.prepare

/-- The comparison itself is restricted to calls that admit the source
write. Ownership alone cannot authorize a write in a static call. -/
def tests : Contextual.Tests Program Result :=
  ⟨{x : Input // x.grants (.sstore 0)},fun x p => p.observe x.val⟩

abbrev Eligible (base : Artifact) := Driver.Eligible tests base

def compile {base : Artifact} (pool : List (Eligible base)) (cost : Artifact → Nat) :=
  (Candidate.choose cost pool).winner.term.code

/-- Transport the complete local observation to the winner before invoking
its lowering proof. No information about the winner's syntax is needed. -/
private theorem selectedPath {base : Artifact} (c : Eligible base) (x : Input)
    (write : x.grants (.sstore 0)) {o : Result}
    (eq : base.source.observe x = o) :
    Nonempty (c.term.source.term.eval relation (c.term.source.input.read x.cd) x.sent o) := by
  have h : c.term.source.observe x = o := (c.correct ⟨x,write⟩).symm.trans eq
  exact h ▸ c.term.source.runs x

private theorem success {base : Artifact} (c : Eligible base) (x : Input)
    (st : Nat → Nat) (ref : WordStorage.Refines x.whole st) (write : x.grants (.sstore 0)) {s : Mem}
    (eq : base.source.observe x = .inr (.inl (0 : Nat),s)) :
    ∃ g st' whole', Machine.EndsIn x.cd c.term.code x.allowed (entry st) g (.returned (beBytes 32 0) st' []) ∧
      WordStorage.Refines s st' ∧ WordStorage.Refines whole' st' ∧ Nonempty (PRSA.Sep s x.frame whole') ∧
      (∀ q, x.sent q = none → st' q = st q) := by
  obtain ⟨p,_,asm,_⟩ := c.term.valid
  obtain ⟨run⟩ := selectedPath c x write eq
  obtain ⟨proof⟩ := c.term.source.checked x
  obtain ⟨g,w,whole',_,ends,small,big,kept,logs,_,sep⟩ :=
    p.framed framing asm x.cd x.split (World.entry st) ref proof run
  rw [logs (fun bad => bad)] at ends
  exact ⟨g,w.storage,whole',ends.mono (x.permits write),small,big,sep,
    fun q free => kept q (fun own => own free)⟩

private theorem reverted {base : Artifact} (c : Eligible base) (x : Input)
    (st : Nat → Nat) (ref : WordStorage.Refines x.whole st) (write : x.grants (.sstore 0))
    (eq : base.source.observe x = .inl (.inr ())) :
    ∃ g, Lower.Within c.term.gas g ∧ Machine.EndsIn x.cd c.term.code x.allowed (entry st) g (.reverted []) := by
  obtain ⟨p,_,asm,_,_,gas⟩ := c.term.valid
  obtain ⟨run⟩ := selectedPath c x write eq
  obtain ⟨proof⟩ := c.term.source.checked x
  obtain ⟨g,le,ends,_⟩ := p.framedAbort framing asm x.cd x.split (World.entry st) ref
    proof run (data := []) ⟨rfl,rfl⟩
  exact ⟨g,gas ▸ le,ends.mono (x.permits write)⟩

private abbrev caller (x : Input) (f : Mem) := PLift (f = x.frame)

private def provider (x : Input) : Container.Evidence (spec.frame (caller x)) machine :=
  Container.Evidence.frame (caller x) localMachine safe evidence

def certificate (x : Input) :=
  (verify (Heap.PointsTo.single 0 x.old) x.n x.bound x.flag).frame
    (F := caller x) x.split ⟨rfl⟩

/-- Recover the final value from the framed invariant. The small heap
extracted by verification and the one used by execution share the same
caller and the same whole, hence agree at the owned slot. -/
private def completed (x : Input) (ok : x.flag = .inl ()) :
    (s : Mem) × Progress x.old x.n 0 s × PLift (writes x.n x.sent 0 = some (finalWord x.old x.n)) := by
  have localPath := path x.n x.bound x.flag x.sent x.owns
  have eq : result x.flag (writes x.n x.sent) = .inr (.inl (0 : Nat),writes x.n x.sent) :=
    congrArg (fun f => result f (writes x.n x.sent)) ok
  rw [eq] at localPath
  obtain ⟨whole',sep,run⟩ := count.localEval localMachine ops _ x.split localPath
  obtain ⟨part,sep',h,_⟩ := (certificate x).run (provider x) run
  have free := PMap.frameFree (x.split 0) x.owns
  have cell := (Heap.frameCell (PRSA.comm sep) free).symm.trans
    ((Heap.frameCell (PRSA.comm sep') free).trans h.owns.cell)
  exact ⟨part,h,⟨cell.trans (congrArg some (h.final rfl))⟩⟩

private def rolled (x : Input) (bad : x.flag = .inr ()) :
    Receipt x.old x.n x.flag (.inl (.inr ())) := by
  have localPath := path x.n x.bound x.flag x.sent x.owns
  have eq : result x.flag (writes x.n x.sent) = .inl (.inr ()) :=
    congrArg (fun f => result f (writes x.n x.sent)) bad
  rw [eq] at localPath
  let big := count.localEval localMachine ops _ x.split localPath (fun e => nomatch e)
  exact ((certificate x).run (provider x) big).down

/-- A clean stop exposes no post-state. On return, even slots outside
both the local heap and the caller frame must retain their raw values. -/
def Expected (x : Input) (st : Nat → Nat) : Outcome → Prop
  | .reverted bytes => x.flag = .inr () ∧ bytes = []
  | .returned bytes st' logs => x.flag = .inl () ∧ bytes = beBytes 32 0 ∧ logs = [] ∧
    wrap256 (st' 0) = wrap256 (finalWord x.old x.n) ∧
    (∀ q, x.sent q = none → st' q = st q) ∧
    ∃ whole', WordStorage.Refines whole' st' ∧ Nonempty (PRSA.Sep (writes x.n x.sent) x.frame whole')

/-- Data returned by the source proof, indexed by the actual terminal
observation. A rollback still carries the number of discarded source writes. -/
structure Ticket (x : Input) (st : Nat → Nat) (out : Outcome) where
  writes : Nat
  post : Expected x st out

def loopReady := (prepare loopProgram).get (by decide +kernel)
def rollbackReady := (prepare rollbackProgram).get (by decide +kernel)

section Countdown

variable (pool : List (Eligible loopReady.val)) (cost : Artifact → Nat)
  (x : Input) (st : Nat → Nat) (ref : WordStorage.Refines x.whole st) (write : x.grants (.sstore 0))

include ref write in
private theorem executes :
    ∃ g out, Machine.EndsIn x.cd (compile pool cost) x.allowed (entry st) g out ∧
      Expected x st out := by
  let c := (Candidate.choose cost pool).winner
  have obs : loopReady.val.source.observe x = result x.flag (writes x.n x.sent) :=
    congrArg (fun p => p.observe x) loopReady.property
  cases h : x.flag with
  | inl =>
    rw [h] at obs
    obtain ⟨g,dst,w,ends,localRef,wholeRef,sep,kept⟩ :=
      success c x st ref write (s := writes x.n x.sent) obs
    exact ⟨g,.returned (beBytes 32 0) dst [],ends,h,rfl,rfl,localRef _ _ (completed x h).2.2.down,
      kept,w,wholeRef,sep⟩
  | inr =>
    rw [h] at obs
    obtain ⟨g,_,ends⟩ := reverted c x st ref write obs
    exact ⟨g,.reverted [],ends,h,rfl⟩

/-- Determinism transports the framed source receipt to any derivation of
the winner's terminal observation, independently of its gas or layout. -/
def receipt {g : Nat} {out : Outcome}
    (run : Machine.Ends x.cd (compile pool cost) (entry st) g out) : Ticket x st out := by
  have post : Expected x st out := by
    obtain ⟨_,_,ends,h⟩ := executes pool cost x st ref write
    exact (ends.toEnds.det run).2 ▸ h
  cases out with
  | reverted => exact ⟨(rolled x post.1).val,post⟩
  | returned => exact ⟨(completed x post.1).2.1.writes,post⟩

/-- At either terminal observation the source loop exhausted the counter.
Its invariant records the sum of remaining iterations and completed writes. -/
theorem receiptWrites {g : Nat} {out : Outcome}
    (run : Machine.Ends x.cd (compile pool cost) (entry st) g out) :
    (receipt pool cost x st ref write run).writes = x.n := by
  cases out with
  | reverted =>
    have h := (receipt pool cost x st ref write run).post
    exact (Nat.zero_add _).symm.trans (rolled x h.1).property.1
  | returned =>
    have h := (receipt pool cost x st ref write run).post
    exact (Nat.zero_add _).symm.trans (completed x h.1).2.1.total

include ref write in
theorem runSelected :
    ∃ g out, Expected x st out ∧
      ∃ done : Machine.EndsIn x.cd (compile pool cost) x.allowed (entry st) g out,
        (receipt pool cost x st ref write done.toEnds).writes = x.n := by
  obtain ⟨g,out,done,post⟩ := executes pool cost x st ref write
  exact ⟨g,out,post,done,receiptWrites pool cost x st ref write done.toEnds⟩

end Countdown

/-- The pre-rollback write is dead only under its admission. Executing
the framed verification discharges that admission on the actual caller. -/
def rollbackReceipt (x : Input) :
    Container.Framed Rolled x.frame (.inl (.inr ())) :=
  let proof := (verifyWriteAbort (Heap.PointsTo.single 0 x.old)).frame
    (F := caller x) x.split ⟨rfl⟩
  let run := (writeAbort .zero).localEval localMachine ops ⟨⟩ x.split
    (pathWriteAbort x.sent x.owns) (fun bad => nomatch bad)
  proof.run (provider x) run

theorem runRollback (pool : List (Eligible rollbackReady.val)) (cost : Artifact → Nat)
    (x : Input) (st : Nat → Nat) (ref : WordStorage.Refines x.whole st) (write : x.grants (.sstore 0)) :
    let c := (Candidate.choose cost pool).winner
    x.allowed (.sstore 0) ∧ Nonempty (Container.Framed Rolled x.frame (.inl (.inr ()))) ∧
    ∃ g, Lower.Within c.term.gas g ∧ Machine.EndsIn x.cd c.term.code x.allowed (entry st) g (.reverted []) :=
  ⟨x.permits write _ x.owns,⟨rollbackReceipt x⟩,reverted _ x st ref write
    (congrArg (fun p => p.observe x) rollbackReady.property)⟩

def paired : Program :=
  ⟨_,Lower.wordFlag,unrolled,loopProgram.observe,fun x =>
    (unroll ⟨x.n,x.flag,⟨⟩⟩ x.sent (loopProgram.observe x)).mp (loopProgram.runs x),
    fun x => ⟨(verifyUnrolled (verify (Heap.PointsTo.single 0 x.old) x.n x.bound x.flag)).mapQ
      (fun _ _ => ())⟩⟩

def loopPool : List (Eligible loopReady.val) :=
  (target.admit tests loopReady.property ⟨paired,fun _ => rfl⟩).toList

def rollbackPool : List (Eligible rollbackReady.val) :=
  (target.admit tests rollbackReady.property ⟨deadProgram,fun _ => rfl⟩).toList

def loopCode := loopReady.val.code
def rollbackCode := rollbackReady.val.code
def deadCode := compile rollbackPool (fun a => a.bytes)

/-- This raw assembly is deliberately outside the candidate carrier.
A clean stop cannot certify a preceding access to the retained slot. -/
def unsafeCode : List Opcode :=
  ((Lower.compileRel.{_,_,_,_,_,0} compilePure compileEffect ⟨0,by decide⟩ .empty (writeAbort .one)).bind
    fun p => assemble p.fragment).get (by decide +kernel)

end Sonatina.Examples.StorageLoop
