import SonatinaExamples.StorageLoop.Compiler
import Sonatina.Core.Choice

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

def Input.sent (x : Input) : Mem := PMap.single 0 x.old
def Input.n (x : Input) : Nat := wrap256 (x.cd.word 0)
def Input.flag (x : Input) : Flag := if wrap256 (x.cd.word 32) = 0 then .inl () else .inr ()

theorem Input.bound (x : Input) : x.n < wordMod := Nat.mod_lt _ (by decide : 0 < wordMod)
theorem Input.owns (x : Input) : x.sent 0 ≠ none := fun eq => nomatch eq

def Input.allowed (x : Input) := Storage.permits fun q => x.sent q ≠ none ∧ x.frame q = none

abbrev entry (st : Nat → Nat) : Machine := ⟨0, [], World.entry st⟩

structure Program where
  Γ : Ctx Unit
  input : Lower.Input Γ
  term : Command L [T] Γ
  observe : Input → Result
  runs : ∀ x, Nonempty (term.eval relation (input.read x.cd) x.sent (observe x))

def loopProgram : Program :=
  ⟨_,Lower.wordFlag,count,fun x => result x.flag (writes x.n x.sent),
    fun x => ⟨path x.n x.bound x.flag x.sent x.owns⟩⟩

def rollbackProgram : Program :=
  ⟨_,closed,writeAbort .zero,fun _ => .inl (.inr ()),
    fun x => ⟨pathWriteAbort x.sent x.owns⟩⟩

def deadProgram : Program :=
  ⟨_,closed,abort,fun _ => .inl (.inr ()),fun _ => ⟨⟨⟨rfl⟩⟩⟩⟩

def lower (p : Program) :=
  Lower.compileRel compilePure compileEffect ⟨0,by decide⟩ p.input p.term

structure Artifact where
  source : Program
  code : List Opcode
  bytes : Nat
  peak : Nat
  gas : Option Nat
  valid : ∃ p, lower source = some p ∧ assemble p.fragment = some code ∧
    p.fragment.byteSize = bytes ∧ p.fragment.maxStack = peak ∧ p.gas = gas

def prepare (d : Program) : Option {a : Artifact // a.source = d} :=
  match h : lower d with
  | none => none
  | some p =>
    match e : assemble p.fragment with
    | none => none
    | some code =>
      some ⟨⟨d,code,p.fragment.byteSize,p.fragment.maxStack,p.gas,
        ⟨p,h,e,rfl,rfl,rfl⟩⟩,rfl⟩

def tests : Contextual.Tests Artifact Result :=
  ⟨Input,fun x a => a.source.observe x⟩

abbrev Eligible (base : Artifact) := Candidate tests base

def compile {base : Artifact} (pool : List (Eligible base)) (cost : Artifact → Nat) :=
  (Candidate.choose cost pool).winner.term.code

/-- Transport the complete local observation to the winner before invoking
its lowering proof. No information about the winner's syntax is needed. -/
private theorem selectedPath {base : Artifact} (c : Eligible base) (x : Input) {o : Result}
    (eq : base.source.observe x = o) :
    Nonempty (c.term.source.term.eval relation (c.term.source.input.read x.cd) x.sent o) := by
  have h : c.term.source.observe x = o := (c.correct x).symm.trans eq
  exact h ▸ c.term.source.runs x

private theorem success {base : Artifact} (c : Eligible base) (x : Input)
    (st : Nat → Nat) (ref : Storage.Refines x.whole st) {s : Mem}
    (eq : base.source.observe x = .inr (.inl (0 : Nat),s)) :
    ∃ g st' whole', Machine.EndsIn x.cd c.term.code x.allowed (entry st) g (.returned (beBytes 32 0) st' []) ∧
      Storage.Refines s st' ∧ Storage.Refines whole' st' ∧ Nonempty (PRSA.Sep s x.frame whole') ∧
      (∀ q, x.sent q = none → st' q = st q) := by
  obtain ⟨p,_,asm,_⟩ := c.term.valid
  obtain ⟨run⟩ := selectedPath c x eq
  obtain ⟨g,st',whole',_,ends,small,big,kept,_,sep⟩ :=
    p.framed framing asm x.cd x.split st ref
      (c.term.source.term.localEval localMachine ops _) run
  exact ⟨g,st',whole',ends.mono (Storage.permitsFrame x.split),small,big,sep,kept⟩

private theorem reverted {base : Artifact} (c : Eligible base) (x : Input)
    (st : Nat → Nat) (ref : Storage.Refines x.whole st)
    (eq : base.source.observe x = .inl (.inr ())) :
    ∃ g, Lower.Within c.term.gas g ∧ Machine.EndsIn x.cd c.term.code x.allowed (entry st) g (.reverted []) := by
  obtain ⟨p,_,asm,_,_,gas⟩ := c.term.valid
  obtain ⟨run⟩ := selectedPath c x eq
  obtain ⟨g,le,ends,_⟩ := p.framedAbort framing asm x.cd x.split st ref
    (c.term.source.term.localEval localMachine ops _) run rfl
  exact ⟨g,gas ▸ le,ends.mono (Storage.permitsFrame x.split)⟩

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
    ∃ whole', Storage.Refines whole' st' ∧ Nonempty (PRSA.Sep (writes x.n x.sent) x.frame whole')

/-- Data returned by the source proof, indexed by the actual terminal
observation. A rollback still carries the number of discarded source writes. -/
structure Ticket (x : Input) (st : Nat → Nat) (out : Outcome) where
  writes : Nat
  post : Expected x st out

def loopReady := (prepare loopProgram).get (by decide +kernel)
def rollbackReady := (prepare rollbackProgram).get (by decide +kernel)

section Countdown

variable (pool : List (Eligible loopReady.val)) (cost : Artifact → Nat)
  (x : Input) (st : Nat → Nat) (ref : Storage.Refines x.whole st)

include ref in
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
      success c x st ref (s := writes x.n x.sent) obs
    exact ⟨g,.returned (beBytes 32 0) dst [],ends,h,rfl,rfl,localRef _ _ (completed x h).2.2.down,
      kept,w,wholeRef,sep⟩
  | inr =>
    rw [h] at obs
    obtain ⟨g,_,ends⟩ := reverted c x st ref obs
    exact ⟨g,.reverted [],ends,h,rfl⟩

/-- Determinism transports the framed source receipt to any derivation of
the winner's terminal observation, independently of its gas or layout. -/
def receipt {g : Nat} {out : Outcome}
    (run : Machine.Ends x.cd (compile pool cost) (entry st) g out) : Ticket x st out := by
  have post : Expected x st out := by
    obtain ⟨_,_,ends,h⟩ := executes pool cost x st ref
    exact (ends.toEnds.det run).2 ▸ h
  cases out with
  | reverted => exact ⟨(rolled x post.1).val,post⟩
  | returned => exact ⟨(completed x post.1).2.1.writes,post⟩

/-- At either terminal observation the source loop exhausted the counter.
Its invariant records the sum of remaining iterations and completed writes. -/
theorem receiptWrites {g : Nat} {out : Outcome}
    (run : Machine.Ends x.cd (compile pool cost) (entry st) g out) :
    (receipt pool cost x st ref run).writes = x.n := by
  cases out with
  | reverted =>
    have h := (receipt pool cost x st ref run).post
    exact (Nat.zero_add _).symm.trans (rolled x h.1).property.1
  | returned =>
    have h := (receipt pool cost x st ref run).post
    exact (Nat.zero_add _).symm.trans (completed x h.1).2.1.total

include ref in
theorem runSelected :
    ∃ g out, Expected x st out ∧
      ∃ done : Machine.EndsIn x.cd (compile pool cost) x.allowed (entry st) g out,
        (receipt pool cost x st ref done.toEnds).writes = x.n := by
  obtain ⟨g,out,done,post⟩ := executes pool cost x st ref
  exact ⟨g,out,post,done,receiptWrites pool cost x st ref done.toEnds⟩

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
    (x : Input) (st : Nat → Nat) (ref : Storage.Refines x.whole st) :
    let c := (Candidate.choose cost pool).winner
    Nonempty (Container.Framed Rolled x.frame (.inl (.inr ()))) ∧
    ∃ g, Lower.Within c.term.gas g ∧ Machine.EndsIn x.cd c.term.code x.allowed (entry st) g (.reverted []) :=
  ⟨⟨rollbackReceipt x⟩,reverted _ x st ref
    (congrArg (fun p => p.observe x) rollbackReady.property)⟩

def paired : Program :=
  ⟨_,Lower.wordFlag,unrolled,loopProgram.observe,fun x =>
    (unroll ⟨x.n,x.flag,⟨⟩⟩ x.sent (loopProgram.observe x)).mp (loopProgram.runs x)⟩

/-- Failed lowering, oversized stacks and out-of-range immediates leave
the original assembled program as a selectable fallback. -/
def admit {base : Artifact} (p : Program)
    (law : ∀ x, base.source.observe x = p.observe x) : Option (Eligible base) := do
  let a ← prepare p
  return ⟨a.val,fun x => (law x).trans (congrArg (fun t => t.observe x) a.property.symm)⟩

def loopPool : List (Eligible loopReady.val) :=
  (admit paired (fun x => congrArg (fun t => t.observe x) loopReady.property)).toList

def rollbackPool : List (Eligible rollbackReady.val) :=
  (admit deadProgram (fun x => congrArg (fun t => t.observe x) rollbackReady.property)).toList

def loopCode := loopReady.val.code
def rollbackCode := rollbackReady.val.code
def deadCode := compile rollbackPool Artifact.bytes

/-- This raw assembly is deliberately outside the candidate carrier.
A clean stop cannot certify a preceding access to the retained slot. -/
def unsafeCode : List Opcode :=
  ((Lower.compileRel compilePure compileEffect ⟨0,by decide⟩ closed (writeAbort .one)).bind
    fun p => assemble p.fragment).get (by decide +kernel)

end Sonatina.Examples.StorageLoop
