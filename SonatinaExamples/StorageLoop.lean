import SonatinaExamples.StorageLoop.Compiler
import Backend.Evm.Lower
import Backend.Evm.Driver

/-! # Selecting a storage loop or rollback implementation

Each admitted call compares safety and all finite outcomes independently.
Termination comes from the source's decreasing counter. The selected
command inherits its finite run and supplies its own safety derivation.
-/

set_option autoImplicit false
namespace Sonatina.Examples.StorageLoop

open Prelude Sonatina.Sequent Sonatina.Typed

structure Input where
  cd : CallData
  old : Nat
  frame : Mem
  whole : Mem
  split : PRSA.Sep (PMap.single 0 old : Mem) frame whole
  grants : Access → Prop
  present : cd.present = true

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
  | log | tload | tstore | selfbalance | query | external => exact False.elim h
  | sload => exact h.1.elim
  | sstore q =>
    by_cases eq : q = 0
    · cases eq; exact write
    · exact (h (PMap.single_other (A := fun _ : Nat => Nat) eq x.old)).elim

abbrev entry (st : Nat → Nat) : Machine := ⟨0, [], World.entry st⟩

abbrev Term (Γ : Ctx Unit) := ScopedCmd L Γ [T]

variable {Γ : Ctx Unit}

private abbrev live (d : Command L Γ [T]) : Term Γ := .full d
abbrev stopped (d : Command L Γ []) : Term Γ := ⟨[],abortIn,d⟩

private abbrev Verified (tot : Bool) (Q : Result → Type) (d : Term Γ) :=
  Command.VerifyIn ops spec tot d.thin Q d.term

def target (input : Lower.Input Γ) : Typed.Driver.Target (Term Γ) (Option Nat) where
  Lowered d := Lower.StateProgram.{_,_,_,_,_,0} runtime ops input d.term Lower.outputs d.thin
  lower d := Lower.compileToExceptIn.{_,_,_,_,_,0} compilePure compileEffect ⟨0,by decide⟩ input d.thin d.term (.word,⟨⟩)
  fragment p := p.fragment
  gas p := p.gas

abbrev Artifact (input : Lower.Input Γ) := Typed.Driver.Artifact (target input)
abbrev prepare (d : Command L [T,Bit] [T]) := (target Lower.wordFlag).prepare (live d)

/-- A stop carries no heap. A normal exit exposes only the requested cell,
including whether it was present in the local footprint. -/
def observes (q : Nat) (run : Result → Type) (view : SlotResult) : Prop :=
  ∃ o, Nonempty (run o) ∧ project q o = view

/-- Calls admit the source write. Each slot is a separate experiment.
Even a command with no finite run must justify its storage permissions. -/
def tests (input : Lower.Input Γ) : Contextual.Tests (Term Γ) (Prop × (SlotResult → Prop)) where
  Test := {x : Input // x.grants (.sstore 0)} × Nat
  observe test d :=
    let x := test.1.val
    let ρ := input.read x.cd
    (Nonempty (Verified false (fun _ => Unit) d ρ x.sent),
      observes test.2 (d.eval relation ρ x.sent))
  Rel a b := (a.1 ↔ b.1) ∧ ∀ view, a.2 view ↔ b.2 view
  refl _ := ⟨Iff.rfl,fun _ => Iff.rfl⟩
  symm h := ⟨h.1.symm,fun o => (h.2 o).symm⟩
  trans h k := ⟨h.1.trans k.1,fun o => (h.2 o).trans (k.2 o)⟩

private theorem observes.congr {r t : Result → Type}
    (h : ∀ o, Nonempty (r o) ↔ Nonempty (t o)) (q : Nat) (view : SlotResult) :
    observes q r view ↔ observes q t view := by
  constructor
  · rintro ⟨o,path,eq⟩; exact ⟨o,(h o).mp path,eq⟩
  · rintro ⟨o,path,eq⟩; exact ⟨o,(h o).mpr path,eq⟩

private theorem observes.summary {d : Term Γ} {ρ : Env V Γ} {s : Mem}
    {old n : Nat} {b : Flag} (h : Verified true (Summary old n b) d ρ s)
    (q : Nat) (view : SlotResult) :
    observes q (d.eval relation ρ s) view ↔ view = finalView old n b q := by
  constructor
  · rintro ⟨o,⟨path⟩,rfl⟩
    exact (h.run evidence path).down q
  · rintro rfl
    obtain ⟨o,path,post⟩ := h.total evidence
    exact ⟨o,⟨path⟩,post.down q⟩

/-- Two projections of a candidate must refer to the very same output.
Increase the fuel of both finite runs to a common amount. -/
private theorem sameRun {d : Term Γ} {ρ : Env V Γ} {s : Mem} {a b : Result}
    (h : Nonempty (d.eval relation ρ s a)) (k : Nonempty (d.eval relation ρ s b)) : a = b := by
  obtain ⟨i,hi⟩ := (d.term.relIffFuelIn machine ops d.thin ρ s a).mp h
  obtain ⟨j,hj⟩ := (d.term.relIffFuelIn machine ops d.thin ρ s b).mp k
  let run := d.eval (ElgotModel.fuel machine ops) ρ
  exact Option.some.inj ((run.stable (Nat.le_add_right i j) hi).symm.trans
    (run.stable (Nat.le_add_left j i) hj))

variable {input : Lower.Input Γ}

abbrev Eligible (base : Artifact input) := Typed.Driver.Eligible (tests input) base

def compile {base : Artifact input} (pool : List (Eligible base)) (cost : Artifact input → Nat) :=
  (Candidate.choose cost pool).winner.term.code

private def safety {d : Term Γ} {ρ : Env V Γ} {s : Mem} {Q : Result → Type}
    (h : Verified true Q d ρ s) :
    Verified false (fun _ => Unit) d ρ s :=
  h.weaken.mapQ (fun _ _ => ())

/-- Transport both premises of the lowering theorem to an arbitrary
winner. Neither the winner's syntax nor a counter for it is required. -/
private theorem selected {base : Artifact input} {d : Term Γ}
    (c : Eligible base) (eq : base.source = d) (x : Input)
    (write : x.grants (.sstore 0)) {Q : Result → Type} {o : Result}
    (h : Verified true Q d (input.read x.cd) x.sent)
    (path : d.eval relation (input.read x.cd) x.sent o) :
    Nonempty (Verified false (fun _ => Unit) c.term.source (input.read x.cd) x.sent) ∧
    ∃ o', Nonempty (c.term.source.eval relation (input.read x.cd) x.sent o') ∧
      ∀ q, project q o' = project q o := by
  cases eq
  have cell (q : Nat) : observes q (c.term.source.eval relation (input.read x.cd) x.sent)
      (project q o) :=
    ((c.correct (⟨x,write⟩,q)).2 _).mp ⟨o,⟨path⟩,rfl⟩
  obtain ⟨y,done,_⟩ := cell 0
  refine ⟨(c.correct (⟨x,write⟩,0)).1.mp ⟨safety h⟩,y,done,?_⟩
  intro q
  obtain ⟨z,run,ok⟩ := cell q
  exact (congrArg (project q) (sameRun done run)).trans ok

private theorem reverted {base : Artifact input} {d : Term Γ}
    (c : Eligible base) (eq : base.source = d) (x : Input)
    (st : Nat → Nat) (ref : WordStorage.Refines x.whole st) (write : x.grants (.sstore 0))
    {Q : Result → Type} (h : Verified true Q d (input.read x.cd) x.sent)
    (path : d.eval relation (input.read x.cd) x.sent (.inl (.inr ()))) :
    ∃ g, Lower.Within c.term.gas g ∧ Machine.EndsIn x.cd c.term.code x.allowed (entry st) g (.reverted []) := by
  obtain ⟨p,_,asm,_,_,gas⟩ := c.term.assembled
  obtain ⟨⟨proof⟩,o,⟨run⟩,same⟩ := selected c eq x write h path
  have he := same 0
  cases o with
  | inr => cases he
  | inl e =>
    have eq : e = .inr () := Sum.inl.inj he
    cases eq
    obtain ⟨g,le,ends,_⟩ := (p.toProgram asm).framedAbort framing x.cd x.split (World.entry st) ⟨ref,x.present⟩
      proof run (data := []) ⟨rfl,rfl⟩
    exact ⟨g,gas ▸ le,ends.mono (x.permits write)⟩

private abbrev caller (x : Input) (f : Mem) := PLift (f = x.frame)

private def provider (x : Input) : Container.Evidence (spec.frame (caller x)) machine :=
  Container.Evidence.frame (caller x) localMachine safe evidence

private def localProof (x : Input) :=
  verify (Heap.PointsTo.single 0 x.old) x.n x.bound x.flag

def certificate (x : Input) := (localProof x).frame (F := caller x) x.split ⟨rfl⟩

/-- Run the framed proof on the lift of the very same local computation.
On return the split identifies the post-state of the owned cell. On
rollback the receipt records the number of discarded writes. -/
private def paid (x : Input) : (o : Result) ×
    count.eval relation ⟨x.n,x.flag,⟨⟩⟩ x.sent o × Receipt x.old x.n x.flag o := by
  obtain ⟨out,path,post⟩ := (localProof x).total evidence
  cases out with
  | inl e =>
    cases e with
    | inl => exact Empty.elim post
    | inr =>
      have big := count.localEval localMachine ops _ x.split path (fun bad => nomatch bad)
      exact ⟨_,path,((certificate x).run (provider x) big).down⟩
  | inr z =>
    obtain ⟨_,_,big⟩ := count.localEval localMachine ops _ x.split path
    obtain ⟨_,_,progress,ok⟩ := (certificate x).run (provider x) big
    -- At exit both proofs identify the same singleton cell. Retain the
    -- framed write count on the exact heap passed to the winner.
    have same := (post.1.final rfl).trans (progress.final rfl).symm
    have owns : Heap.PointsTo 0 progress.last z.2 := same ▸ post.1.owns
    exact ⟨_,path,⟨progress.remaining,progress.writes,progress.total,progress.last,owns,progress.final⟩,ok⟩

private def Receipt.ticks {old n : Nat} {b : Flag} : {o : Result} → Receipt old n b o → Nat
  | .inl (.inl ()), r => Empty.elim r
  | .inl (.inr ()), r => r.val
  | .inr _, r => r.1.writes

private theorem Receipt.exhausted {old n : Nat} {b : Flag} : {o : Result} →
    (r : Receipt old n b o) → r.ticks = n
  | .inl (.inl ()), r => Empty.elim r
  | .inl (.inr ()), r => (Nat.zero_add _).symm.trans r.property.1
  | .inr _, r => (Nat.zero_add _).symm.trans r.1.total

/-- A clean stop exposes no post-state. On return, even slots outside
both the local heap and the caller frame must retain their raw values. -/
def Expected (x : Input) (st : Nat → Nat) : Outcome → Prop
  | .reverted bytes => x.flag = .inr () ∧ bytes = []
  | .returned bytes st' logs _ _ => x.flag = .inl () ∧ bytes = beBytes 32 0 ∧ logs = [] ∧
    wrap256 (st' 0) = wrap256 (finalWord x.old x.n) ∧
    (∀ q, x.sent q = none → st' q = st q) ∧
    ∃ whole', WordStorage.Refines whole' st' ∧
      Nonempty (PRSA.Sep (PMap.single 0 (finalWord x.old x.n) : Mem) x.frame whole')

/-- Data returned by the source proof, indexed by the actual terminal
observation. A rollback still carries the number of discarded source writes. -/
structure Ticket (x : Input) (st : Nat → Nat) (out : Outcome) where
  writes : Nat
  post : Expected x st out

def loopReady := (prepare count).toOption.get (by decide +kernel)
def rollbackReady := ((target .empty).prepare (stopped (writeAbort .zero))).toOption.get (by decide +kernel)

section Countdown

variable (pool : List (Eligible loopReady.val)) (cost : Artifact Lower.wordFlag → Nat)
  (x : Input) (st : Nat → Nat) (ref : WordStorage.Refines x.whole st) (write : x.grants (.sstore 0))

include ref write in
private theorem executes :
    ∃ g out, Machine.EndsIn x.cd (compile pool cost) x.allowed (entry st) g out ∧
      Expected x st out := by
  let c := (Candidate.choose cost pool).winner
  obtain ⟨o,path,ticket⟩ := paid x
  cases o with
  | inl e =>
    cases e with
    | inl => exact Empty.elim ticket
    | inr =>
      obtain ⟨g,_,ends⟩ := reverted c loopReady.property x st ref write (localProof x) path
      exact ⟨g,.reverted [],ends,ticket.property.2,rfl⟩
  | inr z =>
    obtain ⟨progress,⟨ok,hz⟩⟩ := ticket
    obtain ⟨p,_,asm,_⟩ := c.term.assembled
    obtain ⟨⟨proof⟩,o,⟨run⟩,same⟩ := selected c loopReady.property x write (localProof x) path
    cases o with
    | inl => exact nomatch same 0
    | inr y =>
      obtain ⟨g,w,whole',_,ends,small,big,kept,logs,_,⟨sep⟩⟩ :=
        p.framed framing asm x.cd x.split (World.entry st) ⟨ref,x.present⟩ proof run
      have cell (q : Nat) : (y.1,y.2 q) = (z.1,z.2 q) := Sum.inr.inj (same q)
      have exitEq := congrArg Prod.fst (cell 0)
      change y.1 = z.1 at exitEq
      rw [logs (fun bad => bad), ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h), exitEq, hz] at ends
      have localFinal : Heap.PointsTo 0 (finalWord x.old x.n) z.2 :=
        progress.final rfl ▸ progress.owns
      have final : Heap.PointsTo 0 (finalWord x.old x.n) y.2 := fun q =>
        ⟨⟨(congrArg Prod.snd (cell q)).trans (localFinal q).down.down⟩⟩
      exact ⟨g,.returned (beBytes 32 0) w.storage [],ends.mono (x.permits write),ok,rfl,rfl,
        small.1 _ _ final.cell,fun q free => kept (fun _ h => h) q (fun own => own free),whole',big.1,
        ⟨PRSA.resp final (PRSA.eqvRefl _) (PRSA.eqvRefl _) sep⟩⟩

/-- Determinism transports the framed source receipt to any derivation of
the winner's terminal observation, independently of its gas or layout. -/
def receipt {g : Nat} {out : Outcome}
    (run : Machine.Ends x.cd (compile pool cost) (entry st) g out) : Ticket x st out := by
  have post : Expected x st out := by
    obtain ⟨_,_,ends,h⟩ := executes pool cost x st ref write
    exact (ends.toEnds.det run).2 ▸ h
  exact ⟨(paid x).2.2.ticks,post⟩

/-- At either terminal observation the source loop exhausted the counter.
Its invariant records the sum of remaining iterations and completed writes. -/
theorem receiptWrites {g : Nat} {out : Outcome}
    (run : Machine.Ends x.cd (compile pool cost) (entry st) g out) :
    (receipt pool cost x st ref write run).writes = x.n :=
  (paid x).2.2.exhausted

include ref write in
theorem runSelected :
    ∃ g out, Expected x st out ∧
      ∃ done : Machine.EndsIn x.cd (compile pool cost) x.allowed (entry st) g out,
        (receipt pool cost x st ref write done.toEnds).writes = x.n := by
  obtain ⟨g,out,done,post⟩ := executes pool cost x st ref write
  exact ⟨g,out,post,done,receiptWrites pool cost x st ref write done.toEnds⟩

end Countdown

/-- A total proof of the store supplies the run, and its postcondition
rules out a fault or a normal return. -/
private def clean (x : Input) : (writeAbort .zero).evalIn relation abortIn ⟨⟩ x.sent (.inl (.inr ())) := by
  obtain ⟨o,path,post⟩ := (verifyWriteAbort (Heap.PointsTo.single 0 x.old)).total evidence
  cases o with
  | inl e => cases e with
    | inl => exact Empty.elim post
    | inr => exact path
  | inr => exact Empty.elim post

def rollbackReceipt (x : Input) :
    Container.Framed Rolled x.frame (.inl (.inr ())) :=
  let proof := (verifyWriteAbort (Heap.PointsTo.single 0 x.old)).frame
    (F := caller x) x.split ⟨rfl⟩
  let run := (writeAbort .zero).localEvalIn localMachine ops abortIn ⟨⟩ x.split
    (clean x) (fun bad => nomatch bad)
  proof.run (provider x) run

theorem runRollback (pool : List (Eligible rollbackReady.val)) (cost : Artifact .empty → Nat)
    (x : Input) (st : Nat → Nat) (ref : WordStorage.Refines x.whole st) (write : x.grants (.sstore 0)) :
    let c := (Candidate.choose cost pool).winner
    x.allowed (.sstore 0) ∧ Nonempty (Container.Framed Rolled x.frame (.inl (.inr ()))) ∧
    ∃ g, Lower.Within c.term.gas g ∧ Machine.EndsIn x.cd c.term.code x.allowed (entry st) g (.reverted []) :=
  ⟨x.permits write _ x.owns,⟨rollbackReceipt x⟩,reverted _ rollbackReady.property x st ref write
    (verifyWriteAbort (Heap.PointsTo.single 0 x.old)) (clean x)⟩

private def pairCandidate : Candidate (tests Lower.wordFlag) (live count) :=
  ⟨live unrolled,fun call =>
    let x := call.1.val
    let h := localProof x
    ⟨⟨fun _ => ⟨safety (d := live unrolled) (verifyUnrolled h)⟩,fun _ => ⟨safety (d := live count) h⟩⟩,
      observes.congr (unroll (Lower.inputs x.cd) x.sent) call.2⟩⟩

def loopPool : List (Eligible loopReady.val) :=
  ((target Lower.wordFlag).admit (tests _) loopReady.property pairCandidate).toOption.toList

/-- Agreement is proved cell by cell using both total specifications.
Only the source verification counts the discarded intermediate writes. -/
def collapseCandidate : Candidate (tests Lower.wordFlag) (live count) :=
  ⟨live collapsed,fun call =>
    let x := call.1.val
    let original := localProof x
    let alt := verifyCollapsed (Heap.PointsTo.single 0 x.old) x.n x.bound x.flag
    let src := original.mapQ (fun _ h => Receipt.summary h)
    ⟨⟨fun _ => ⟨safety (d := live collapsed) alt⟩,fun _ => ⟨safety (d := live count) original⟩⟩,
      fun v => (observes.summary (d := live count) src call.2 v).trans (observes.summary (d := live collapsed) alt call.2 v).symm⟩⟩

def collapsePool : List (Eligible loopReady.val) :=
  ((target Lower.wordFlag).admit (tests _) loopReady.property collapseCandidate).toOption.toList ++ loopPool

/-- The local effect of an authorized write is unobservable after rollback. -/
private theorem erase (x : Input) (o : Result) :
    Nonempty ((writeAbort .zero).evalIn relation abortIn ⟨⟩ x.sent o) ↔
    Nonempty (abort.evalIn relation abortIn ⟨⟩ x.sent o) := by
  change Nonempty (Relational.resume (fun _ => abort.evalIn relation abortIn ⟨⟩)
    (machine (⟨.inl .store,((0 : Nat),(1 : Nat))⟩,x.sent)) o) ↔ _
  rw [storeStep _ _ x.owns]
  exact Iff.rfl

def rollbackPool : List (Eligible rollbackReady.val) :=
  ((target .empty).admit (tests _) rollbackReady.property ⟨stopped abort,fun call =>
    let x := call.1.val
    ⟨⟨fun _ => ⟨safety (d := stopped abort) (verifyAbort x.sent)⟩,
      fun _ => ⟨safety (d := stopped (writeAbort .zero)) (verifyWriteAbort (Heap.PointsTo.single 0 x.old))⟩⟩,
      observes.congr (erase x) call.2⟩⟩).toOption.toList

def loopCode := loopReady.val.code
def rollbackCode := rollbackReady.val.code
def deadCode := compile rollbackPool (fun a => a.bytes)

/-- This raw assembly is deliberately outside the candidate carrier.
A clean stop cannot certify a preceding access to the retained slot. -/
def unsafeCode : List Opcode :=
  ((Lower.compileToExcept.{_,_,_,_,_,0} compilePure compileEffect ⟨0,by decide⟩ .empty (writeAbort .one) ⟨⟩).bind
    fun p => assembleExcept p.fragment).toOption.get (by decide +kernel)

end Sonatina.Examples.StorageLoop
