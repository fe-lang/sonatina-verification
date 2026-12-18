import SonatinaExamples.Storage.Compiler
import Backend.Evm.Driver
import Backend.Evm.Lower

/-!
# Certified storage programs under a frame

The pool contains assembled artifacts whose sources satisfy the access
contract. Execution uses the selected lowering witness and the same
admission and frame throughout. Every execution prefix is confined by
the primitive contracts of the selected lowering.
-/

set_option autoImplicit false
namespace Sonatina.Examples.Storage

open Prelude Sonatina.Sequent Sonatina.Typed

open WordStorage (Refines)

abbrev Code (d : Term) := Lower.StateProgram.{_,_,_,_,_,0} runtime ops (selectedInput d) d.term.val

def lowerWith (width : Fin 32) (d : Term) : Option (Code d) :=
  Lower.compileRel.{_,_,_,_,_,0} compilePure compileEffect width (selectedInput d) d.term.val

def lower (d : Term) := lowerWith ⟨0, by decide⟩ d

/-- This ranking compares only artifacts with a finite static gas bound. -/
def bounded (d : Term) : Checked ((p : Code d) × {b : Nat // p.gas = some b}) :=
  Lower.compileStateExcept compilePure compileEffect ⟨0, by decide⟩ (selectedInput d) d.term.val d.term.property

def emit (d : Term) : Checked (List Opcode) :=
  (bounded d).bind fun p => assembleExcept p.1.fragment

private def targetFor {S : Type} (get : S → Term) : Typed.Driver.Target S Nat where
  Lowered d := (p : Code (get d)) × {b : Nat // p.gas = some b}
  lower d := bounded (get d)
  fragment p := p.1.fragment
  gas p := p.2.val

def target : Typed.Driver.Target Program Nat := targetFor Subtype.val

abbrev Artifact := Typed.Driver.Artifact target
abbrev prepare := target.prepare

theorem ready (a : Artifact) : emit a.source.val = .ok a.code := a.ready

private def prepared := (prepare baseline).toOption.get (by decide +kernel)

def first : Artifact := prepared.val

theorem firstSource : first.source = baseline := by
  unfold first
  exact prepared.property

abbrev Eligible := Typed.Driver.Eligible tests first
abbrev admit {base : Artifact} {d : Program} (h : base.source = d) := target.admit tests h

def select (cost : Artifact → Nat) := Candidate.choose cost (admit firstSource deletion).toOption.toList

variable (pool : List Eligible) (cost : Artifact → Nat)

def compile : List Opcode := (Candidate.choose cost pool).winner.term.code

/-- Host-side guard on normalized calldata. The selected bytecode has no
embedded alias check. Ownership is a separate precondition of execution. -/
def compileFor (cd : CallData) : Option (List Opcode) :=
  match check cd with
  | .isTrue _ => some (compile pool cost)
  | .isFalse _ => none

theorem accepts (x : Input) (a : Admission x) :
    compileFor pool cost x.cd = some (compile pool cost) := by
  unfold compileFor
  cases check x.cd with
  | isTrue _ => rfl
  | isFalse bad => exact (bad ((aliasCriterion _).mpr ⟨a.same, a.disjoint⟩)).elim

theorem rejects (cd : CallData) (bad : i cd = j cd ∨ i cd ≠ k cd) :
    compileFor pool cost cd = none := by
  unfold compileFor
  cases check cd with
  | isFalse _ => rfl
  | isTrue ok =>
    obtain ⟨same, away⟩ := (aliasCriterion cd).mp ok
    exact (bad.elim away (fun ne => ne same)).elim

/-- Forget layout without losing the certificate for the selected term. -/
def source (c : Eligible) : Candidate tests baseline :=
  ⟨c.term.source, fun t => (congrArg (tests.observe t) firstSource.symm).trans (c.correct t)⟩

abbrev entry (st : Nat → Nat) : Machine := ⟨0, [], World.entry st⟩

/-! ## Unconditional execution, including the alias fallback -/

def allTarget : Typed.Driver.Target Term Nat := targetFor id

private def onChain := (allTarget.prepare guardedCandidate.term).toOption.get (by decide +kernel)

def guardArtifact : Typed.Driver.Artifact allTarget := onChain.val

/-- Every slot of EVM storage exists. The certified branch, for all present-account calldata
and every initial state, returns the original word and preserves the original
program's final value at each slot. No host-side admission is needed. -/
theorem runGuarded (cd : CallData) (present : cd.present = true) (st : Nat → Nat) :
    ∃ g st' z, g ≤ guardArtifact.gas ∧
      Machine.EndsIn cd guardArtifact.code (WordStorage.permits True (fun _ => True))
        (entry st) g (.returned (beBytes 32 z) st' []) ∧
      ∀ slot, ∃ word, observe slot (machine.run (eval original cd) (fun q => some (st q))) =
        .inr (z, some word) ∧ wrap256 (st' slot) = wrap256 word := by
  obtain ⟨p,_,asm,_,_,gas⟩ := guardArtifact.assembled
  let c : Candidate allTests original := ⟨guardArtifact.source, by
    rw [show guardArtifact.source = guardedCandidate.term from onChain.property]
    exact guardedCandidate.correct⟩
  let s : Mem := fun q => some (st q)
  obtain ⟨z,t,sourceResult,full⟩ := sourceTotal cd st
  have agrees (q : Nat) : observe q (machine.run (eval c.term cd) s) = .inr (z.get, t q) := by
    refine (c.correct ⟨cd,s,q⟩).symm.trans ?_
    change observe q (machine.run (eval original cd) (fun q => some (st q))) = _
    rw [sourceResult]; rfl
  cases path : machine.run (eval c.term cd) s with
  | inl =>
    have bad := agrees 0
    rw [path] at bad
    cases bad
  | inr r =>
    have proof := completed c.term cd s (fun bad => nomatch path.symm.trans bad)
    have ref : Refines s st := by intro q v own; cases own; rfl
    obtain ⟨g,dst,le,ends,ref',_⟩ :=
      p.1.soundFree asm cd (w := World.entry st) proof c.term.term.property path ⟨ref,present⟩
    have bound : p.1.gas = some guardArtifact.gas := p.2.property.trans (congrArg some gas)
    rw [bound] at le
    rw [Lower.outputs_single, ends.frame.2 (fun bad => bad),ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
    refine ⟨g,dst.storage,r.1.get,le,ends.mono ?_,?_⟩
    · intro access own
      cases access with
      | sload => exact ⟨trivial,trivial⟩
      | sstore => trivial
      | log | tload | tstore | selfbalance | query | external => exact own
    · intro q
      obtain ⟨v,own⟩ := full q
      have same := agrees q
      rw [path,own] at same
      have eq : (r.1.get, r.2 q) = (z.get, some v) := Sum.inr.inj same
      refine ⟨v,?_,ref'.1 q v (congrArg Prod.snd eq)⟩
      have returned : r.1.get = z.get := congrArg Prod.fst eq
      rw [sourceResult,returned]
      exact congrArg (fun cell => Sum.inr (z.get, cell)) own

/-- Permission is checked on every intermediate storage instruction. -/
def allowed (x : Input) := WordStorage.permits True fun q => x.sent q ≠ none ∧ x.frame q = none

/-- A proof along the actual provider indexed by the returned word and
the caller's admission. Each request carries a retained-frame check. -/
abbrev Verification (x : Input) (a : Admission x) (d : Term) :=
  Container.FreeDep (Container.FixedProvider.along (Heap.outside x.frame) Heap.machine)
    (Delivered a) ((translated (eval d x.cd)).thread x.whole)

def selectedProof (x : Input) (a : Admission x) :
    Verification x a (Candidate.choose cost pool).winner.term.source.val :=
  verifySelected (source (Candidate.choose cost pool).winner) x a

private theorem wholeCell (x : Input) {q v : Nat} (own : x.sent q = some v) :
    x.whole q = some v := by
  have sep := x.split q
  have free := PMap.frameFree sep (fun bad => nomatch own.symm.trans bad)
  rw [own, free] at sep
  exact sep.down.down.symm

/-- A finite free run gives a relational execution. Its command verification
supplies the admission for every instruction. The same command proof,
framed internally, returns its receipt on the whole resource. -/
theorem execute (c : Candidate tests baseline) (x : Input) (a : Admission x)
    {p : Code c.term.val} {code : List Opcode} (asm : assemble p.fragment = some code)
    (st : Nat → Nat) (ref : Refines x.whole st) :
    let r := (success c x a).val
    ∃ g st' whole', Lower.Within p.gas g ∧
      Machine.EndsIn x.cd code (allowed x) (entry st) g (.returned (beBytes 32 r.1.get) st' []) ∧
      Refines r.2 st' ∧ Refines whole' st' ∧
      (∀ q, x.sent q = none → st' q = st q) ∧
      machine.run (eval c.term.val x.cd) x.whole = .inr (r.1, whole') ∧
      Nonempty (Container.Framed (Delivered a) x.frame (.inr (r.1, whole'))) := by
  intro r
  let bridge := fun (s : Mem) (o : Out) =>
    Command.evalFree_rel machine ops c.term.val.term.val c.term.val.term.property
      ((selectedInput c.term.val).read x.cd) s o
  obtain ⟨path⟩ := (bridge x.sent (.inr r)).mpr (success c x a).property
  obtain ⟨g, dst, after, le, ends, part, full, kept, logs, big, _⟩ :=
    p.framed framing asm x.cd x.split (World.entry st) ⟨ref,x.present⟩ (certificate c x a) path
  rw [Lower.outputs_single, logs (fun bad => bad),ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
  refine ⟨g, dst.storage, after, le, ends.mono (WordStorage.permitsFrame x.split),
    part.1, full.1, fun q free => kept (fun _ h => h) q (fun own => own free), (bridge _ _).mp big, ?_⟩
  obtain ⟨lifted⟩ := big
  exact ⟨(framedCertificate c x a).run callEvidence lifted⟩

/-- Every eligible artifact comes with a checked lowering. The lowering
restricts accesses to the sent heap. The input split then excludes the
caller frame. Final ownership is checked against the source certificate. -/
theorem executes (c : Eligible) (x : Input) (a : Admission x)
    (st : Nat → Nat) (ref : Refines x.whole st) :
    let r := (success (source c) x a).val
    ∃ g st' whole', g ≤ c.term.gas ∧
      Machine.EndsIn x.cd c.term.code (allowed x) (entry st) g (.returned (beBytes 32 r.1.get) st' []) ∧
      Refines r.2 st' ∧ Refines whole' st' ∧ wrap256 (st' (i x.cd)) = 0 ∧
      (∀ q, x.sent q = none → st' q = st q) ∧
      machine.run (eval c.term.source.val x.cd) x.whole = .inr (r.1, whole') ∧
      Nonempty (Container.Framed (Delivered a) x.frame (.inr (r.1, whole'))) := by
  obtain ⟨p, _, asm, _, _, gas⟩ := c.term.assembled
  obtain ⟨g, st', whole', le, path, localRef, wholeRef, kept, run⟩ :=
    execute (source c) x a (p := p.1) asm st ref
  have bound : p.1.gas = some c.term.gas := p.2.property.trans (congrArg some gas)
  rw [bound] at le
  have written := finalCell (source c) x a (i x.cd)
  rw [← a.same, PMap.set_same] at written
  exact ⟨g, st', whole', le, path,
    localRef, wholeRef, localRef _ _ written, kept, run⟩

/-- An access at the end of any prefix, including a discarded read,
requires ownership in the sent heap and absence from the caller's frame. -/
theorem selectedAccess (x : Input) (a : Admission x)
    (st : Nat → Nat) (ref : Refines x.whole st) {g : Nat} {slot : Access} {m : Machine}
    (path : Machine.Reaches x.cd (compile pool cost) (entry st) g m)
    (access : m.access (compile pool cost) = some slot) : allowed x slot := by
  obtain ⟨_, _, _, _, run, _⟩ := executes (Candidate.choose cost pool).winner x a st ref
  exact run.atReach path access

private theorem terminalWord (x : Input) (a : Admission x)
    (st : Nat → Nat) (ref : Refines x.whole st) {g : Nat} {data : Bytes} {st' : Nat → Nat}
    (endRun : Machine.Ends x.cd (compile pool cost) (entry st) g (.returned data st' [])) :
    (success (source (Candidate.choose cost pool).winner) x a).val.1.get = readBE 32 data := by
  obtain ⟨_, _, _, _, run, _⟩ := executes (Candidate.choose cost pool).winner x a st ref
  have same := (run.toEnds.det endRun).2
  cases same
  rw [readBE_word, (winning _ x a).returned, wrap256_idempotent]

/-- A terminal machine witness identifies the receipt's index. Only equality
of the actual returned word can transport the proof-relevant ticket. -/
def receipt (x : Input) (a : Admission x)
    (st : Nat → Nat) (ref : Refines x.whole st) {g : Nat} {data : Bytes} {st' : Nat → Nat}
    (endRun : Machine.Ends x.cd (compile pool cost) (entry st) g (.returned data st' [])) :
    Receipt a (readBE 32 data) :=
  terminalWord pool cost x a st ref endRun ▸ winning (source (Candidate.choose cost pool).winner) x a

theorem receiptTicket (x : Input) (a : Admission x)
    (st : Nat → Nat) (ref : Refines x.whole st) {g : Nat} {data : Bytes} {st' : Nat → Nat}
    (endRun : Machine.Ends x.cd (compile pool cost) (entry st) g (.returned data st' [])) :
    (receipt pool cost x a st ref endRun).ticket = a.ticket := by
  have transfer {v z : Nat} (r : Receipt a v) (h : v = z) :
      (h ▸ r : Receipt a z).ticket = r.ticket := by cases h; rfl
  exact (transfer _ (terminalWord pool cost x a st ref endRun)).trans (winningTicket _ x a)

/-- Every ranking executes its selected assembly under the same admission.
Owned slots agree as words and all unowned slots are preserved literally.
The confinement budget comes from the execution, independently of layout. -/
theorem runSelected (x : Input) (a : Admission x)
    (st : Nat → Nat) (ref : Refines x.whole st) :
    let c := (Candidate.choose cost pool).winner
    let r := (success (source c) x a).val
    Nonempty (Verification x a c.term.source.val) ∧
    compileFor pool cost x.cd = some (compile pool cost) ∧
    (∃ fuel, Machine.Confined x.cd (compile pool cost) (allowed x) fuel (entry st)) ∧
    ∃ g st' whole', g ≤ c.term.gas ∧
      Refines r.2 st' ∧ Refines whole' st' ∧
      machine.run (eval c.term.source.val x.cd) x.whole = .inr (r.1, whole') ∧
      Nonempty (Container.Framed (Delivered a) x.frame (.inr (r.1, whole'))) ∧
      wrap256 (st' (i x.cd)) = 0 ∧
      (∀ q, x.sent q = none → st' q = st q) ∧
      ∃ done : Machine.EndsIn x.cd (compile pool cost) (allowed x) (entry st) g
          (.returned (beBytes 32 (wrap256 (st (j x.cd)))) st' []),
        (receipt pool cost x a st ref done.toEnds).ticket = a.ticket := by
  intro c r
  obtain ⟨g, st', whole', bound, path, localRef, wholeRef, wrote, kept, wholeRun, framed⟩ :=
    executes c x a st ref
  have returned : r.1.get = wrap256 (st (j x.cd)) :=
    (winning (source c) x a).returned.trans (ref _ _ (wholeCell x a.ownJ)).symm
  change Machine.EndsIn x.cd (compile pool cost) (allowed x) (entry st) g
    (.returned (beBytes 32 r.1.get) st' []) at path
  rw [returned] at path
  exact ⟨⟨selectedProof pool cost x a⟩, accepts pool cost x a, path.toConfined,
    g, st', whole', bound, localRef, wholeRef, wholeRun, framed, wrote, kept, path,
    receiptTicket pool cost x a st ref path.toEnds⟩

end Sonatina.Examples.Storage
