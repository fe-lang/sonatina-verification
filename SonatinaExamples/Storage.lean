import SonatinaExamples.Storage.Compiler

/-!
# Certified storage programs under a frame

The pool contains assembled artifacts whose sources satisfy the access
contract. Execution uses the selected lowering witness and the same
admission and frame throughout. Every execution prefix is confined by
the primitive contracts of the selected lowering.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Examples.Storage

open Prelude Sonatina.Sequent Sonatina.Typed

def emit (d : Term) : Option (List Opcode) :=
  (lower d).bind fun p => assemble p.fragment

/-- Keep the assembly and metrics, with the intermediate fragment erased. -/
structure Artifact where
  source : Program
  code : List Opcode
  bytes : Nat
  peak : Nat
  gas : Nat
  valid : ∃ p, lower source.val = some p ∧ assemble p.fragment = some code ∧
    p.fragment.byteSize = bytes ∧ p.fragment.maxStack = peak ∧ p.gas = gas

def prepare (d : Program) : Option {a : Artifact // a.source = d} :=
  match h : lower d.val with
  | none => none
  | some p =>
    match e : assemble p.fragment with
    | none => none
    | some code =>
      some ⟨⟨d, code, p.fragment.byteSize, p.fragment.maxStack, p.gas,
        ⟨p, h, e, rfl, rfl, rfl⟩⟩, rfl⟩

theorem ready (a : Artifact) : emit a.source.val = some a.code := by
  obtain ⟨p, ok, asm, _⟩ := a.valid
  unfold emit
  rw [ok]
  exact asm

theorem encodedBytes (a : Artifact) : (encode a.code).length = a.bytes := by
  obtain ⟨p, _, asm, size, _⟩ := a.valid
  exact (assemble_length (f := p.fragment) asm).trans size

private def prepared := (prepare baseline).get (by decide +kernel)

def first : Artifact := prepared.val

theorem firstSource : first.source = baseline := by
  unfold first
  exact prepared.property

abbrev Eligible := Candidate (tests.pull Artifact.source) first

/-- Neither failed lowering nor a failed assembly supplies a candidate. -/
def admit {base : Artifact} {d : Program} (h : base.source = d) (c : Candidate tests d) :
    Option (Candidate (tests.pull Artifact.source) base) := do
  let a ← prepare c.term
  return ⟨a.val, fun t =>
    (congrArg (tests.observe t) h).trans ((c.correct t).trans
      (congrArg (tests.observe t) a.property.symm))⟩

def select (cost : Artifact → Nat) := Candidate.choose cost (admit firstSource deletion).toList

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

/-- Permission is checked on every intermediate storage instruction. -/
def allowed (x : Input) := permits fun q => x.sent q ≠ none ∧ x.frame q = none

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
      machine.run (eval c.term.source.val x.cd) x.whole = .inr (r.1, whole') := by
  obtain ⟨p, ok, asm, _, _, gas⟩ := c.term.valid
  obtain ⟨g, st', whole', le, path, localRef, wholeRef, kept, run⟩ :=
    execute ok asm x.cd x.split st ref (success (source c) x a).property
  have written := finalCell (source c) x a (i x.cd)
  rw [← a.same, PMap.set_same] at written
  exact ⟨g, st', whole', gas ▸ le,
    path.mono (permitsFrame x.split),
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
      wrap256 (st' (i x.cd)) = 0 ∧
      (∀ q, x.sent q = none → st' q = st q) ∧
      ∃ done : Machine.EndsIn x.cd (compile pool cost) (allowed x) (entry st) g
          (.returned (beBytes 32 (wrap256 (st (j x.cd)))) st' []),
        (receipt pool cost x a st ref done.toEnds).ticket = a.ticket := by
  intro c r
  obtain ⟨g, st', whole', bound, path, localRef, wholeRef, wrote, kept, wholeRun⟩ :=
    executes c x a st ref
  have returned : r.1.get = wrap256 (st (j x.cd)) :=
    (winning (source c) x a).returned.trans (ref _ _ (wholeCell x a.ownJ)).symm
  change Machine.EndsIn x.cd (compile pool cost) (allowed x) (entry st) g
    (.returned (beBytes 32 r.1.get) st' []) at path
  rw [returned] at path
  exact ⟨⟨selectedProof pool cost x a⟩, accepts pool cost x a, path.toConfined,
    g, st', whole', bound, localRef, wholeRef, wholeRun, wrote, kept, path,
    receiptTicket pool cost x a st ref path.toEnds⟩

end Sonatina.Examples.Storage
