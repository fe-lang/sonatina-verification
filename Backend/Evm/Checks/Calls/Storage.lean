import Backend.Evm.Lower.Spill
import Backend.Evm.Dialects.KVStorage
import Backend.Evm.Lower.Calls

/-! # Two calls through a shared storage lookup

The first read supplies the key for the second read. The callee's contract
requires a separated points-to witness for the target cell. The caller’s two
ownership hypotheses suffice for both calls under an arbitrary caller frame. -/

set_option autoImplicit false
namespace Sonatina.Checks.Calls.Storage
open Prelude Sequent Typed Typed.Lower
open WordStorage (Mem)

abbrev L := KVStorage.sig () ()
abbrev W : Ty Unit := .base ()

def machine : Container.Machine (Eff L.Base L.Eff V) Mem Unit :=
  KVStorage.machine wrap256 wrap256

def rt : Runtime L Mem Unit :=
  WordStorage.runtime (KVStorage.framed (V := V) (k := ()) (v := ()) wrap256 wrap256) True (fun _ _ => False)

def law : Framing rt (fun _ => Unit) :=
  WordStorage.framing
    (KVStorage.localMachine (k := ()) (v := ()) (V := V) wrap256 wrap256)
    (fun _ _ bad => bad.elim)

def ops : PureOp L V := fun op => nomatch op

def effects : EffectCompiler rt :=
  EffectCompiler.unprotect (compileKVWith () () id True (fun _ _ => False)
    (KVStorage.framed (V := V) (k := ()) (v := ()) wrap256 wrap256)
    (fun req => by change machine req = Sum.map id id (machine req); cases machine req <;> rfl)
    (fun _ bad => bad.elim))

def table : CallTable (L := L) (Calls.types Unit ()) ops rt.spec where
  body _ := .full <| .perform .load .var (.left .nil) .covar
  pre _ x := KVStorage.Owned (X := Nat) (wrap256 x)
  post _ _ s own := KVStorage.Returns (wrap256 own.px.1) s
  verify _ _ _ own := .perform own (fun _ stop => stop.down.elim)
    (fun _ _ reply => .covar ⟨reply.2.2.1.down,own.unchanged reply.2.1 reply.2.2.2⟩)

def run := table.acyclic rt.machine (fun _ => trivial)
def caller := Calls.runtime rt table run

def frameLaw : Framing caller (fun _ => Unit) :=
  Calls.framing rt table run law (fun _ => .inl ())

def verify (cd : CallData) {y z : Nat} {s : Mem}
    (first : s (wrap256 (cd.word 0)) = some y)
    (second : s (wrap256 y) = some z) :
    Command.Verify (Δ := [W]) (L := CallOp.sig (Calls.types Unit ())) (Calls.pureOps (Calls.types Unit ()))
      caller.spec true (KVStorage.Returns (.inl (wrap256 z)) s)
      (Calls.twice () ()) ((Input.words () 1).read cd) s := by
  have own : s (wrap256 (wrap256 (cd.word 0))) = some y :=
    (congrArg s (wrap256_idempotent _)).trans first
  refine .perform (KVStorage.owns own) (fun _ h => h.elim) ?_
  intro b t reply
  have ok : b = wrap256 y ∧ ∀ j, t j = s j := reply.down
  obtain ⟨eq,same⟩ := ok
  subst b
  have own' : t (wrap256 (wrap256 y)) = some z := by
    rw [same, wrap256_idempotent]
    exact second
  refine .muTilde (.perform (KVStorage.owns own') (fun _ h => h.elim) ?_)
  intro b u reply
  have ok' : b = wrap256 z ∧ ∀ j, u j = t j := reply.down
  exact .covar ⟨congrArg Sum.inl ok'.1,fun j => (ok'.2 j).trans (same j)⟩

abbrev Program := StateProgram.{0,0,0,0,0,0} caller (Calls.pureOps (Calls.types Unit ()))
  (Input.words () 1) (Calls.twice () ())

def shared : Program :=
  (Calls.program rt table run (fun op => nomatch op) effects ⟨0,by decide⟩ ()).toOption.get (by decide +kernel)

def code := (assemble shared.fragment).get (by decide +kernel)

/-- A data-dependent second lookup preserves each unowned raw slot and
neither call can access the caller's retained frame. -/
theorem readTwice
    (cd : CallData) (w : World) (present : w.present cd = true) {sent frame whole : Mem} {y z : Nat}
    (first : sent (wrap256 (cd.word 0)) = some y)
    (second : sent (wrap256 y) = some z)
    (σ : PRSA.Sep sent frame whole) (ref : WordStorage.Refines whole w.storage) :
    ∃ g st whole', Within shared.gas g ∧
      Machine.EndsIn cd code (WordStorage.permits True (fun q => sent q ≠ none ∧ frame q = none))
        ⟨0,[],w⟩ g (.returned (beBytes 32 (wrap256 z)) st w.logs w.transient w.snapshot) ∧
      (∀ q, sent q = none → st q = w.storage q) ∧ WordStorage.Refines whole' st ∧
      Nonempty (PRSA.Sep sent frame whole') := by
  have proof := verify cd first second
  obtain ⟨out,path,receipt⟩ := proof.total caller.ev
  rcases out with stop | ⟨a,after⟩
  · exact PEmpty.elim receipt
  have ok : a = Sum.inl (wrap256 z) ∧ ∀ j, after j = sent j := receipt.down
  rcases ok with ⟨rfl,same⟩
  obtain ⟨g,dst,whole',le,ends,_,big,kept,logs,_,sep⟩ :=
    shared.framed frameLaw (code := code) (Option.some_get _).symm cd σ w ⟨ref,present⟩ proof path
  rw [logs (fun bad => bad), ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
  exact ⟨g,dst.storage,whole',le,ends.mono (WordStorage.permitsFrame σ),
    fun q free => kept (fun _ h => h) q (fun h => h free),big.1,by obtain ⟨sp⟩ := sep; exact ⟨KVStorage.rejoin same sp⟩⟩

/-- A missing cell has no admissible footprint and the operational lookup faults. -/
theorem missing {s : Mem} {x : Nat} (absent : s (wrap256 x) = none) :
    caller.machine (⟨.call (),x⟩,s) = .inl () := by
  change CallTable.reply (machine.run _ s) = _
  change CallTable.reply (Container.Free.resume _ (machine (⟨.load,x⟩,s)) |>.run machine) = _
  unfold machine
  rw [KVStorage.loadStep, absent]
  rfl

set_option backward.match.sparseCases false in
private def sample (stream : List Opcode) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let st : Sonatina.Storage := fun i => if i = 3 then 7 else if i = 7 then 42 else wordMod + 90
  let some (g,.returned data dst [] _ _) :=
    Machine.run (.ofWords 0 0 [3]) stream 100 ⟨0,[], World.entry st⟩ | none
  let loads := stream.countP fun op => match op with | .sload => true | _ => false
  return (codeSize stream, loads, g, readBE 32 data, dst 99)

/-- Calldata key 3 points to cell 7. One emitted SLOAD executes twice.
An unrelated storage slot retains even its high bits. -/
theorem twoLoads :
    shared.fragment.maxStack = 3 ∧ sample code = some (28,1,4279,42,wordMod + 90) :=
  by decide +kernel

namespace Static

/-- A static frame still checks the callee's ownership precondition.
The observed SSTORE is a trap, with no allowed persistent effect. -/
private def guarded : Runtime L Mem Unit where
  machine _ := .inl ()
  spec := ⟨rt.spec.Pre, fun _ _ out => PLift (out = .inl ())⟩
  ev := fun _ _ => ⟨rfl⟩
  Refines sent _ w := WordStorage.Refines sent w.storage
  Change _ _ _ _ := True
  Reverts _ _ := False
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := True.intro
  trans _ _ := True.intro

private def watch : Unit → Prop := fun _ => True

private def observers : Observers (guarded.protect 64) watch := by
  intro A B op h
  cases op with
  | load => exact none
  | store =>
    refine some ⟨.returning .sstore (some 22100) ?_ ?_,?_⟩
    · intro _ _ _ _ _ _ _ eq; cases eq
    · intro _ _ _ _ _ h; cases h
    · rintro _ ⟨k,x⟩ _ _ _ _ _ _ _ l rfl _ _ _ p
      exact AtForbidden.store p

private def writer : CallTable (L := L) (Calls.types Unit ()) ops guarded.spec where
  body _ := .full <| .perform .store (.pair .var (.both .nil) .var) (.both .nil)
    (.drop (.cut .var (.left .nil) .covar))
  pre _ x := KVStorage.Owned (X := Nat) (wrap256 x)
  post _ _ _ _ out := PLift (out = .inl ())
  verify _ _ _ own := .perform own (fun _ stop => by cases stop.down; exact ⟨rfl⟩)
    (fun _ _ reply => by cases reply.down)

private def provider := writer.acyclic guarded.machine (fun _ => trivial)
private def service := Calls.runtime guarded writer provider

private def verified (cd : CallData) {s : Mem} (owned : s (wrap256 (cd.word 0)) ≠ none) :
    Command.Verify (Δ := [W]) (L := CallOp.sig (Calls.types Unit ())) (Calls.pureOps (Calls.types Unit ()))
      service.spec true (fun out => PLift (out = .inl ()))
      (Calls.twice () ()) ((Input.words () 1).read cd) s := by
  have own : s (wrap256 (wrap256 (cd.word 0))) ≠ none := by rw [wrap256_idempotent]; exact owned
  exact .perform (KVStorage.ownsOfNe own) (fun _ stop => by cases stop.down; exact ⟨rfl⟩)
    (fun _ _ reply => by cases reply.down)

private def byte : Fin 32 := ⟨0,by decide⟩

private def calls : Checked (Calls.Library (service.protect 64) watch) := do
  let shared ← Calls.compileWatching (guarded.protect 64) writer provider (fun op => nomatch op) observers byte ()
  return ⟨[shared.entry],by
    intro A B op
    cases op with
    | call f => cases f; exact some ⟨shared,.here⟩⟩

private def monitored := do
  compileWatching.{0,0,0,0,0,0} (rt := service.protect 64) (ops := Calls.pureOps (Calls.types Unit ()))
    (fun op => nomatch op) (fun _ _ => none) byte (Input.words () 1)
    (Calls.twice () ()) (.word,⟨⟩) (← calls)

private def linked := monitored.toOption.get (by decide +kernel)
def code := (assemble linked.fragment).get (by decide +kernel)

/-- Both call sites share the writer. In static mode the first invocation
reaches SSTORE without any forbidden access along its prefix. -/
theorem trapped (cd : CallData) (w : World) {s : Mem}
    (owned : s (wrap256 (cd.word 0)) ≠ none) (ref : WordStorage.Refines s w.storage) :
    AtForbidden cd code (fun _ => False) ⟨0,[],w⟩ :=
  linked.trap (Option.some_get _).symm cd (e := ()) (verified cd owned) ⟨⟨rfl⟩⟩ True.intro ref

private def spilled := do
  let safe : SpillSafe service 64 := ⟨fun h eq _ => by
    have storage := congrArg World.storage eq
    change WordStorage.Refines _ _ ∧ True
    exact ⟨storage.symm ▸ h, trivial⟩⟩
  compilePlacedWatching.{0,0,0,0,0,0} (rt := service) (ops := Calls.pureOps (Calls.types Unit ()))
    (fun op => nomatch op) (fun _ _ => none) safe 0 byte (Input.words () 1)
    (Calls.twice () ()) (.word,⟨⟩) (← calls)

private def pinned := spilled.toOption.get (by decide +kernel)
def spilledCode := (assemble pinned.2.fragment).get (by decide +kernel)

/-- A zero-word stack budget forces the operand into memory. The same
writer and its static monitor still reach the forbidden store. -/
theorem trappedSpilled (cd : CallData) (w : World) {s : Mem}
    (owned : s (wrap256 (cd.word 0)) ≠ none) (ref : WordStorage.Refines s w.storage) :
    0 < pinned.1 ∧ AtForbidden cd spilledCode (fun _ => False) ⟨0,[],w⟩ :=
  ⟨by decide +kernel,
    pinned.2.trap (Option.some_get _).symm cd (e := ()) (verified cd owned) ⟨⟨rfl⟩⟩ True.intro ref⟩

end Static

end Sonatina.Checks.Calls.Storage
