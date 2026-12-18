import Backend.Evm.Dialects.KVStorage
import Backend.Evm.Lower.Calls

/-! # Two calls through a shared storage lookup

The first read supplies the key for the second read. The callee's contract
covers all words and heaps, including access faults. The caller's two
ownership hypotheses suffice for both calls under an arbitrary caller frame. -/

set_option autoImplicit false
namespace Sonatina.Checks.Calls.Storage
open Prelude Sequent Typed Typed.Lower
open WordStorage (Mem)

abbrev L := KVStorage.sig () ()
abbrev W : Ty Unit := .base ()

def machine : Container.Machine (Eff L V) Mem Unit :=
  KVStorage.machine wrap256 wrap256

def rt : Runtime L Mem Unit :=
  WordStorage.runtime (Container.Section.graphEvidence machine) True (fun _ _ => False)

def law : Framing rt (fun _ => Unit) :=
  WordStorage.framing
    (KVStorage.localMachine (P := L.Pure) (k := ()) (v := ()) (V := V) wrap256 wrap256)
    (fun _ _ bad => bad.elim)

def ops : PureOp L V := fun op => nomatch op

def effects : EffectCompiler rt :=
  EffectCompiler.unprotect (compileKVWith () () id True (fun _ _ => False)
    (Container.Section.graphEvidence machine)
    (fun req => by change machine req = Sum.map id id (machine req); cases machine req <;> rfl)
    (fun _ bad => bad.elim))

def table : CallTable (L := L) (Calls.types Unit ()) ops rt.spec where
  body _ := .perform .load .var (.left .nil) (.covar .here)
  post _ x s out := PLift (machine (⟨.load,x⟩,s) = out)
  verify _ _ _ := .perform ⟨⟩ (fun _ stop => stop) (fun _ _ reply => .covar reply)

def caller := Calls.runtime rt table

def frameLaw : Framing caller (fun _ => Unit) :=
  Calls.framing rt table law (fun _ => .inl ())

theorem lookup {x y : Nat} {s : Mem} (own : s (wrap256 x) = some y) :
    machine (⟨.load,wrap256 x⟩,s) = .inr (wrap256 y,s) := by
  unfold machine
  rw [KVStorage.loadStep, wrap256_idempotent, own]
  rfl

def verify (cd : CallData) {y z : Nat} {s : Mem}
    (first : s (wrap256 (cd.word 0)) = some y)
    (second : s (wrap256 y) = some z) :
    Command.Verify (D := [W]) (L := CallOp.sig (Calls.types Unit ())) (Calls.pureOps (Calls.types Unit ()))
      caller.spec true (fun out => PLift (out = .inr (.inl (wrap256 z),s)))
      (Calls.twice () ()) ((Input.words () 1).read cd) s := by
  refine .perform ⟨⟩ (fun _ stop => nomatch (lookup first).symm.trans stop.down) ?_
  intro b t reply
  cases (lookup first).symm.trans reply.down
  refine .muTilde (.perform ⟨⟩ (fun _ stop => nomatch (lookup second).symm.trans stop.down) ?_)
  intro b t reply
  cases (lookup second).symm.trans reply.down
  exact .covar ⟨rfl⟩

abbrev Program := StateProgram.{0,0,0,0,0,0} caller (Calls.pureOps (Calls.types Unit ()))
  (Input.words () 1) (Calls.twice () ())

def shared : Program :=
  (Calls.program rt table (fun op => nomatch op) effects ⟨0,by decide⟩ ()).toOption.get (by decide +kernel)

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
  obtain ⟨out,run,⟨same⟩⟩ := proof.total caller.ev
  cases same
  obtain ⟨g,dst,whole',le,ends,_,big,kept,logs,_,sep⟩ :=
    shared.framed frameLaw (code := code) (Option.some_get _).symm cd σ w ⟨ref,present⟩ proof run
  rw [logs (fun bad => bad), ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
  exact ⟨g,dst.storage,whole',le,ends.mono (WordStorage.permitsFrame σ),
    fun q free => kept (fun _ h => h) q (fun h => h free),big.1,sep⟩

/-- A graph admission cannot turn a missing cell into a successful read. -/
theorem missing {s : Mem} {x : Nat} (absent : s (wrap256 x) = none) :
    caller.machine (⟨.call (),x⟩,s) = .inl () := by
  have eq : machine (⟨.load,x⟩,s) = caller.machine (⟨.call (),x⟩,s) :=
    (caller.ev (⟨.call (),x⟩,s) ⟨⟩).down
  rw [← eq]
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

end Sonatina.Checks.Calls.Storage
