import Sonatina.Dialects.Abort
import Backend.Evm.Lower.Pure
import Backend.Evm.Dialects.WordArith
import Backend.Evm.Dialects.KVStorage
import Backend.Evm.Lower.Calls
import Backend.Evm.Driver

/-! A shared two-round word mixer. Each call runs a genuine back edge.
The second call consumes the result of the first. -/

set_option autoImplicit false
namespace Sonatina.Typed.Lower.Calls.Checks
open Prelude Sequent

abbrev W : Ty Unit := .base ()
abbrev Pair : Ty Unit := .tensor W W
abbrev L := WordArith.sig ()
abbrev ops : PureOp L V := WordArith.nat (w := ()) (V := V) rfl
abbrev sig := types Unit ()

private def seed : Producer L Pair [W] :=
  .pair (.prim .add (.pair (.prim .one .unit) .nil (.prim .one .unit))) (.right .nil) .var

private def multiplier : Nat := 2^255 + 19

def mix (x : Nat) := wrap256 (wrap256 (wrap256 multiplier * x) + 1)

private def update : Producer L W [W] :=
  .prim .add (.pair (.prim .mul (.pair (.prim (.literal multiplier) .unit) (.right .nil) .var))
    (.left .nil) (.prim .one .unit))

private def body : Consumer L Pair [] [Pair,W] :=
  .splitBoth (.cut (.prim .iszero .var) (.both (.right .nil))
    (.caseSum (.drop (.cut (.pair (.prim .pred .var) (.left (.right .nil)) update)
        (.left (.left .nil)) .covar)) (.left (.both .nil)) (.left (.right .nil))
      (.drop (.cut .var (.left .nil) .covar))))

def callee : Command L [W] [W] := .cut seed (.left .nil) (.loop body)

private def rounds : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => rounds n (mix a)

private theorem nonzero {n : Nat} (bound : n+1 < wordMod) :
    ops .iszero (n+1) = .inl () :=
  if_neg (fun eq : wrap256 (n+1) = 0 => nomatch (wrap256_of_lt bound).symm.trans eq)

def table : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := L) sig ops (silent L).spec where
  body _ := .full callee
  pre _ _ _ := PUnit
  post _ x s _ out := PLift (out = .inr (mix (mix x),s))
  verify := by
    intro _ x s _
    let inv := fun (n : Nat) (a : Val V Pair) (t : Unit) =>
      PLift (a.1 = n ∧ n < wordMod ∧ rounds n a.2 = mix (mix x) ∧ t = s)
    refine .cut (.loopCount inv 2 ⟨rfl,by decide,rfl,rfl⟩ ?_)
    rintro n ⟨i,y⟩ t ⟨eq,bound,h,eqs⟩
    change i = n at eq
    subst n t
    refine .splitBoth (.cut ?_)
    cases i with
    | zero =>
      change y = mix (mix x) at h
      subst y
      exact .inr (.drop (.cut (.covar ⟨rfl⟩)))
    | succ n =>
      change Consumer.Verify ops _ true _ _ _ (ops .iszero (n+1)) _
      rw [nonzero bound]
      refine .inl (.drop (.cut (.covar ⟨n,⟨Nat.lt_succ_self _⟩,⟨?_,Nat.lt_of_succ_lt bound,h,rfl⟩⟩)))
      change WordArith.prev (n+1) = n
      unfold WordArith.prev
      rw [wrap256_of_lt bound]

private def inlined : Command L [W] [W] :=
  .join callee (.left .nil) (.right .nil) (.muTilde callee)

private def byte : Fin 32 := ⟨0,by decide⟩

private def copies :=
  compileRel.{0,0,0,0,0,0} (rt := silent L) (compileWord ()) (fun _ _ => none) byte
    (Input.words () 1) inlined

private def inlineCode := copies.bind (fun p => assemble p.fragment)

set_option backward.match.sparseCases false in
private def measure (code : List Opcode) (x : Nat) :=
  let cd := CallData.ofWords 0 0 [x]
  match Machine.run cd code 200 ⟨0,[],World.entry (fun _ => 0)⟩ with
  | some (g,.returned bytes _ _ _ _) => some (g, bytes)
  | _ => none

def answer (cd : CallData) := rounds 4 (wrap256 (cd.word 0))

private def loopProvider := table.total (silent L).ev fun _ _ _ => ⟨⟩

private abbrev provider := runtime (silent L) table loopProvider

private def verify (cd : CallData) :
    Command.Verify (pureOps sig) provider.spec true (Δ := [W])
      (fun out => PLift (out = .inr (.inl (answer cd),())))
      (twice () ()) ((Input.words () 1).read cd) () := by
  refine .perform ⟨⟩ ?_ ?_
  · intro e stop; cases stop.down
  intro y s first
  cases first.down
  refine .muTilde (.perform ⟨⟩ ?_ ?_)
  · intro e stop; cases stop.down
  intro z t second
  cases second.down
  exact .covar ⟨rfl⟩

private abbrev Shared := StateProgram.{0,0,0,0,0,0} provider (pureOps sig)
  (Input.words () 1) (twice () ())

private theorem sound (p : Shared) {code : List Opcode} (asm : assemble p.fragment = some code)
    (cd : CallData) (st : Storage) :
    ∃ g, Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (answer cd)) st []) := by
  obtain ⟨out,path,post⟩ := (verify cd).total provider.ev
  cases post.down
  obtain ⟨g,dst,_,ends,_,same⟩ :=
    p.sound asm cd (w := World.entry st) (verify cd) path True.intro
  rw [same.1, same.2,ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
  exact ⟨g,ends⟩

private def compiled : Shared :=
  (program (silent L) table loopProvider (compileWord ()) (fun _ _ => none) byte ()).toOption.get
    (by decide +kernel)

def code : List Opcode := (assemble compiled.fragment).get (by decide +kernel)

private def target : Sonatina.Typed.Driver.Target Unit (Option Nat) where
  Lowered _ := Shared
  lower := program (silent L) table loopProvider (compileWord ()) (fun _ _ => none) byte
  fragment p := p.fragment
  gas p := p.gas
  memoryEnd _ := some 64

private def artifact := (target.prepare ()).toOption.get (by decide +kernel)

/-- Both invocations and both dynamic returns preserve the caller's spill region. -/
theorem spillFrame {cd w g m} (path : Machine.Reaches cd code ⟨0,[],w⟩ g m)
    (i : Nat) (hi : 64 ≤ i) : m.world.memory i = w.memory i := by
  have eq : artifact.val.code = code := by decide +kernel
  rw [← eq] at path
  exact artifact.val.memoryFrame (limit := 64) rfl path i hi

/-- The entire caller runs four rounds with no storage or log accesses. -/
theorem executes (cd : CallData) (st : Storage) :
    ∃ g, Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (answer cd)) st []) :=
  sound compiled (Option.some_get _).symm cd st

/-- Return addresses at bytes 10 and 17 both call byte 24.
The two additional dynamic returns trade gas for a smaller deployment. -/
theorem metrics :
    (encode code).take 25 =
      [97,0,0,53,96,10,144,96,24,86,91,96,17,144,96,24,86,91,95,82,96,32,95,243,91] ∧
    codeSize code = 91 ∧ compiled.fragment.maxStack = 5 ∧
    inlineCode.map codeSize = some 134 ∧ copies.map (fun p => p.fragment.maxStack) = some 4 ∧
    measure code 1 = some (419,beBytes 32 137561) ∧
    inlineCode.bind (measure · 1) = some (347,beBytes 32 137561) := by decide +kernel

end Sonatina.Typed.Lower.Calls.Checks

namespace Sonatina.Typed.Lower.Calls.Checks.Writes
open Prelude Sequent WordStorage

private abbrev Lang : Sig := ⟨Unit, WordArith (), KVStorage () ()⟩
private abbrev pureWord : PureOp Lang V := WordArith.nat (w := ()) (V := V) rfl
private def compiler : PureCompiler (L := Lang) pureWord :=
  fun op h => (compileWord () op h).map fun p => ⟨p.code,p.gas,p.sound⟩

private abbrev store : Container.Machine (Eff Lang.Base Lang.Eff V) Mem Unit :=
  KVStorage.machine wrap256 wrap256

private abbrev canWrite : Runtime Lang Mem Unit :=
  WordStorage.runtime (KVStorage.framed (V := V) (k := ()) (v := ()) wrap256 wrap256) False (fun _ _ => False)

private def effects : EffectCompiler canWrite :=
  EffectCompiler.unprotect (compileKVWith () () id False (fun _ _ => False)
    canWrite.ev (fun req => by change store req = Sum.map id id (store req); cases store req <;> rfl)
    (fun _ h => h))

/-- The next address is returned only on a successful write. -/
private def writer : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := Lang) sig pureWord canWrite.spec where
  body _ := .full <| .perform .store (.pair .var (.both .nil) .var) (.both .nil)
    (.drop (.cut (.prim .pred .var) (.left .nil) .covar))
  pre _ x := KVStorage.Owned (X := Nat) (wrap256 x)
  post _ x s _ := KVStorage.Returns (WordArith.prev x) (s.set (wrap256 x) (wrap256 x))
  verify _ _ _ own := .perform own (fun _ stop => stop.down.elim)
    (fun _ _ reply => .drop (.cut (.covar ⟨rfl,own.update reply.2.1 reply.2.2⟩)))

private def run := writer.acyclic canWrite.machine (fun _ => trivial)
private abbrev service := runtime canWrite writer run

private def frame : Framing service (fun _ => Unit) :=
  Calls.framing canWrite writer run
    (WordStorage.framing (KVStorage.localMachine (V := V)
      (k := ()) (v := ()) wrap256 wrap256) (fun _ _ h => h.elim)) (fun _ => .inl ())

def key (cd : CallData) := wrap256 (cd.word 0)
def next (cd : CallData) := WordArith.prev (key cd)

private def update (cd : CallData) (s : Mem) : Mem :=
  (s.set (wrap256 (key cd)) (wrap256 (key cd))).set (wrap256 (next cd)) (wrap256 (next cd))

private def verify (cd : CallData) (s : Mem)
    (distinct : wrap256 (next cd) ≠ wrap256 (key cd))
    (first : s (wrap256 (key cd)) ≠ none) (second : s (wrap256 (next cd)) ≠ none) :
    Command.Verify (pureOps sig) service.spec true (Δ := [W])
      (KVStorage.Returns (.inl (WordArith.prev (next cd))) (update cd s))
      (twice () ()) ((Input.words () 1).read cd) s := by
  refine .perform (KVStorage.ownsOfNe first) (fun _ h => h.elim) ?_
  intro y t reply
  have ok : y = next cd ∧ ∀ j, t j = s.set (wrap256 (key cd)) (wrap256 (key cd)) j := reply.down
  obtain ⟨eq,same⟩ := ok
  subst y
  have own : t (wrap256 (next cd)) ≠ none := by
    rw [same, PMap.set_other s distinct]
    exact second
  refine .muTilde (.perform (KVStorage.ownsOfNe own) (fun _ h => h.elim) ?_)
  intro z u reply
  have ok' : z = WordArith.prev (next cd) ∧ ∀ j, u j = t.set (wrap256 (next cd)) (wrap256 (next cd)) j :=
    reply.down
  exact .covar ⟨congrArg Sum.inl ok'.1, fun j =>
    (ok'.2 j).trans (KVStorage.setCongr same _ _ _)⟩

private def compiled := (program canWrite writer run compiler effects byte ()).toOption.get
  (by decide +kernel)

def code : List Opcode := (assemble compiled.fragment).get (by decide +kernel)

/-- Both stores update owned slots. The executing code can never touch the
caller frame, including at intermediate PCs in either invocation. -/
theorem framed (cd : CallData) (present : cd.present = true) {sent held whole : Mem}
    (σ : PRSA.Sep sent held whole) (st : Storage) (ref : Refines whole st)
    (distinct : wrap256 (next cd) ≠ wrap256 (key cd))
    (first : sent (wrap256 (key cd)) ≠ none) (second : sent (wrap256 (next cd)) ≠ none) :
    ∃ g st' whole', Machine.EndsIn cd code (permits False (fun q => sent q ≠ none ∧ held q = none))
      ⟨0, [], World.entry st⟩ g (.returned (beBytes 32 (WordArith.prev (next cd))) st' []) ∧
      Refines whole' st' ∧ Nonempty (PRSA.Sep (update cd sent) held whole') ∧
      ∀ j, sent j = none → st' j = st j := by
  have v := verify cd sent distinct first second
  obtain ⟨out,path,post⟩ := v.total service.ev
  rcases out with stop | ⟨y,after⟩
  · exact PEmpty.elim post
  have ok : y = Sum.inl (WordArith.prev (next cd)) ∧ ∀ j, after j = update cd sent j := post.down
  rcases ok with ⟨rfl,same⟩
  have asm : assemble compiled.fragment = some code := (Option.some_get _).symm
  obtain ⟨g,dst,t,_,ends,_,valid,kept,logs,_,sep⟩ :=
    compiled.framed frame asm cd σ (World.entry st) ⟨ref,present⟩ v path
  rw [logs (fun h => h),ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
  exact ⟨g,dst.storage,t,ends.mono (permitsFrame σ),valid.1,by obtain ⟨sp⟩ := sep; exact ⟨KVStorage.rejoin same sp⟩,
    fun j free => kept (fun _ h => h) j (fun own => own free)⟩

set_option backward.match.sparseCases false in
private def observed :=
  match Machine.run (CallData.ofWords 0 0 [7]) code 80 ⟨0,[],World.entry (fun _ => 77)⟩ with
  | some (g,.returned bytes st [] _ _) => some (g,bytes,st 7,st 6,st 5)
  | _ => none

theorem metrics :
    codeSize code = 34 ∧ compiled.fragment.maxStack = 4 ∧
    observed = some (44309,beBytes 32 5,7,6,77) := by decide +kernel

end Sonatina.Typed.Lower.Calls.Checks.Writes

namespace Sonatina.Typed.Lower.Calls.Checks.Sparse
open Prelude Sequent

private abbrev Lang : Sig := ⟨Unit,WordArith (),Abort⟩
private abbrev pureWord : PureOp Lang V := WordArith.nat (V := V) (w := ()) rfl

private def leaf : Runtime Lang Unit Unit where
  machine := Abort.machine ()
  spec := Abort.spec.{0,0,0,0,0} ()
  ev := Abort.evidence ()
  Refines _ _ _ := True
  Change _ _ w t := t = w
  Allowed _ _ := False
  Reverts _ bytes := bytes = []
  allowedMono _ _ h := h
  refl := rfl
  trans h k := k.trans h

private def sparse : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (L := Lang)
    (types Bool ()) pureWord leaf.spec where
  body
    | false => ⟨[],.skip .nil,_,.keep .nil,.cut (.const .one) .nil .covar⟩
    | true => ⟨[],.skip .nil,[],.skip .nil,.perform .revert .unit .nil .absurd⟩
  pre _ _ _ := PUnit
  post _ _ _ _ _ := PUnit
  verify
    | false, _, _, _ => .cut (.covar ⟨⟩)
    | true, _, _, _ => .perform ⟨⟩ (fun _ _ => ⟨⟩) (fun b => nomatch b)

private def words : PureCompiler (L := Lang) pureWord :=
  fun op h => (compileWord () op h).map fun p => ⟨p.code,p.gas,p.sound⟩

private def abort : EffectCompiler leaf
  | _,_,.revert,_ => some ⟨.emptyRevert (fun _ _ h => h)⟩

private def sample (stopped : Bool) : Option (Sum Bytes Bytes) := do
  let run := sparse.acyclic leaf.machine (fun f => by cases f <;> exact trivial)
  let p ← (program leaf sparse run words abort ⟨0,by decide⟩ stopped).toOption
  let code ← assemble p.fragment
  let (_,out) ← Machine.run (.ofWords 0 0 [7]) code 64 ⟨0,[],World.entry (fun _ => 0)⟩
  return match out with
    | .returned bytes .. => .inr bytes
    | .reverted bytes => .inl bytes

/-- Both callees discard their argument. Only the first has a return occurrence. -/
theorem calls : sample false = some (.inr (beBytes 32 1)) ∧
    sample true = some (.inl []) := by decide +kernel

end Sonatina.Typed.Lower.Calls.Checks.Sparse
