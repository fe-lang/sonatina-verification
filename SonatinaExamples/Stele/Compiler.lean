import Frontend.Stele.Dialect
import Backend.Evm

/-! # Scalar ABI compilation

The validation policy selects readable and writable slots separately.
A source transition accounts for each storage access. The word provider
leaves memory, the high-water mark and the event stream unchanged. -/

set_option autoImplicit false
set_option genInjectivity false

namespace SonatinaExamples.Stele
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower _root_.Frontend.Stele

def permits (s : State) : Access → Prop
  | .sload i => s.reads i = true
  | .sstore i => s.writes i = true
  | .log => False

def refines (s : State) (cd : CallData) (w : World) :=
  s.fields = callFields cd ∧ s.store = w.storage

def change (s t : State) (a b : World) :=
  s.reads = t.reads ∧ s.writes = t.writes ∧
  b.memory = a.memory ∧ b.activeWords = a.activeWords ∧ b.logs = a.logs

def rt : Runtime L State Unit where
  machine := machine
  spec := spec
  ev := evidence
  Refines := refines
  Change := change
  Reverts _ data := data = []
  Allowed := permits
  allowedMono := by
    intro s t a b ch q h
    cases q with
    | sload i => exact congrFun ch.1 i |>.trans h
    | sstore i => exact congrFun ch.2.1 i |>.trans h
    | log => exact h
  refl := ⟨rfl,rfl,rfl,rfl,rfl⟩
  trans := by
    rintro _ _ _ _ _ _ ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩
    exact ⟨a.trans f,b.trans g,h.trans c,i.trans d,j.trans e⟩

/-- ABI offsets and selectors fit shorter immediates. Keep arbitrary words
on the existing PUSH32 path. The width witness checks the emitted value. -/
private def immediate (n : Nat) : {w : Fin 32 // n % 256 ^ (w.val + 1) = wrap256 n} :=
  if h : n % 256^(0+1) = wrap256 n then ⟨⟨0,by decide⟩,h⟩
  else if h : n % 256^(1+1) = wrap256 n then ⟨⟨1,by decide⟩,h⟩
  else if h : n % 256^(3+1) = wrap256 n then ⟨⟨3,by decide⟩,h⟩
  else ⟨⟨31,by decide⟩,congrArg (fun m => n % m) (by decide : 256^32 = wordMod)⟩

set_option backward.match.sparseCases false in
def pureCode : PureCompiler (L := L) ops
  | _, _, .literal n, _ => some ⟨.push (immediate n).val n,3,by
      intro cd x s hs
      change Runs _ cd s (wrap256 n :: s) _
      obtain ⟨w,ok⟩ := immediate n
      dsimp only
      rw [← ok]
      exact Runs.push _ _ hs⟩
  | _, _, op, h => (compileWord () op h).map fun p => ⟨p.code,p.gas,p.sound⟩

private def fields : EffectCompiler
    (rt.restrict (P₁ := (CallEnv.sig ()).Pure) (E₁ := CallEnv ()) Sum.inl) :=
  compileCallEnv _ (by
    intro req s cd w ref
    change Sum.inr (CallEnv.read (V := Lower.V) s.fields req.op req.arg,s) = _
    rw [ref.1])
    (by intro _ _ _ _ bad; cases bad)

def effects : EffectCompiler rt
  | _, _, .inl op, h => (fields op h).map fun p =>
    ⟨Reply.inject rt Sum.inl p.reply⟩
  | _, _, .inr (.inl .load), _ => some ⟨.returning .sload (some 2100) (by
    intro cd x s y t w pre eq ref
    cases eq
    refine ⟨w,ref,rt.refl,?_⟩
    intro l hl
    change RunsWith _ cd _ (x :: l) w (wrap256 (s.store (wrap256 x)) :: l) w _
    rw [ref.2]
    exact RunsWith.sload hl w pre.down) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inl .store), _ => some ⟨.returning .sstore (some 22100) (by
    rintro cd ⟨k,x⟩ s y t w pre eq ref
    cases eq
    refine ⟨{w with storage := Machine.store w.storage k x},⟨ref.1,?_⟩,
      ⟨rfl,rfl,rfl,rfl,rfl⟩,fun _ hl => RunsWith.sstore hl w pre.down⟩
    exact congrArg (fun st => Machine.store st k x) ref.2) (fun _ _ _ _ bad => by cases bad)⟩
  | _, _, .inr (.inr .revert), _ => some ⟨.emptyRevert (fun _ _ h => h)⟩

abbrev Term := Command L [W] []

/-- Choose the ABI result layout independently of scalar elaboration. -/
def compilerFor {A : Sonatina.Sequent.Ty Unit} (ret : ReturnCode A) :
    Backend.Compiler.{0,0,0,0,0,0,0,0,0,0} (L := L) (A := A) (Γ := []) evmMachine rt ops
      Input.empty.read ret.encode (Typed.Driver.Metrics (Option Nat)) :=
  Typed.Driver.compiler (L := L) (A := A) rt ops .empty ret.encode
    (fun d => compileToExcept pureCode effects ⟨1,by decide⟩ .empty d ret)

def compiler := compilerFor (ReturnCode.word (a := ()))

abbrev Artifact (d : Term) := {a : Sonatina.Driver.Artifact compiler.target // a.source = d}

def compile (d : Term) : Checked (Artifact d) := compiler.target.prepare d

def entry (cd : CallData) (w : World) : State := ⟨callFields cd,w.storage,fun _ => false,fun _ => false⟩

def outcome (w : World) : Option Nat → Outcome
  | some n => .returned (beBytes 32 n) w.storage w.logs
  | none => .reverted []

theorem execute {d : Term} (a : Artifact d) (cd : CallData) (w : World) (expected : Option Nat)
    (v : Command.Verify ops spec true (_root_.Frontend.Stele.Result (entry cd w) expected)
      d ⟨⟩ (entry cd w)) :
    ∃ g, Within a.val.metrics.gas g ∧
      Machine.EndsIn cd a.val.code (fun _ => False) ⟨0,[],w⟩ g (outcome w expected) := by
  rcases a with ⟨a,rfl⟩
  obtain ⟨⟨p,code,bound⟩⟩ := compiler.certify a
  change p.bound = a.metrics.gas at bound
  rw [← code,← bound]
  have run := p.ofTotal cd (w := w) ⟨rfl,rfl⟩ v (fun _ _ => ⟨[],rfl⟩)
  have empty : ∀ z, permits (entry cd w) z → False := by intro z h; cases z <;> cases h
  rcases run with ⟨e | ⟨z,t⟩,_,receipt,done⟩
  · obtain ⟨data,clean,g,le,ends⟩ := done
    cases clean
    rw [receipt.down]
    exact ⟨g,le,ends.mono empty⟩
  · obtain ⟨g,dst,le,ends,ref,ch⟩ := done
    obtain ⟨value,rfl⟩ := receipt.down
    change Machine.EndsIn _ _ _ _ _ (.returned _ dst.storage dst.logs) at ends
    rw [← ref.2,ch.2.2.2.2] at ends
    rw [value]
    exact ⟨g,le,ends.mono empty⟩

end SonatinaExamples.Stele
