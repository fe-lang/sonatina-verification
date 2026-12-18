import Backend.Evm.Lower.Spill

/-! # Acyclic lowering and the pure specialization

Every result with a static budget retains the relational simulation and
a witness for its bound. Pure clients discharge the request specification
with the trivial provider and receive a word-returning program. -/

set_option autoImplicit false
universe u p e r err

namespace Sonatina.Typed.Lower
open Prelude Sonatina.Binding Sonatina.Sequent

variable {L : Sig.{u,p,e}} {Γ : Ctx L.Base} {ops : PureOp L V}
    {R : Type r} {E : Type err} {rt : Runtime L R E} {code : List Opcode}

/-- A successful lowering leaves address and static peak checks to assembly. -/
structure Program (answer : CallData → Nat) where
  fragment : Fragment 0 none ⟨[], []⟩
  gas : Nat
  spillSlots : Nat
  confined : ∀ {code}, assemble fragment = some code → ∀ cd st,
    ∃ g, g ≤ gas ∧ Machine.EndsIn cd code (fun _ => False) ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (answer cd)) st [])

/-- Forget the empty access bound when only the returned word and store matter. -/
theorem Program.sound {answer : CallData → Nat} (p : Program answer)
    (ok : assemble p.fragment = some code) (cd : CallData) (st : Storage) :
    ∃ g, g ≤ p.gas ∧ Machine.Ends cd code ⟨0, [], World.entry st⟩ g
      (.returned (beBytes 32 (answer cd)) st []) := by
  obtain ⟨g, le, run⟩ := p.confined ok cd st
  exact ⟨g, le, run.toEnds⟩

/-- Keep an acyclic certificate only when all primitives provide a finite
budget. The same fragment supports both relational and free execution. -/
def compileStateExcept (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (width : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L Γ [.base a])
    (_ha : d.isAcyclic) :
    Checked ((p : StateProgram rt ops input d) × {b : Nat // p.gas = some b}) := do
  let p ← compileRelExcept compiler effects width input d
  match eq : p.gas with
  | none => .error ⟨[],.unboundedGas⟩
  | some bound => .ok ⟨p, bound, eq⟩

def compileState (compiler : PureCompiler (L := L) ops) (effects : EffectCompiler rt)
    (width : Fin 32) (input : Input Γ) {a : L.Base} (d : Command L Γ [.base a])
    (_ha : d.isAcyclic) :
    Option ((p : StateProgram rt ops input d) × {b : Nat // p.gas = some b}) :=
  (compileStateExcept compiler effects width input d _ha).toOption

def silent (L : Sig) : Runtime L Unit Unit where
  machine := fun _ => .inl ()
  spec := Container.DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines := fun _ _ _ => True
  Change := fun _ _ s t => t.storage = s.storage ∧ t.logs = s.logs
  Reverts := fun _ _ => False
  Allowed := fun _ _ => False
  allowedMono _ _ h := h
  refl := ⟨rfl,rfl⟩
  trans h k := ⟨k.1.trans h.1,k.2.trans h.2⟩

private def pureProgram (input : Input Γ) {a : L.Base} (d : Command L Γ [.base a])
    (hd : d.isStraight) (p : StateProgram.{_,_,_,_,_,0} (silent L) ops input d)
    (bound : Nat) (eq : p.gas = some bound) :
    Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd))) :=
  ⟨p.fragment, bound, p.spillSlots, by
    intro code asm cd st
    have run := Container.Machine.runCongr (d.evalRunPure (LawfulModel.free L V ops) hd (input.read cd))
      (Homotopy.refl (silent L).machine) ()
    have proof : Command.Verify ops (silent L).spec false (fun _ => PUnit.{1}) d (input.read cd) () :=
      Command.Verify.trivial ops d (input.read cd) ()
    obtain ⟨g, dst, le, ends, _, same⟩ :=
      p.soundFree asm cd (w := World.entry st) proof (d.acyclicOfStraight hd) run True.intro
    rw [outputs_single, same.1, same.2, ends.noTransient (fun _ h => h) (fun _ => id), ends.noSnapshot (fun _ => id)] at ends
    rw [eq] at le
    exact ⟨g, le, ends⟩⟩

/-- An acyclic pure command executes without accessing storage or emitting
logs. Every supported primitive preserves the caller's world exactly. -/
def compileWithExcept (compiler : PureCompiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L Γ [.base a]) (hd : d.isStraight) :
    Checked (Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd)))) := do
  let ⟨p, bound, eq⟩ ← compileStateExcept (rt := silent L) compiler (fun _ _ => none)
    width input d (d.acyclicOfStraight hd)
  return pureProgram input d hd p bound eq

def compileWith (compiler : PureCompiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L Γ [.base a]) (hd : d.isStraight) :
    Option (Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd)))) :=
  (compileWithExcept compiler width input d hd).toOption

/-- Lower the same pure command under a stack residency policy. Spilling
may use compiler-owned memory while storage and logs remain untouched. -/
def compilePureSpillingExcept (compiler : PureCompiler (L := L) ops) (stackLimit : Nat)
    (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L Γ [.base a]) (hd : d.isStraight) :
    Checked (Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd)))) := do
  let safe : SpillSafe (silent L) 64 := ⟨fun ref e _ =>
    let st := congrArg World.storage e
    let lg := congrArg World.logs e
    ⟨ref,st,lg⟩⟩
  let p ← compileSpillingExcept (rt := silent L) compiler (fun _ _ => none) safe stackLimit width input d
  match eq : p.gas with
  | some bound => .ok (pureProgram input d hd p bound eq)
  | none => .error ⟨[],.unboundedGas⟩

def compilePureSpilling (compiler : PureCompiler (L := L) ops) (stackLimit : Nat)
    (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L Γ [.base a]) (hd : d.isStraight) :
    Option (Program (fun cd => ExitVal.get (d.runPure V ops hd (input.read cd)))) :=
  (compilePureSpillingExcept compiler stackLimit width input d hd).toOption

/-- End-to-end elimination rule for partial lowering and assembly. The
bound comes from the very program whose emission succeeded. -/
theorem compileWith_sound (compiler : PureCompiler (L := L) ops) (width : Fin 32) (input : Input Γ)
    {a : L.Base} (d : Command L Γ [.base a]) (hd : d.isStraight)
    (ok : (compileWith compiler width input d hd).bind (fun p => assemble p.fragment) = some code)
    (cd : CallData) (st : Nat → Nat) :
    ∃ g, g ≤ ((compileWith compiler width input d hd).map Program.gas).getD 0 ∧
      Machine.Ends cd code ⟨0, [], World.entry st⟩ g
        (.returned (beBytes 32 (ExitVal.get (d.runPure V ops hd (input.read cd)))) st []) := by
  cases h : compileWith compiler width input d hd with
  | none => rw [h] at ok; cases ok
  | some p =>
    rw [h] at ok
    exact p.sound ok cd st

/-- Calldata word zero and a Boolean at byte 32. Zero selects the left arm. -/
def inputs {S : Type u} {a : S} (cd : CallData) : Env V [.base a, .sum .one .one] :=
  (wrap256 (cd.word 0), (if wrap256 (cd.word 32) = 0 then .inl ⟨⟩ else .inr ⟨⟩), ⟨⟩)

def wordFlag {S : Type u} {a : S} : Input [.base a, .sum .one .one] where
  read := inputs
  code := .before (.push ⟨0, by decide⟩ 32) (.before .calldataload
    (.before .iszero (.before .iszero (.before .push0 .calldataload))))
  gas := 17
  sound cd := by
    intro code pc stop st p
    have run := Runs.then (Runs.push (cd := cd) ⟨0, by decide⟩ 32 (s := []) rfl)
      (Runs.then (Runs.calldataload rfl)
        (Runs.then (Runs.iszero rfl) (Runs.then (Runs.iszero rfl)
          (Runs.then (Runs.push0 (s := [_]) rfl) (Runs.calldataload rfl))))) st p
    change Machine.ReachesIn cd code (fun _ => False) _ 17
      ⟨stop,[wrap256 (cd.word 0), if wrap256 (if wrap256 (wrap256 (cd.word 32)) = 0 then 1 else 0) = 0
        then 1 else 0],st⟩ at run
    rw [wrap256_idempotent] at run
    unfold inputs
    split <;> rename_i flag
    · rw [if_pos flag] at run
      exact run
    · rw [if_neg flag] at run
      exact run

/-- Compile using the two-argument calldata convention. -/
def compile (compiler : PureCompiler (L := L) ops) (width : Fin 32) {a b : L.Base}
    (d : Command L [.base a, .sum .one .one] [.base b]) (hd : d.isStraight) :=
  compileWith compiler width wordFlag d hd

end Sonatina.Typed.Lower
