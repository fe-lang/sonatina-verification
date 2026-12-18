import Sonatina.Frontend
import Backend.Evm.Checks.Spill.Monitor
import Backend.Evm.Checks.Spill.Inputs
import Backend.Evm.Dialects.WordArith
import Backend.Evm.Dialects.CallEnv
import Backend.Evm.Dialects.Compose
import Backend.Evm.Driver
import Backend.Evm.Lower

/-! # Pressure, wide values, captured joins and placement policy -/

set_option autoImplicit false
namespace Sonatina.Checks.Spill
open Prelude Sequent Binding Typed Typed.Lower

abbrev Words := WordArith.sig true
abbrev Fields := CallEnv.sig true
abbrev L := Sig.sum Words.Pure Words.Eff Fields.Pure Fields.Eff
abbrev Term (n : Nat) := Command L (env n) [W]

def ops : PureOp L V :=
  PureOp.sum (WordArith.nat (w := true) (V := V) rfl) (fun op => nomatch op)

private def aggregate (n : Nat) : Producer L W (env n) := reduceWords (.inl .zero) (.inl .add) n

/-- The second to last input is also consumed independently of the sum. -/
private def shared : (n : Nat) → Cover (env (n+2)) [W] (env (n+2))
  | 0 => .both (.left .nil)
  | n+1 => .left (shared n)

def flat : Term 20 :=
  .cut (.prim (.inl .add) (.pair (aggregate 20) (shared 18) .var))
    (Cover.allRight _).flip .covar

private def tuple : Nat → Ty Bool
  | 0 => W
  | n+1 => .tensor W (tuple n)

private def pack : (n : Nat) → Producer L (tuple n) (env (n+1))
  | 0 => .var
  | n+1 => .pair .var (.left (.allRight _)) (pack n)

private def appendLast : (n : Nat) → Cover (env n) [W] (env (n+1))
  | 0 => .right .nil
  | n+1 => .left (appendLast n)

/-- Drop the twentieth word while keeping a nineteen-word tensor. Route that
entire value and select its last word, dropping the other eighteen. -/
def tensor : Term 20 :=
  let prefix19 := Producer.pair (pack 17) (appendLast 18) .var
  .cut (.pair prefix19 (appendLast 19) .var) (Cover.allRight _).flip
    (.splitFst (.cut .var (.left .nil)
      (.splitSnd (.cut .var (.left .nil) .covar))))

/-- A nineteen-word payload jumps past a captured twenty-word tuple.
The entire transfer is PUSH2 plus JUMP, independent of the capture. -/
theorem wideBypass :
    let ex : Exits 0 [W, tuple 18, W] :=
      .push [] (.push [] (Exits.terminal (Δ := [W]) (.word,⟨⟩)))
    (transfer ⟨1, by decide⟩ ex (.there .here) false).map
      (fun t => (t.block.body.byteSize, t.block.gas)) = some (4,some 11) := by decide +kernel

private def dispatch : Command L [W] [W, W] :=
  .cut (.prim (.inl .iszero) .var) (.left .nil) (.caseSum
    (.drop (.cut (.const (.inl .one)) .nil .covar)) .nil (.left (.right .nil))
    (.drop (.cut (.const (.inl .zero)) .nil .covar)))

/-- A nonzero flag returns to the handler with 1. A zero flag skips the
nineteen captured words and returns 0 directly. -/
def captured : Term 20 :=
  .join dispatch (.left (.allRight _)) (.both .nil) (.muTilde
    (.cut (aggregate 20) (Cover.allRight _).flip .covar))

private def bindPredecessors : (n k : Nat) → Term (k+1)
  | 0, k => .cut (aggregate (k+1)) (Cover.allRight _).flip .covar
  | n+1, k => .cut (.prim (.inl .pred) .var) (.both (.allRight _))
      (.muTilde (bindPredecessors n (k+1)))

/-- Twelve live words from one environment read, including the original. -/
def medium : Term 0 :=
  .perform (.inr .caller) .unit .nil (.muTilde (bindPredecessors 11 0))

private def rt : Runtime L CallData Empty where
  machine := Sig.sumMachine (fun q => nomatch q.1.op)
    (CallEnv.machine (w := true) (V := V) callFields)
  spec := Container.DepPoly.trivial.{_,_,0,0} _
  ev := fun _ _ => ⟨⟩
  Refines s cd _ := s = cd
  Change _ _ a b := b.storage = a.storage ∧ b.logs = a.logs
  Reverts _ _ := False
  Allowed _ _ := False
  allowedMono _ _ h := h
  refl := ⟨rfl,rfl⟩
  trans x y := ⟨y.1.trans x.1,y.2.trans x.2⟩

private theorem safe : SpillSafe rt 64 := ⟨fun h e _ =>
    let st := congrArg World.storage e
    let lg := congrArg World.logs e
    ⟨h,st,lg⟩⟩

private def compiler : PureCompiler (L := L) ops :=
  PureCompiler.sum (E₁ := Words.Eff) (E₂ := Fields.Eff)
    (compileWord true) (fun op => nomatch op)

private def effects : EffectCompiler (rt.protect 64) :=
  EffectCompiler.sum _ (fun op => nomatch op) (compileCallEnv _ (by
    intro req s cd world same
    change s = cd at same
    cases same
    rfl) (fun _ _ e => nomatch e))

/-- The policy varies while the source and calldata ABI remain fixed. -/
def target {n : Nat} (d : Term n) : Typed.Driver.Target Nat (Nat × Option Nat) where
  Lowered _ := StateProgram.{0,0,0,0,0,0} rt ops (inputs n) d
  lower limit := compileSpillingExcept (rt := rt) (ops := ops) compiler effects
    safe limit ⟨1, by decide⟩ (inputs n) d
  fragment p := p.fragment
  gas p := (p.spillSlots, p.gas)
  memoryEnd cost := some (addr cost.1)

variable {n : Nat} {d : Term n}

def answer (d : Term n) (ha : d.isAcyclic) (cd : CallData) : Nat :=
  match rt.machine.run (d.evalFree V ops ha ((inputs n).read cd)) cd with
  | .inl e => nomatch e
  | .inr (z,_) => ExitVal.get z

/-- For every policy admitted by the driver, the emitted code executes the
same sequent on arbitrary calldata and storage without any contract access. -/
theorem executes (hd : d.isAcyclic) (a : Typed.Driver.Artifact (target d))
    (cd : CallData) (st : Storage) :
    ∃ g, Within a.gas.2 g ∧ Machine.EndsIn cd a.code (fun _ => False)
      ⟨0, [], World.entry st⟩ g (.returned (beBytes 32 (answer d hd cd)) st []) := by
  obtain ⟨p,_,asm,_,_,cost⟩ := a.assembled
  have proof : Command.Verify ops rt.spec false (fun _ => PUnit.{1}) d ((inputs n).read cd) cd :=
    Command.Verify.trivial ops d _ cd
  unfold answer
  cases path : rt.machine.run (d.evalFree V ops hd ((inputs n).read cd)) cd with
  | inl e => exact nomatch e
  | inr pair =>
    obtain ⟨z,s⟩ := pair
    obtain ⟨g,dst,le,ends,_,same⟩ :=
      StateProgram.soundFree p asm cd (w := World.entry st) proof hd path rfl
    rw [← cost]
    rw [outputs_single, same.1, same.2,ends.noTransient (fun _ h => h) (fun _ h => h), ends.noSnapshot (fun _ h => h)] at ends
    exact ⟨g, le, ends⟩

set_option backward.match.sparseCases false in
/-- Static byte count, peak stack, slots, gas bound, actual charge and return. -/
def measure (d : Term n) (limit : Nat) (cd : CallData) :
    Option (Nat × Nat × Nat × Option Nat × Nat × Nat) := do
  let ⟨a,_⟩ ← ((target d).prepare limit).toOption
  let some (g, .returned data _ [] _ _) := Machine.run cd
      a.code a.code.length ⟨0, [], World.entry (fun _ => 0)⟩ | none
  return (a.bytes, a.peak, a.gas.1, a.gas.2, g, readBE 32 data)

private def batch (flag : Nat) : CallData :=
  .ofWords 0 0 [flag,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

theorem flatCosts :
    measure flat 14 (batch 1) = some (202,21,9,some 775,427,229) := by decide +kernel

theorem tensorCosts :
    measure tensor 14 (batch 1) = some (318,21,40,some 4109,625,19) := by decide +kernel

/- Keep the compiler reductions for each shared source in one kernel
check. Cache the gas/result tuple instance for the compound decisions. -/
section
local instance : DecidableEq (Nat × Option Nat × Nat × Nat) := inferInstance

private theorem capturedCosts :
    measure captured 14 (batch 1) = some (245,21,9,some 865,460,210) ∧
    measure captured 14 (batch 0) = some (245,21,9,some 865,297,0) := by decide +kernel

theorem resumeCosts :
    measure captured 14 (batch 1) = some (245,21,9,some 865,460,210) := capturedCosts.1

theorem bypassCosts :
    measure captured 14 (batch 0) = some (245,21,9,some 865,297,0) := capturedCosts.2

private theorem policyCosts :
    measure medium 14 (.ofWords 12 0 []) = some (153,13,0,some 419,419,78) ∧
    measure medium 6 (.ofWords 12 0 []) = some (154,6,8,some 772,361,78) := by decide +kernel

theorem stackPolicy :
    measure medium 14 (.ofWords 12 0 []) = some (153,13,0,some 419,419,78) := policyCosts.1

theorem memoryPolicy :
    measure medium 6 (.ofWords 12 0 []) = some (154,6,8,some 772,361,78) := policyCosts.2

end

/-- The last complete spill word fits exactly. Advancing the literal by
one byte or allowing a jump between the address and store is unsafe. -/
theorem writeBoundary :
    let push := Opcode.push ⟨0, by decide⟩
    writesBelow (addr 1) [.push0, push 64, .mstore] = true ∧
    writesBelow (addr 1) [.push0, push 65, .mstore] = false ∧
    writesBelow (addr 1) [.push0, push 64, .jumpdest, .mstore] = false := by decide +kernel

private theorem fromMeasurement {cd : CallData} {limit : Nat} {row}
    (pass : measure d limit cd = some row) :
    ∃ a : Typed.Driver.Artifact (target d), a.source = limit := by
  unfold measure at pass
  cases eq : ((target d).prepare limit).toOption with
  | none => rw [eq] at pass; cases pass
  | some a => exact ⟨a.val,a.property⟩

def total (cd : CallData) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1,i => wrap256 (wrap256 (cd.word i) + total cd n (i+32))

private theorem tailSame {n : Nat} (ρ : Env V (env n)) :
    ((Cover.allRight (env n)).split ρ).2 = ρ := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (ρ.1, ·) (ih ρ.2)

private theorem aggregateCorrect (cd : CallData) (n off : Nat) (small : off + 32*n ≤ 256 ^ (2 : Nat)) :
    (aggregate n).evalVal V ops ((inputs n off).read cd) = total cd n off := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih =>
    have fits : off + 32 + 32*n ≤ 256 ^ (2 : Nat) := by
      rw [Nat.add_right_comm, Nat.add_assoc, ← Nat.mul_succ]
      exact small
    have lt : off < 256 ^ (2 : Nat) :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 32))
        (Nat.le_trans (Nat.le_add_right _ _) fits)
    change wrap256 (Nat.add (wrap256 (cd.word (off % 256 ^ (2 : Nat)))) ((aggregate n).evalVal V ops
      (((Cover.allRight (env n)).split ((inputs n (off+32)).read cd)).2))) = _
    have exactOff : off % 256 ^ (2 : Nat) = off := immediate_exact (w := ⟨1, by decide⟩) lt
    rw [exactOff,tailSame,ih _ fits]
    rfl

theorem flatAnswer (cd : CallData) :
    answer flat trivial cd =
      wrap256 (total cd 20 0 + wrap256 (cd.word 576)) := by
  rw [← aggregateCorrect cd 20 0 (by decide)]
  rfl

theorem tensorAnswer (cd : CallData) :
    answer tensor trivial cd = wrap256 (cd.word 576) := (rfl)

/-- The generated code adds the twentieth word exactly once and the
nineteenth twice. The calldata and initial storage are arbitrary. -/
theorem flatExecution :
    ∃ a : Typed.Driver.Artifact (target flat), a.source = 14 ∧
      ∀ cd st, ∃ g, Within a.gas.2 g ∧ Machine.EndsIn cd a.code (fun _ => False)
        ⟨0, [], World.entry st⟩ g (.returned
          (beBytes 32 (wrap256 (total cd 20 0 + wrap256 (cd.word 576)))) st []) := by
  obtain ⟨a, policy⟩ := fromMeasurement flatCosts
  refine ⟨a, policy, fun cd st => ?_⟩
  rw [← flatAnswer]
  exact executes (d := flat) trivial a cd st

/-- Force evacuation with a one-word limit on a target without CALLER. The
same handler is harmless when skipped and rejected when reachable. -/
private def restricted (d : Term 2) : Checked (List Opcode) := do
  let p ← compileSpillingExcept.{0,0,0,0,0,0} (rt := rt) (ops := ops)
    compiler (fun _ _ => none) safe 1 ⟨1, by decide⟩ (inputs 2) d
  assembleExcept p.fragment

private def wideJoin (live : Bool) : Term 2 :=
  let d : Term 2 := .cut (aggregate 2) (Cover.allRight _).flip .covar
  let k : Frontend.TCons L W (env 2) [W] :=
    ⟨[],thinEmpty _,_,.id _,.drop (.perform (.inr .caller) .unit .nil .covar)⟩
  if live then
    (Frontend.join ⟨_,.id _,_,.keep (.skip .nil),d⟩ k).term
  else
    (Frontend.join ⟨_,.id _,_,.skip (.keep .nil),d⟩ k).term

theorem liveUnsupported : restricted (wideJoin true) =
    .error ⟨[.joinRight,.drop],.unsupportedEffectOp⟩ :=
  Sonatina.Driver.rejected (by decide +kernel)

theorem spilledDeadHandler :
    (restricted (wideJoin false)).isOk = true := by decide +kernel

/-- The counter and part of its captured suffix live in memory. The loop
finishes at a join whose handler reads the caller and selects a terminal
exit. Both exits have their own ABI, with no dispatch on a result tag. -/
def branchLoop : Command L (env 12) [.one,W] :=
  let countdown : Term 12 :=
    .cut .var (.left (.allRight _)) (.loop (.muTilde
      (.cut (.prim (.inl .iszero) .var) (.both (.allRight _))
        (.caseSum
          (.drop (.cut (.prim (.inl .pred) .var) (.left .nil) .covar))
          (.left (.allRight _)) (.left (.right .nil))
          (.drop (.cut (aggregate 11) (Cover.allRight _).flip .covar))))))
  .join countdown (Cover.allRight _).flip (.allRight _)
    (.muTilde (.perform (.inr .caller) .unit (.right .nil) (.muTilde
       (.cut (.prim (.inl .iszero) .var) (.left (.right .nil))
         (.caseSum (.drop (.cut .var (.left .nil) .covar))
             (.left .nil) (.right (.left .nil)) .covar)))))

set_option backward.match.sparseCases false in
private def terminals : Option (Nat × Nat × Nat × Nat × Bytes × Bytes) := do
  let p ← (compilePlacedExcept.{0,0,0,0,0,0} (rt := rt) (ops := ops)
    compiler effects safe 10 ⟨1,by decide⟩ (inputs 12) branchLoop (.unit,.word,⟨⟩)).toOption
  let code ← assemble p.2.fragment
  let run := fun caller => Machine.run (.ofWords caller 0 (2 :: List.range' 1 11))
    code (code.length * 4) ⟨0, [], World.entry (fun _ => 0)⟩
  let some (_, .returned a ..) := run 0 | none
  let some (_, .returned b ..) := run 1 | none
  return (p.1, code.count .stop, code.count .ret, code.count .jumpi, a, b)

local instance : DecidableEq (Nat × Nat × Bytes × Bytes) := inferInstance

theorem mixedTerminals :
    terminals = some (6,1,1,2,[],beBytes 32 66) := by decide +kernel

end Sonatina.Checks.Spill
