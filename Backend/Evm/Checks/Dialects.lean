import Sonatina.Frontend
import Backend.Evm.Dialects.Abort
import Backend.Evm.Dialects.CallEnv
import Backend.Evm.Dialects.Compose
import Backend.Evm.Dialects.WordArith
import Backend.Evm.Dialects.KVStorage
import Backend.Evm.Lower.Pure

/-! # EVM execution of composed slices -/

set_option autoImplicit false
namespace Sonatina.Checks.Dialects
open Prelude Sequent Typed Typed.Lower

namespace Fields

abbrev W : Ty Bool := .base true
abbrev Words := WordArith.sig true
abbrev EnvOps := CallEnv.sig true
abbrev L := Sig.sum Words.Pure Words.Eff EnvOps.Pure EnvOps.Eff

def ops : PureOp L V :=
  PureOp.sum
    (WordArith.nat (V := V) (w := true) rfl) (fun e => nomatch e)

def machine : Container.Machine (Eff L.Base L.Eff V) CallData Empty :=
  Sig.sumMachine (fun q => nomatch q.1.op) (CallEnv.machine (w := true) (V := V) callFields)

def rt : Runtime L CallData Empty where
  machine := machine
  spec := machine.graph
  ev := machine.graphEvidence
  Refines s cd _ := s = cd
  Change s t a b := s = t ∧ a = b
  Allowed _ _ := False
  Reverts _ _ := False
  allowedMono _ _ x := x
  refl := ⟨rfl,rfl⟩
  trans x y := ⟨x.1.trans y.1,x.2.trans y.2⟩

def words : PureCompiler (L := L) ops :=
  PureCompiler.sum (E₁ := Words.Eff) (E₂ := EnvOps.Eff)
    (compileWord true) (fun e => nomatch e)

def effects : EffectCompiler rt :=
  EffectCompiler.sum rt (fun e => nomatch e)
    (compileCallEnv _ (by
      intro req s cd world same
      change s = cd at same
      cases same
      rfl) (fun _ _ e => nomatch e))

private def ratio : Producer L W [W,W] :=
  .prim (.inl .div) (.pair .var (.left (.right .nil)) .var)

/-- Read a word at byte offset one, divide by the calldata length,
then subtract the ratio of the call value to the caller. -/
def query : Command L [] [W] :=
  .perform (.inr .caller) .unit .nil (.muTilde
    (.perform (.inr .callvalue) .unit (.right .nil) (.muTilde
      (.perform (.inr .calldatasize) .unit (.right (.right .nil)) (.muTilde
        (.perform (.inr .calldataload) (.const (.inl .one)) (.right (.right (.right .nil)))
          (.muTilde (.cut (.prim (.inl .sub)
            (.pair ratio (.left (.left (.right (.right .nil)))) ratio))
            (.left (.left (.left (.left .nil)))) .covar))))))))

def code : Option (List Opcode) := do
  let p ← compileRel.{0,0,0,0,0,0} (ops := ops) words effects ⟨0,by decide⟩ .empty query
  assemble p.fragment

set_option backward.match.sparseCases false in
def execute (cd : CallData) : Option Bytes := do
  let p ← code
  let some (_, .returned data _ [] _ _) := Machine.run cd p 32 ⟨0, [], World.entry (fun _ => 0)⟩
    | none
  return data

/-- Zero padding gives 51200 at offset one, yielding 51200 / 32 - 9 / 3. -/
theorem unaligned : execute (.ofWords 3 9 [200]) = some (beBytes 32 1597) := by decide +kernel

/-- Empty calldata forces division by zero, then modular subtraction. -/
theorem empty : execute (.ofWords 3 9 []) = some (beBytes 32 (wordMod - 3)) := by decide +kernel

end Fields

namespace Slots

abbrev L := KVStorage.sig false true

private def ops : PureOp L V := fun op => nomatch op

private def lookup : Command L [.base false, .sum .one .one] [.base true] :=
  .cut .var (.right (.left .nil)) (.drop (.perform .load .var (.left .nil) .covar))

private def code (reads : Prop) [Decidable reads] : Option (List Opcode) := do
  let p ← compileRel.{0,0,0,0,0,0} (L := L) (ops := ops)
    (fun op => nomatch op) (compileKV (P := L.Pure) false true id reads (fun _ _ => False)
      (fun _ h => h)) ⟨0,by decide⟩ wordFlag lookup
  assemble p.fragment

/-- Disabling reads rejects the same command before assembly. -/
theorem writeOnly : code False = none := by decide +kernel

set_option backward.match.sparseCases false in
private def load : Option Bytes := do
  let p ← code True
  let s : Storage := fun k => if k = 9 then wordMod + 12 else 1
  let some (_, .returned data _ [] _ _) :=
    Machine.run (.ofWords 0 0 [9]) p 32 ⟨0, [], World.entry s⟩ | none
  return data

theorem normalized : load = some (beBytes 32 12) := by decide +kernel

end Slots

namespace Stop

private abbrev L := Abort.sig Bool
private def ops : PureOp L V := fun op => nomatch op

private def rt : Runtime L Unit Unit where
  machine := Abort.machine ()
  spec := Abort.spec.{0,0,0,0,0} ()
  ev := Abort.evidence ()
  Refines _ _ _ := True
  Change _ _ a b := a = b
  Allowed _ _ := False
  Reverts _ data := data = []
  allowedMono _ _ h := h
  refl := rfl
  trans h k := h.trans k

private def code : Option (List Opcode) := do
  let p ← (compileToExceptIn.{0,0,0,0,0,0} (ops := ops) (fun op => nomatch op)
    (compileAbort rt (fun _ _ h => h)) ⟨0,by decide⟩ .empty (.skip .nil)
      (.perform .revert .unit .nil .absurd) .unit).toOption
  assemble p.fragment

theorem rollback :
    (code.bind fun p => Machine.run (.ofWords 0 0 []) p 3 ⟨0,[],World.entry (fun _ => 0)⟩)
      = some (4,.reverted []) := (rfl)

end Stop

namespace Progress

private abbrev L := WordArith.sig ()
private abbrev ops : PureOp L V := WordArith.nat (w := ()) (V := V) rfl
private abbrev emit := compileUnit.{0,0,0,0,0,0} (rt := silent L)
  (compileWord ()) (fun _ _ => none) ⟨0,by decide⟩ .empty

/-- Immediate breaks require neither fuel nor a target header. -/
private def nested : Command L [] [.one] :=
  let outer : Frontend.TCons L .one [] [.one,.one] :=
    Frontend.drop (Frontend.loop Frontend.unit (Frontend.covar (.there (.there .here))))
  (Frontend.loop Frontend.unit outer).term

theorem firstVisits :
    nested.eval (ElgotModel.fuel (silent L).machine ops) ⟨⟩ () 0 = some (.inr (.inl (), ())) ∧
    (emit nested).bind (fun p => assemble p.fragment) = some [.stop] :=
  ⟨rfl, by decide +kernel⟩

theorem noGas (cd : CallData) (P : Access → Prop) (w : World) {g t}
    (path : Machine.ReachesIn cd [.stop] P ⟨0,[],w⟩ g t) : g = 0 := by
  cases path with
  | refl => rfl
  | step eq => cases eq

private def spin : Command L [] [] := .cut .unit .nil (.loop .covar)

private theorem timeout (i : Nat) :
    spin.evalIn (ElgotModel.fuel (silent L).machine ops) (.skip (.nil) : Binding.Thin [] [.one]) ⟨⟩ () i = none := by
  induction i with
  | zero => rfl
  | succ i ih => exact ih

/-- Every back-edge of the assembled loop traverses a charged header. -/
theorem prefixes (cd : CallData) (w : World) (k : Nat) :
    ∃ g t, k ≤ g ∧ Machine.ReachesIn cd [.jumpdest, .push ⟨0,by decide⟩ 0, .jump]
      (fun _ => False) ⟨0,[],w⟩ g t :=
  ((compileToExceptIn.{0,0,0,0,0,0} (rt := silent L)
    (compileWord ()) (fun _ _ => none) ⟨0,by decide⟩ .empty (.skip .nil) spin .unit).toOption.get (by decide +kernel)).diverges (by decide +kernel) cd
    (Command.VerifyIn.trivial ops (.skip .nil) spin ⟨⟩ ()) (w := w) True.intro timeout k

end Progress
end Sonatina.Checks.Dialects
