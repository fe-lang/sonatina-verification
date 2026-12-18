import SonatinaExamples.Stele.Compiler
import Frontend.Stele.Table

/-! # EVM linking for a mixed, scalar ABI

The dispatcher resolves each internal call through one relative entry.
Calls and primitive effects share the same continuation lowering. -/

set_option autoImplicit false
namespace SonatinaExamples.Stele
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower _root_.Frontend.Stele

/-- Each ABI exit carries its own terminator. Only the ports used by a given
dispatcher survive the term's exit thinning. -/
def abiReturns : Prelude.All ReturnCode ABIExits := (.unit,.word,⟨⟩)

def encodeABI : ExitVal Lower.V ABIExits → Bytes := encodeReturns abiReturns

def shared (T : Table) : Runtime Lc State Unit where
  machine := Table.machine T
  spec := Table.spec T
  ev := Table.evidence T
  Refines := closedRt.Refines
  Change := closedRt.Change
  Reverts := closedRt.Reverts
  Allowed := closedRt.Allowed
  allowedMono := closedRt.allowedMono
  refl := closedRt.refl
  trans := closedRt.trans

def widthPC : Fin 32 := ⟨1,by decide⟩

private def library (T : Table) : Checked (Calls.Library (shared T) (fun _ => False)) := do
  let body ← Calls.compile closedRt T.calls T.provider pureCode (basicEffects true) widthPC ()
  let r : Calls.Routine (shared T) (.inr (.call ())) := ⟨body.body,body.sound,body.trap⟩
  return ⟨[r.entry],by
    intro A B op
    cases op with
    | inl => exact none
    | inr call =>
      cases call with
      | call f => cases f; exact some ⟨r,.here⟩⟩

private def primitives (T : Table) : EffectCompiler (shared T)
  | _, _, .inl op, h => (basicEffects true op h).map fun p =>
    ⟨Reply.inject (P₁ := L.Pure) (shared T) Sum.inl p.reply⟩
  | _, _, .inr _, _ => none

def sharedPure : PureCompiler (L := Lc) callOps :=
  fun op h => (pureCode op h).map fun p => ⟨p.code,p.gas,p.sound⟩

def sharedCompiler (T : Table) :
    Backend.Compiler.{0,0,0,0,0,0,0,0,0,0} (L := Lc) (Δ := ABIExits) (Γ := [])
      evmMachine (shared T) callOps Input.empty.read encodeABI
      (Typed.Driver.Metrics (Option Nat)) :=
  Typed.Driver.compiler (L := Lc) (Δ := ABIExits) (shared T) callOps .empty encodeABI
    (fun d => do compileToExcept sharedPure (primitives T) widthPC .empty d abiReturns (← library T))

end SonatinaExamples.Stele
