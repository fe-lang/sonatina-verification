import SonatinaExamples.Stele.Compiler
import Frontend.Stele.Table

/-! # EVM linking for a mixed, scalar ABI

A call at the common dispatcher node compiles its checked procedure at
the actual caller height. The jump destination below the argument is
consumed only on normal return. -/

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

private theorem updated {cd : CallData} {s t : State} {w dst : World}
    (ref : refines t cd dst) (ch : change true s t w dst) :
    dst = {w with storage := t.store} := by
  rw [ref.2.1]
  exact ch.2.2.2.2.2.2.2 rfl

def widthPC : Fin 32 := ⟨1,by decide⟩

/-- Returning internal calls preserve the call context and capabilities.
The world relation below separately accounts for the new storage. -/
def Stable (T : Table) : Prop :=
  ∀ x s h y t, T.calls.post () x s h (.inr (y,t)) →
    t.fields = s.fields ∧ s.reads = t.reads ∧ s.writes = t.writes ∧ s.logs = t.logs ∧ t.hash = s.hash ∧ t.aux = s.aux

private def invoke (T : Table) (stable : Stable T) (n : Nat)
    (body : Calls.Routine (Calls.runtime closedRt T.calls T.provider) (.call ()) n) :
    EffectCode (shared T) (.inr (.call ())) n :=
  ⟨.fallible (body.closed widthPC) none (by
    intro cd x s y t w pre eq ref
    have ev := (Calls.runtime closedRt T.calls T.provider).ev (⟨.call (),x⟩,s) pre
    change (Calls.runtime closedRt T.calls T.provider).machine (⟨.call (),x⟩,s) = .inr (y,t) at eq
    rw [eq] at ev
    obtain ⟨fields,reads,writes,logs,hash,aux⟩ := stable _ _ _ _ _ ev
    refine ⟨{w with storage := t.store},⟨fields.trans ref.1,rfl,hash.trans ref.2.2.1,by rw [aux]; exact ref.2.2.2⟩,
      changeStore reads writes logs rfl (congrArg Aux.enabled aux.symm) (congrArg Aux.token aux.symm),?_⟩
    · intro suffix hn code pc stop placed
      obtain ⟨dst,⟨valid,ch⟩,done⟩ := body.runClosed (data := []) placed hn pre eq ref True.intro
      rw [updated valid ch] at done
      exact done)
    (by
      intro cd x s e data w pre eq clean ref suffix hn code pc stop placed
      obtain ⟨_,_,done⟩ := body.runClosed (x := x) (sent := s) (out := .inl e)
        (cd := cd) (data := data) placed hn pre eq ref clean
      exact done)⟩

def sharedEffects (T : Table) (stable : Stable T) : EffectCompiler (shared T)
  | _, _, .inl op, h => (basicEffects true op h).map fun p =>
    ⟨Reply.inject (P₁ := L.Pure) (shared T) Sum.inl p.reply⟩
  | _, _, .inr (.call ()), h =>
    (Calls.compile closedRt T.calls T.provider pureCode (basicEffects true) widthPC () h).toOption.map (invoke T stable h)

def sharedPure : PureCompiler (L := Lc) callOps :=
  fun op h => (pureCode op h).map fun p => ⟨p.code,p.gas,p.sound⟩

def sharedCompiler (T : Table) (stable : Stable T) :
    Backend.Compiler.{0,0,0,0,0,0,0,0,0,0} (L := Lc) (Δ := ABIExits) (Γ := [])
      evmMachine (shared T) callOps Input.empty.read encodeABI
      (Typed.Driver.Metrics (Option Nat)) :=
  Typed.Driver.compiler (L := Lc) (Δ := ABIExits) (shared T) callOps .empty encodeABI
    (fun d => compileToExcept sharedPure (sharedEffects T stable) widthPC .empty d abiReturns)

end SonatinaExamples.Stele
