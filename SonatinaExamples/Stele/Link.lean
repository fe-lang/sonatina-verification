import SonatinaExamples.Stele.Compiler
import Frontend.Stele.Table

/-! # EVM linking for a mixed, scalar ABI

A call at the common dispatcher node compiles its checked procedure at
the actual caller height. The jump destination below the argument is
consumed only on normal return. -/

set_option autoImplicit false
set_option genInjectivity false

namespace SonatinaExamples.Stele
open Sonatina Sonatina.Sequent Sonatina.Typed Sonatina.Typed.Lower _root_.Frontend.Stele

/-- Byte count zero selects STOP. A nonzero tag selects one full ABI word. -/
def encodePair (x : Nat × Nat) : Bytes := if x.1 = 0 then [] else beBytes 32 x.2

def mixedReturn : ReturnCode Pair where
  encode := encodePair
  code := .block (.seq (.jumpi ⟨1,by decide⟩) (.parallel .nil (.left .nil))
    (.before .pop .stop)) .forward returnWord
  gas := 27
  sound := by
    rintro code pc stop p cd w ⟨len,x⟩
    obtain ⟨k,a,hit,mark,l,r⟩ := p.forward
    obtain ⟨_,test,rest⟩ := l.parallel
    obtain ⟨_,pop,halt⟩ := rest.before
    change Nat at len x
    change ∃ g, g ≤ 27 ∧ Machine.EndsIn cd code _ ⟨pc,[len,x],w⟩ g
      (.returned (if len = 0 then [] else beBytes 32 x) w.storage w.logs w.transient)
    by_cases e : len = 0
    · subst len
      exact ⟨15,by decide, (test.runJumpiZero (s := [x]) rfl cd w).ends
        ((Runs.pop (s := []) (x := x) rfl w pop).ends (runStop halt cd w))⟩
    · rw [if_neg e]
      obtain ⟨g,le,done⟩ := runReturn (allowed := fun _ => False) r cd w x
      exact ⟨14+g,Nat.add_le_add_left le 14,
        ((test.runJumpiNonzero (s := [x]) rfl hit e cd w).trans
          (runDest mark (s := [x]) (by decide : 1 ≤ 1024) cd w)).ends done⟩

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
  obtain ⟨m,a,l,tmem⟩ := ch.2.2.2.2.2.2 rfl
  rw [ref.2.1]
  cases dst
  cases w
  dsimp only at *
  cases m; cases a; cases l; cases tmem
  rfl

def widthPC : Fin 32 := ⟨1,by decide⟩

/-- Returning internal calls preserve the call context and capabilities.
The world relation below separately accounts for the new storage. -/
def Stable (T : Table) : Prop :=
  ∀ x s y t, T.post () x s (.inr (y,t)) →
    t.fields = s.fields ∧ s.reads = t.reads ∧ s.writes = t.writes ∧ s.logs = t.logs ∧ t.hash = s.hash ∧ t.aux = s.aux

private def invoke (T : Table) (stable : Stable T) (n : Nat)
    (body : Calls.Routine (Calls.runtime closedRt T) (.call ()) n) :
    EffectCode (shared T) (.inr (.call ())) n :=
  ⟨.fallible (body.closed widthPC) none (by
    intro cd x s y t w pre eq ref
    have ev := (Calls.runtime closedRt T).ev (⟨.call (),x⟩,s) ⟨⟩
    change (Calls.runtime closedRt T).machine (⟨.call (),x⟩,s) = .inr (y,t) at eq
    rw [eq] at ev
    obtain ⟨fields,reads,writes,logs,hash,aux⟩ := stable _ _ _ _ ev
    refine ⟨{w with storage := t.store},⟨fields.trans ref.1,rfl,hash.trans ref.2.2.1,by rw [aux]; exact ref.2.2.2⟩,
      changeStore reads writes logs rfl rfl rfl rfl (congrArg Aux.enabled aux.symm),?_⟩
    · intro suffix hn code pc stop placed
      obtain ⟨dst,⟨valid,ch⟩,done⟩ := body.runClosed (data := []) placed hn eq ref True.intro
      rw [updated valid ch] at done
      exact done)
    (by
      intro cd x s e data w pre eq clean ref suffix hn code pc stop placed
      obtain ⟨_,_,done⟩ := body.runClosed (x := x) (sent := s) (out := .inl e)
        (cd := cd) (data := data) placed hn eq ref clean
      exact done)⟩

def sharedEffects (T : Table) (stable : Stable T) : EffectCompiler (shared T)
  | _, _, .inl op, h => (basicEffects true op h).map fun p =>
    ⟨Reply.inject (P₁ := L.Pure) (shared T) Sum.inl p.reply⟩
  | _, _, .inr (.call ()), h =>
    (Calls.compile closedRt T pureCode (basicEffects true) widthPC () h).toOption.map (invoke T stable h)

def sharedPure : PureCompiler (L := Lc) callOps :=
  fun op h => (pureCode op h).map fun p => ⟨p.code,p.gas,p.sound⟩

def sharedCompiler (T : Table) (stable : Stable T) :
    Backend.Compiler.{0,0,0,0,0,0,0,0,0,0} (L := Lc) (A := Pair) (Γ := [])
      evmMachine (shared T) callOps Input.empty.read mixedReturn.encode
      (Typed.Driver.Metrics (Option Nat)) :=
  Typed.Driver.compiler (L := Lc) (A := Pair) (shared T) callOps .empty mixedReturn.encode
    (fun d => compileToExcept sharedPure (sharedEffects T stable) widthPC .empty d mixedReturn)

end SonatinaExamples.Stele
