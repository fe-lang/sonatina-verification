import Backend.Reg.Checks.Counter
import Backend.Reg.Simulation
import Backend.Reg.Dialects
import Sonatina.Backend.Program

/-! # Register results from an owned counter and a retained caller -/

set_option autoImplicit false
namespace Sonatina.Reg.Checks.Counter
open Prelude Sequent Cells

def input : Input tags [N,B] := .load tags fun r => ((r 0).num,(r 1).flag,⟨⟩)

def args (n : Nat) (commit : Bool) : Regs :=
  setReg (argument (.nat n)) 1 (.bool commit)

abbrev Compiled := Backend.Program.{0,0,0,0,0,0,0} regMachine provider ops
  input.read (encodeExit tags [N]) counter

variable {sent frame whole : Mem} {old : Nat}

/-- A single derivation supplies the actual outcome, its dependent
receipt and a confined target execution on every disjoint extension. -/
def checked (p : Compiled) (n : Nat) (commit : Bool) (own : Heap.PointsTo 0 old sent)
    (σ : PRSA.Sep sent frame whole) (w : World) (ref : Refines whole w) :=
  p.framedTotal law (args n commit) σ w ref (verify own n commit)
    (by
      intro e h
      cases e with
      | inl => exact Empty.elim h
      | inr => exact ⟨1,rfl,rfl⟩)

/-- The value extracted from the receipt is both the returned register
and the final contents of cell zero. Every untouched cell is unchanged. -/
def delivered (p : Compiled) (n : Nat) (own : Heap.PointsTo 0 old sent)
    (σ : PRSA.Sep sent frame whole) (w : World) (ref : Refines whole w) :
    {last : Nat // last = old + n ∧ ∃ g t,
      EndsIn (args n true) p.code (Allows sent) w g (.ret 0 (.nat last) t) ∧
      t 0 = last ∧ ∀ i, sent i = none → t i = w i} := by
  obtain ⟨out,_,receipt,h⟩ := checked p n true own σ w ref
  rcases out with (e | e) | ⟨z,s⟩
  · exact Empty.elim receipt
  · exact nomatch receipt.down
  obtain ⟨last,⟨_,sum,eq⟩,cell⟩ := receipt
  refine ⟨last,sum,?_⟩
  obtain ⟨g,t,_,_,run,fresh,_,keep,_,_⟩ := h
  cases z with
  | inr z => exact PEmpty.elim z
  | inl z =>
    change z = last at eq
    subst z
    exact ⟨g,t,run,fresh 0 _ cell.cell,fun i free => keep i (fun own' => own' free)⟩

theorem rolledBack (p : Compiled) (n : Nat) (own : Heap.PointsTo 0 old sent)
    (σ : PRSA.Sep sent frame whole) (w : World) (ref : Refines whole w) :
    ∃ g, EndsIn (args n false) p.code (Allows sent) w g (.abort 1) := by
  obtain ⟨out,_,receipt,h⟩ := checked p n false own σ w ref
  rcases out with (e | e) | ⟨z,s⟩
  · exact Empty.elim receipt
  · obtain ⟨code,clean,g,_,run,_⟩ := h
    obtain ⟨_,rfl⟩ := clean
    exact ⟨g,run⟩
  · exact nomatch receipt.2.1.down.1

end Sonatina.Reg.Checks.Counter
