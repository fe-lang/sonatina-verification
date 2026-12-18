import Sonatina.Frontend
import Backend.Reg.Primitives

/-! An open countdown uses unbounded addition on the contents of one owned
cell. A captured Boolean selects return or rollback after the final write. -/

set_option autoImplicit false
namespace Sonatina.Reg.Checks.Counter
open Prelude Sequent Cells

private abbrev Bit : Ty Kind := .sum .one .one
private abbrev Exits := [N,N]

private def zero : Producer Lang N [] := .const (.inl (.constant 0))

private def increment : Command Lang [N] [N] :=
  .perform (.inl .load) zero (.right .nil) (.muTilde
    (.perform (.inl .store)
      (.pair zero (.right .nil) (.prim (.inl .succ) .var))
      (.left (.right .nil))
      (.drop (.cut (.prim (.inl .pred) .var) (.left .nil) .covar))))

/-- The pair's second component is unused at its binder. -/
private def answer : Command Lang [] [N] :=
  .perform (.inl .load) zero .nil (.muTilde
    (.cut (.pair .var (.left .nil) zero) (.left .nil)
      (.splitFst (.cut .var (.left .nil) .covar))))

private def finish : Command Lang [B] [N] :=
  .cut (.prim (.inl .test) .var) (.left .nil)
    (.caseSum (.drop (.perform (.inr .revert) .unit .nil .absurd)) .nil (.right .nil) (.drop answer))

private def body : Consumer Lang N [B] Exits :=
  .muTilde (.cut (.prim (.inl .iszero) .var) (.both (.right .nil))
    (.caseSum (.drop increment) (.left (.right .nil)) (.left (.right .nil)) (.drop finish)))

def countdown : Command Lang [N,B] [N] :=
  .cut .var (.left (.right .nil)) (.loop body)

/-- The only break targets the outer exit, so the local handler is dead. -/
def counter : Command Lang [N,B] [N] :=
  let k : Frontend.TCons Lang N [N,B] [N] :=
    ⟨[], thinEmpty _, _, .id _, .muTilde
      (.perform (.inl .store) (.pair zero (.right .nil) .var) (.both .nil)
        (.drop (.cut .var (.left .nil) .covar)))⟩
  (Frontend.join ⟨_, .id _, _, .skip (.keep .nil), countdown⟩ k).term

def Receipt (old n : Nat) (commit : Bool) :
    Relational.Out Mem Stop (ExitVal Value [N]) → Type
  | .inl (.inl _) => Empty
  | .inl (.inr _) => PLift (commit = false)
  | .inr (x,t) => (last : Nat) × PLift (commit = true ∧ last = old+n ∧ ExitVal.get x = last) ×
      Heap.PointsTo 0 last t

def verify {s : Mem} {old : Nat} (own : Heap.PointsTo 0 old s)
    (n : Nat) (commit : Bool) :
    Command.Verify ops spec true (Receipt old n commit) counter (n,commit,⟨⟩) s := by
  let inv := fun (m : Nat) (a : Nat) (t : Mem) =>
    PLift (a = m) × ((x : Nat) × PLift (x + m = old + n) × Heap.PointsTo 0 x t)
  refine .cut (.loopCount inv n ⟨⟨rfl⟩,old,⟨rfl⟩,own⟩ ?_)
  rintro m a t ⟨⟨eq⟩,x,⟨sum⟩,cell⟩
  cases eq
  cases m with
  | zero =>
    refine .muTilde (.cut (.inr (.drop (.cut ?_))))
    cases commit with
    | false =>
      refine .inl (.drop (.perform ⟨⟩ ?_ (fun z => PEmpty.elim z)))
      intro e stopped
      cases Sum.inl.inj stopped.down.down
      exact ⟨rfl⟩
    | true =>
      refine .inr (.drop (.perform ⟨x,cell⟩ (fun _ stop => PEmpty.elim stop.2) ?_))
      intro y u loaded
      exact .muTilde (.cut (.splitFst (.cut (.covar ⟨x,⟨rfl,sum,loaded.down.1.down⟩,loaded.down.2⟩))))
  | succ m =>
    refine .muTilde (.cut (.inl (.drop (.perform ⟨x,cell⟩ (fun _ stop => PEmpty.elim stop.2) ?_))))
    intro y u loaded
    have eq : y = x := loaded.down.1.down
    cases eq
    refine .muTilde (.perform ⟨x,loaded.down.2⟩ (fun _ stop => PEmpty.elim stop.2) ?_)
    intro _ _ updated
    exact .drop (.cut (.covar ⟨m,⟨Nat.lt_succ_self m⟩,⟨rfl⟩,x+1,
      ⟨(Nat.succ_add x m).trans sum⟩,updated.down⟩))

end Sonatina.Reg.Checks.Counter
