import Sonatina.Dialects.Compose
import Sonatina.Dialects.CallEnv
import Sonatina.Dialects.KVStorage
import Sonatina.Dialects.WordArith
import Sonatina.Dialects.Abort
import Sonatina.Sequent.Verify
import Sonatina.Sequent.Fuel

/-! # A word guard controlling a Boolean-keyed heap of bounded amounts -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Dialects
open Prelude Prelude.Container Sonatina.Sequent

inductive Asset where
  | addr | word | amount

abbrev V : Asset → Type
  | .addr => Bool
  | .word => Nat
  | .amount => Fin 10

abbrev P := WordArith Asset.word
abbrev K := KVStorage Asset.addr .amount
abbrev L := Sig.sum P K (fun _ _ => Empty) Abort
abbrev Mem := Heap Bool (Fin 10)
abbrev Stop := Unit ⊕ Unit

private def ops : PureOp L V :=
  PureOp.sum (P₂ := (Abort.sig Asset).Pure) (WordArith.nat (w := .word) (V := V) rfl) (fun op => nomatch op)

private def machine : Machine (Eff L V) Mem Stop :=
  Sig.sumMachine ((KVStorage.machine id id).mapStop Sum.inl) (Abort.machine (.inr ()))

private def spec : DepPoly.{_,_,0,0} ((Eff L V).runtime Mem Stop) :=
  Sig.sumSpec ((KVStorage.spec id id).mapStop Sum.inl) (Abort.spec (.inr ()))

private def evidence : Evidence spec machine :=
  Sig.sumEvidence
    ((KVStorage.evidence (P := P) (V := V) (k := .addr) (v := .amount) id id).mapStop Sum.inl)
    (Abort.evidence (V := V) (R := Mem) (.inr () : Stop))

private def Bad : Stop → Type
  | .inl _ => Unit
  | .inr _ => Empty

private def locality : machine.Local Bad :=
  Sig.sumLocal
    (Machine.Local.mapStop (Bad' := Bad) Sum.inl (fun _ _ => ())
      (KVStorage.localMachine (P := P) (V := V) (k := .addr) (v := .amount) id id))
    (Abort.localMachine (V := V) (R := Mem) (.inr ()) Bad)

/-- A zero word permits a store and a read of the very same address.
A nonzero word invokes the other provider before any heap access. -/
def guarded : Command L [.base .amount] [.base .word, .base .addr, .base .amount] :=
  .cut (.prim (.inl .iszero) .var) (.left (.right (.right .nil)))
    (.caseSum (.drop (.perform (.inr .revert) .unit .nil .absurd)) (.right (.right .nil))
      (.drop (.perform (.inl .store) (.pair .var (.left (.right .nil)) .var)
        (.both (.left .nil)) (.drop (.perform (.inl .load) .var (.left .nil) (.covar .here))))))

private def Receipt (k : Bool) (a : Fin 10) :
    Relational.Out Mem Stop (ExitVal V [.base .amount]) → Type
  | .inl _ => Empty
  | .inr (y,t) => PLift (ExitVal.get y = a) × Heap.PointsTo k a t

/-- The store's postcondition supplies the load admission. The receipt
identifies the amount returned by the load and the final owned cell. -/
def readBack (k : Bool) (old a : Fin 10) :
    let ρ : Env V [.base .word,.base .addr,.base .amount] := (wordMod,k,a,⟨⟩)
    let s : Mem := PMap.single k old
    let c := guarded.eval (ElgotModel.rel machine ops) ρ
    (o : Relational.Out Mem Stop (ExitVal V [.base .amount])) × c s o × Receipt k a o := by
  intro ρ s c
  suffices h : Command.Verify ops spec true (Receipt k a) guarded ρ s from h.total evidence
  refine .cut ?_
  with_unfolding_all refine .inr ?_
  refine .drop ?_
  refine .perform ⟨old, Heap.PointsTo.single k old⟩ ?_ ?_
  · exact fun _ stop => PEmpty.elim stop.2
  intro _ _ stored
  refine .drop (.perform ⟨a,stored.down⟩ ?_ ?_)
  · exact fun _ stop => PEmpty.elim stop.2
  exact fun _ _ loaded => .covar loaded.down

/-- The same amount is returned on any extension by a disjoint caller. -/
def framed {k : Bool} {old : Fin 10} {frame whole : Mem}
    (σ : PRSA.Sep (PMap.single k old : Mem) frame whole) (a : Fin 10) :
    (t : Mem) × (whole' : Mem) × Heap.PointsTo k a t × PRSA.Sep t frame whole' ×
      guarded.eval (ElgotModel.rel machine ops) (wordMod,k,a,⟨⟩) whole
        (.inr (.inl a,whole')) := by
  obtain ⟨out,run,receipt⟩ := readBack k old a
  cases out with
  | inl => exact Empty.elim receipt
  | inr pair =>
    obtain ⟨y,t⟩ := pair
    obtain ⟨whole',split,path⟩ := guarded.localEval locality ops _ σ run
    cases y with
    | inr z => exact PEmpty.elim z
    | inl v =>
      have same : v = a := receipt.1.down
      cases same
      exact ⟨t,whole',receipt.2,split,path⟩

theorem cleanStop (a : Fin 10) (s : Mem) :
    guarded.eval (ElgotModel.fuel machine ops) (wordMod+1,true,a,⟨⟩) s 0 =
      some (.inl (.inr ())) := by with_unfolding_all rfl

theorem unowned (a : Fin 10) :
    guarded.eval (ElgotModel.fuel machine ops) (wordMod,true,a,⟨⟩) (fun _ => none) 0 =
      some (.inl (.inl ())) := by with_unfolding_all rfl

/-- Even equal-typed store symbols have separate identities. -/
theorem separateStores :
    let left := StoreCap.here (k := Asset.addr) (v := .amount) |>.left K
    let right := StoreCap.here (k := Asset.addr) (v := .amount) |>.right K
    left.project (left.inject .store) = some .store ∧
    right.project (right.inject .store) = some .store ∧
    left.project (right.inject .store) = none ∧ right.project (left.inject .store) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A call environment can be fixed while the heap varies. Even a
nonempty caller extension leaves the answer at every offset intact. -/
def fixedCall (env : CallEnv.Fields Nat) :
    (CallEnv.machine (V := V) (w := Asset.word) (R := Mem) (fun _ => env)).Local Bad :=
  CallEnv.machineLocal (V := V) (w := Asset.word) (R := Mem) (fields := fun _ => env) Bad
    (by intros; rfl)

theorem offsetRead (env : CallEnv.Fields Nat) (s : Mem) (i : Nat) :
    CallEnv.machine (V := V) (w := Asset.word) (R := Mem) (E := Stop) (fun _ => env)
      (⟨.calldataload,i⟩,s) = .inr (env.calldataload i,s) := rfl

end Sonatina.Checks.Dialects
