import Sonatina.Dialects.Calls
import Sonatina.Dialects.Compose
import Sonatina.Dialects.CallEnv
import Sonatina.Dialects.KVStorage
import Sonatina.Dialects.WordArith
import Sonatina.Dialects.Scalar
import Sonatina.Dialects.Abort
import Sonatina.Sequent.Verify
import Sonatina.Sequent.Fuel

/-! # A word guard controlling a Boolean-keyed heap of bounded amounts -/

set_option autoImplicit false
namespace Sonatina.Checks.Dialects
open Prelude Prelude.Container Sonatina.Sequent

/-- Bit extraction and sign extension are defined over words independent
of the target that carries them. -/
theorem scalarWords :
    (Scalar.byteAt (Scalar.ofNat 30) (Scalar.ofNat 0x12ab)).val = 0x12 ∧
    (Scalar.signextend (Scalar.ofNat 0) (Scalar.ofNat 255)).val = wordMod - 1 ∧
    (Scalar.exp (Scalar.ofNat 2) (Scalar.ofNat 255)).val = 2^255 := by decide +kernel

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

private def machine : Machine (Eff L.Base L.Eff V) Mem Stop :=
  Sig.sumMachine ((KVStorage.machine id id).mapStop Sum.inl) (Abort.machine (.inr ()))

private def spec : DepPoly.{_,_,0,0} ((Eff L.Base L.Eff V).runtime Mem Stop) :=
  Sig.sumSpec ((KVStorage.spec id id).mapStop Sum.inl) (Abort.spec (.inr ()))

private def evidence : Evidence spec machine :=
  Sig.sumEvidence
    ((KVStorage.evidence (V := V) (k := .addr) (v := .amount) id id).mapStop Sum.inl)
    (Abort.evidence (V := V) (R := Mem) (.inr () : Stop))

private def Bad : Stop → Type
  | .inl _ => Unit
  | .inr _ => Empty

private def locality : machine.Local Bad :=
  Sig.sumLocal
    (Machine.Local.mapStop (Bad' := Bad) Sum.inl (fun _ _ => ())
      (KVStorage.localMachine (V := V) (k := .addr) (v := .amount) id id))
    (Abort.localMachine (V := V) (R := Mem) (.inr ()) Bad)

/-- A zero word permits a store and a read of the very same address.
A nonzero word invokes the other provider before any heap access. -/
def guarded : Command L [.base .word, .base .addr, .base .amount] [.base .amount] :=
  .cut (.prim (.inl .iszero) .var) (.left (.right (.right .nil)))
    (.caseSum (.drop (.perform (.inr .revert) .unit .nil .absurd)) (.right (.right .nil)) (.right .nil)
      (.drop (.perform (.inl .store) (.pair .var (.left (.right .nil)) .var)
        (.both (.left .nil)) (.drop (.perform (.inl .load) .var (.left .nil) .covar)))))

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

namespace Calls

/-- One unary callee in each layer of the call graph. -/
abbrev types (_ : Unit) : Ty Asset × Ty Asset := (.base .word, .base .word)

private def earlier : CallTable.{0,0,0,0,0,0,0,0,0,0,0} types ops spec where
  body _ := .full (.cut (.prim (.inl .pred) .var) (.left .nil) .covar)
  pre _ _ _ := PUnit
  post _ x s _ out := PLift (out = .inr (WordArith.prev x,s))
  verify _ _ _ _ := .cut (.covar ⟨rfl⟩)

/-- Input and output supports need not fill the declared ABI. One callee
ignores the argument, and the other also lacks a return occurrence. -/
private def sparse : CallTable.{0,0,0,0,0,0,0,0,0,0,0} (fun _ : Bool => types ()) ops spec where
  body
    | false => ⟨[], .skip .nil, _, .keep .nil, .cut (.const (.inl .one)) .nil .covar⟩
    | true => ⟨[], .skip .nil, [], .skip .nil, .perform (.inr .revert) .unit .nil .absurd⟩
  pre _ _ _ := PUnit
  post f _ s _ out := PLift (out = if f then .inl (.inr ()) else .inr ((1 : Nat),s))
  verify := by
    rintro (_ | _) x s _
    · exact .cut (.covar ⟨rfl⟩)
    · refine .perform ⟨⟩ ?_ (fun x => PEmpty.elim x)
      intro e p
      cases Sum.inl.inj p.down.down
      exact ⟨rfl⟩

theorem sparseRuns (x : Nat) (s : Mem) :
    let run := sparse.acyclicMachine machine (fun f => by cases f <;> exact trivial)
    run (⟨.call false,x⟩,s) = .inr ((1 : Nat),s) ∧
    run (⟨.call true,x⟩,s) = .inl (.inr ()) :=
  ⟨rfl,rfl⟩

private abbrev C := CallOp.sig types
private abbrev Extended := Sig.sum L.Pure L.Eff C.Pure C.Eff

private def composedOps : PureOp Extended V :=
  PureOp.sum (P₂ := C.Pure) ops (fun op => nomatch op)

private def composedSpec : DepPoly.{_,_,0,0} ((Eff Extended.Base Extended.Eff V).runtime Mem Stop) :=
  Sig.sumSpec spec earlier.spec

private def first := earlier.total evidence (fun _ _ _ => ⟨⟩)

private def composedMachine : Machine (Eff Extended.Base Extended.Eff V) Mem Stop :=
  Sig.sumMachine machine first.machine

private def composedEvidence : Evidence composedSpec composedMachine :=
  Sig.sumEvidence evidence (first.evidence evidence)

private def classify : ∀ e, Bad e ⊕ PLift (Bad e → False)
  | .inl _ => .inl ()
  | .inr _ => .inr ⟨Empty.elim⟩

private def composedLocal : composedMachine.Local Bad :=
  Sig.sumLocal locality (first.localMachine locality classify)

/-- The second layer invokes the first twice. Both admissions come from the
same coproduct specification as ordinary storage requests and clean stops. -/
private def later : CallTable.{0,0,0,0,0,0,1,0,0,0,0} (fun _ : PUnit.{2} => types ())
    composedOps composedSpec where
  body _ := .full (.perform (.inr (.call ())) .var (.left .nil) (.muTilde
    (.perform (.inr (.call ())) .var (.left .nil) .covar)))
  pre _ _ _ := PUnit
  post _ x s _ out := PLift (out = .inr (WordArith.prev (WordArith.prev x),s))
  verify := by
    intro _ x s _
    refine .perform ⟨⟩ ?_ ?_
    · intro e stop; cases stop.down
    intro y t first
    cases first.down
    refine .muTilde (.perform ⟨⟩ ?_ ?_)
    · intro e stop; cases stop.down
    intro y t second
    cases second.down
    exact .covar ⟨rfl⟩

private def second := later.total composedEvidence (fun _ _ _ => ⟨⟩)

theorem nested (x : Nat) (s : Mem) :
    second.machine (⟨.call PUnit.unit,x⟩,s) =
      .inr (WordArith.prev (WordArith.prev x),s) :=
  (second.evidence composedEvidence (⟨.call PUnit.unit,x⟩,s) ⟨⟩).down

def nestedLocal : second.machine.Local Bad :=
  second.localMachine composedLocal classify

end Calls

end Sonatina.Checks.Dialects
