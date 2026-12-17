import Sonatina.Frontend
import Sonatina.Dialects.WordArith
import Sonatina.Dialects.Abort
import Sonatina.Sequent.Fuel

/-! # Scoped elaboration with differently represented locals -/

set_option autoImplicit false
set_option genInjectivity false

namespace Sonatina.Checks.Builder
open Sequent Frontend

inductive SortName where
  | counter | flag
  deriving DecidableEq

abbrev L : Sig := ⟨SortName,WordArith .counter,Abort⟩
abbrev N : Ty SortName := .base .counter
abbrev Flag : Ty SortName := .base .flag
abbrev Bit : Ty SortName := .sum .one .one

abbrev V : SortName → Type
  | .counter => Nat
  | .flag => Bool

abbrev ops : PureOp L V := WordArith.nat (w := .counter) (V := V) rfl
abbrev model := ElgotModel.fuel (L := L) (V := V) (R := Unit) (E := Unit) (fun _ => .inl ()) ops

/-- Two reads of the middle occurrence merge, independently of its
equal-typed neighbour. The flag and trailing counter disappear. -/
theorem shared :
    let x : TProd L N [Flag,N,N] := var (.there .here)
    let p := Frontend.pair x x
    p.thin = .skip (.keep (.skip .nil)) ∧
    p.term = .pair .var (.both .nil) .var := ⟨rfl,rfl⟩

theorem unused :
    let d : TCmd L [N] [Flag,N] := returnVal (var (.there .here))
    (Frontend.bind d).term = .drop (.cut .var (.left .nil) (.covar .here)) ∧
    (splitPair (Γ := []) d).term = .splitSnd (.cut .var (.left .nil) (.covar .here)) :=
  ⟨rfl,rfl⟩

def scope : Scope SortName [Flag,N] := (Scope.push .empty "n" N).push "flag" Flag

theorem nearest :
    (scope.push "n" Flag).lookup "n" Flag = .ok .here ∧
    (scope.push "n" Flag).lookup "n" N = .error (.mismatch "n") ∧
    scope.lookup "absent" N = .error (.unknown "absent") :=
  ⟨rfl,rfl,rfl⟩

def updated : Except ScopeError (TCmd L [N] [Flag,N]) := do
  let old ← named (L := L) scope "n" N
  scope.setVar "n" (prim .pred old) fun next => do
    return returnVal (← named (L := L) next "n" N)

theorem rebind :
    updated = .ok ⟨[N], .skip (.keep .nil), .cut (.prim .pred .var) (.left .nil)
      (.muTilde (.cut .var (.left .nil) (.covar .here)))⟩ := rfl

/-- Each branch returns the live counter and flag to the same continuation.
Only the false arm needs the old counter. -/
def merged : TCmd L [.tensor Flag N] [Bit,N,Flag] :=
  ifThenElse (var .here)
    (returnVal (Frontend.pair (const .one) (var (.there (.there .here)))))
    (returnVal (Frontend.pair (var (.there .here)) (var (.there (.there .here)))))
    (splitPair (returnVal (Frontend.pair (var (.there .here)) (var .here))))

theorem mergeFrame (n : Nat) (b : Bool) :
    merged.term.eval model (.inr ⟨⟩,n,b,⟨⟩) () 0 = some (.inr (.inl (b,(1 : Nat)),())) ∧
    merged.term.eval model (.inl ⟨⟩,n,b,⟨⟩) () 0 = some (.inr (.inl (b,n),())) :=
  ⟨rfl,rfl⟩

/-- The loop carries just i. The limit remains a capture and the unused
flag contributes no support to the entry or back-edge. -/
def count : TCmd L [N] [Flag,N] :=
  whileLoop (const .zero)
    (prim .lt (Frontend.pair (var .here) (var (.there (.there .here)))))
    (returnVal (prim .add (Frontend.pair (var .here) (const .one))))
    (covar .here)

theorem captured :
    count.thin = .skip (.keep .nil) ∧
    count.term.eval model ((3 : Nat),⟨⟩) () 3 = none ∧
    count.term.eval model ((3 : Nat),⟨⟩) () 4 = some (.inr (.inl (3 : Nat),())) :=
  ⟨rfl,rfl,rfl⟩

theorem guard :
    let fail : TCmd L [N] [] := require .revert (inl unit) (returnVal (const .one))
    let pass : TCmd L [N] [] := require .revert (inr unit) (returnVal (const .one))
    fail.term.eval model ⟨⟩ () 0 = some (.inl ()) ∧
    pass.term.eval model ⟨⟩ () 0 = some (.inr (.inl (1 : Nat),())) :=
  ⟨rfl,rfl⟩

end Sonatina.Checks.Builder
