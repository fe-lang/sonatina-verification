import Sonatina.Frontend
import Sonatina.Dialects.WordArith
import Sonatina.Dialects.Abort
import Sonatina.Sequent.Fuel

/-! # Scoped elaboration with differently represented locals -/

set_option autoImplicit false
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
    let d : TCmd L [Flag,N] [N] := returnVal (var (.there .here))
    (Frontend.bind d).term = .drop (.cut .var (.left .nil) .covar) ∧
    (splitPair (Γ := []) d).term = .splitSnd (.cut .var (.left .nil) .covar) :=
  ⟨rfl,rfl⟩

/-- The dead pure right-hand side and its input disappear together. A
split with two dead projections uses the same binder as an ordinary drop. -/
theorem erased :
    let d : TCmd L [N,N] [N] := returnVal (const .one)
    let p : TProd L N [N] := prim .pred (var .here)
    let body : Command L [] [N] := .cut (.const .one) .nil .covar
    letBind p d = ⟨[], .skip .nil, [N], .keep .nil, body⟩ ∧
      splitPair (Γ := []) d = ⟨[], .nil, [N], .keep .nil, .drop body⟩ :=
  ⟨rfl,rfl⟩

def scope : Scope SortName [Flag,N] := (Scope.push .empty "n" N).push "flag" Flag

theorem nearest :
    (scope.push "n" Flag).lookup "n" Flag = .ok .here ∧
    (scope.push "n" Flag).lookup "n" N = .error (.mismatch "n") ∧
    scope.lookup "absent" N = .error (.unknown "absent") :=
  ⟨rfl,rfl,rfl⟩

def updated : Except ScopeError (TCmd L [Flag,N] [N]) := do
  let old ← named (L := L) scope "n" N
  scope.setVar "n" (prim .pred old) fun next => do
    return returnVal (← named (L := L) next "n" N)

theorem rebind :
    updated = .ok ⟨[N], .skip (.keep .nil), [N], .keep .nil, .cut (.prim .pred .var) (.left .nil)
      (.muTilde (.cut .var (.left .nil) .covar))⟩ := rfl

/-- Each branch returns the live counter and flag to the same continuation.
Only the false arm needs the old counter. -/
def merged : TCmd L [Bit,N,Flag] [.tensor Flag N] :=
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
def count : TCmd L [Flag,N] [N] :=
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
    let fail : TCmd L [] [N] := require .revert (inl unit) (returnVal (const .one))
    let pass : TCmd L [] [N] := require .revert (inr unit) (returnVal (const .one))
    fail.term.eval model ⟨⟩ () 0 = some (.inl ()) ∧
    pass.term.eval model ⟨⟩ () 0 = some (.inr (.inl (1 : Nat),())) :=
  ⟨rfl,rfl⟩

/-- The two arm exits have equal types but distinct occurrences. Reducing
the scrutinee removes the head occurrence, making a surrounding handler
unnecessary even when that handler would change the result. -/
theorem bypass :
    let d : TCmd L [] [N,N] :=
      Frontend.cut (inr (const .one)) (Frontend.caseSum (covar .here) (covar (.there .here)))
    let q := d.term.reduce
    let k : TCons L N [] [N] := drop (returnVal (const .zero))
    q.thinΔ = .skip (.keep .nil) ∧
      (Frontend.join q k).term = Command.cut (L := L) (.const .one) .nil .covar :=
  ⟨rfl,rfl⟩

/-- A loop without a back edge is a cut, even with a captured variable. -/
theorem once :
    let k : TCons L N [N] [N,N] :=
      drop (Frontend.cut (var .here) (covar (.there .here)))
    let d := Frontend.loop (L := L) (const .one) k
    d.term = Command.cut (L := L) (.const .one) (.right .nil) (.drop (.cut .var (.left .nil) .covar)) :=
  rfl

/-- Renaming a command with an exit at the second occurrence uses only
thinning composition. The interpreter injects at the third position. -/
theorem embedding (n : Nat) :
    let d : TCmd L [N] [N,N] := Frontend.cut (var .here) (covar (.there .here))
    let r := renameExits (Binding.Thin.skip (x := N) (.id [N,N])) d
    r.term = d.term ∧ r.thinΔ = .skip (.skip (.keep .nil)) ∧
    r.term.evalIn model r.thinΔ (n,⟨⟩) () 0 = some (.inr (.inr (.inr (.inl n)),())) :=
  ⟨rfl,rfl,rfl⟩

end Sonatina.Checks.Builder
