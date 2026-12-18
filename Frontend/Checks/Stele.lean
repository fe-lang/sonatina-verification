import Frontend.Stele.Constructor
import Frontend.Stele
import Frontend.Stele.Contracts

/-! # Scalar ABI, scoped assignments and call resolution -/

set_option autoImplicit false
set_option genInjectivity false

namespace Frontend.Checks.Stele
open Frontend.Stele Sonatina.Sequent

private def state (arg : Nat := 1) : State where
  fields := ⟨7,0,36,fun off => if off == 0 then 42 * 2^224 else arg⟩
  store := fun _ => 23

private def fixture (ty : Frontend.Stele.Ty) (stmts : List Stmt) : ContractDecl :=
  { name := "Example"
    transitions := [{
      name := "main", selector := 42, params := [⟨"x",ty⟩], returnType := some .uint256
      body := stmts }] }

private def test (e : Expr) : ContractDecl :=
  fixture .uint256 [.return [e]]

private def localError (c : ContractDecl) : Option SteleError :=
  match elaborate c with
  | .error e => some e
  | .ok _ => none

private def lookupMap (keys : Keys) (leaf : Frontend.Stele.Ty := .uint256) : ContractDecl :=
  { test (.mapped "m" keys) with storage := [⟨⟨"m",leaf⟩,0,[.bool,.address,.uint256]⟩] }

private def indices := Keys.cons (.boolLit true) (.cons (.env .caller) (.cons (.var "x") .nil))

theorem nestedKeys : localError (lookupMap indices) = none := by decide +kernel

theorem rejectMissingIndex : localError (lookupMap (.cons (.boolLit true) .nil)) =
    some (.unsupported "mapping key count") := by decide +kernel

theorem rejectWrongKeyType : localError (lookupMap (.cons (.var "x") .nil)) =
    some (.expected .bool .uint256) := by decide +kernel

theorem rejectMappingLeaf : localError (lookupMap indices .bool) =
    some (.expected .uint256 .bool) := by decide +kernel

theorem rejectIndexedScalar : localError
    { test (.mapped "m" .nil) with storage := [⟨⟨"m",.bool⟩,0,[]⟩] } =
    some (.unsupported "scalar cannot be indexed") := by decide +kernel

theorem unknown :
    localError (test (.var "missing")) = some (.unknownLocal "missing") := by decide +kernel

theorem incorrectReturn :
    localError (test (.boolLit true)) = some (.expected .uint256 .bool) := by decide +kernel

theorem duplicateSelector :
    localError {reuse with transitions := [fTransition,fTransition]} =
      some (.invalidSelector 0xb3de648b) := by decide +kernel

/-- Each observation distinguishes an elaboration failure, insufficient
fuel, a clean revert and a successful return. -/
private def run (c : ContractDecl) (arg : Nat) : Option (Option (Option Nat)) := do
  let d ← (elaborate c).toOption
  let out := d.eval (ElgotModel.fuel machine ops) ⟨⟩ (state arg) 8
  return out.map fun v => Sum.elim (fun _ => none) (fun r => some (ExitVal.get (V := V) (A := W) r.1)) v

private def locals : ContractDecl := fixture .bool [
  .letDecl "z" none (.intLit 2),
  .ite (.var "x") [.assign .localVar "z" (.intLit 4)] [],
  .return [.var "z"] ]

theorem merge :
    (run locals 1,run locals 0,run locals 2) =
      (some (some (some 4)),some (some (some 2)),some (some none)) := by decide +kernel

private def address : ContractDecl := fixture .address [
  .require (.binary .eq (.env .caller) (.var "x")),
  .return [.intLit 8] ]

theorem sender :
    (run address 7,run address 6) = (some (some (some 8)),some (some none)) := by decide +kernel

theorem rejectWideAddress :
    run (fixture .address [.return [.intLit 8]]) (2^160) = some (some none) := by decide +kernel

theorem returnBranches :
    run (fixture .bool [.ite (.var "x")
      [.return [.intLit 3]] [.return [.intLit 5]]]) 0 = some (some (some 5)) := by decide +kernel

theorem ambiguousIntermediate :
    localError (test (.inRange .uint256 (.binary .sub
      (.binary .mul (.var "x") (.intLit 2)) (.var "x")))) =
      some (.unsupported "unbounded intermediate in checked expression") := by decide +kernel

theorem checkedAdd :
    run (test (.inRange .uint256 (.binary .add (.var "x") (.intLit 1))))
      (Sonatina.wordMod - 1) = some (some none) := by decide +kernel

theorem wrappingAdd :
    run (test (.binary .add (.var "x") (.intLit 1)))
      (Sonatina.wordMod - 1) = some (some (some 0)) := by decide +kernel

theorem checkedMul :
    run (test (.inRange .uint256 (.binary .mul (.var "x") (.intLit 2))))
      (2^255) = some (some none) := by decide +kernel

theorem zeroDivisor :
    run (test (.binary .div (.intLit 1) (.var "x"))) 0 = some (some none) := by decide +kernel

theorem shortCircuit :
    run (fixture .uint256 [
      .require (.binary .or (.boolLit true)
        (.binary .eq (.binary .div (.intLit 1) (.var "x")) (.intLit 0))),
      .return [.intLit 8]]) 0 = some (some (some 8)) := by decide +kernel

private def storage : ContractDecl :=
  { (test (.storage "slot")) with storage := [{name := "slot", ty := .uint256, slot := 0}] }

private def storageTerm := (elaborate storage).toOption.get (by decide +kernel)

theorem readScalar :
    Nonempty (storageTerm.eval (ElgotModel.rel machine ops) ⟨⟩ (state 1)
      (.inr (.inl (23 : Nat),state 1))) :=
  (storageTerm.relIffFuel machine ops _ _ _).mpr ⟨1,rfl⟩

/-- Only g is public. Both the declaration resolver and the forwarding
dispatcher must find f in the internal table. -/
private def internalOnly : ContractDecl :=
  { reuse with functions := [fTransition.toFunctionDecl], transitions := [gTransition] }

theorem internalEntry :
    (elaborateRoutine internalOnly "f").toOption.isSome = true ∧
    (elaborateShared internalOnly "f").toOption.isSome = true := by decide +kernel

theorem noHoistPastDistinctGuard :
    let g := {gTransition with body := .require (.boolLit false) :: gTransition.body}
    (elaborateShared {reuse with transitions := [fTransition,g]} "f").toOption.isSome = false :=
  by decide +kernel

end Frontend.Checks.Stele
