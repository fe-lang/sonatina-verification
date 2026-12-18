import SteleBridge.Admission

/-! # Admission depends on the comparison still holding at the subtraction. -/

set_option autoImplicit false
namespace SteleBridge.Checks
open Frontend.Stele

private def debit (body : List Stmt) : ContractDecl :=
  { name := "Debit", storage := [⟨⟨"balances",.uint256⟩,0,[.address],.full⟩]
    transitions := [⟨⟨"debit",[⟨"n",.uint256⟩],some .uint256,body⟩,1⟩] }

private def balance : Expr := .mapped "balances" (.cons (.env .caller) .nil)
private def pay : Stmt := .return [.binary .sub balance (.var "n")]
private def enough : Stmt := .require (.binary .ge balance (.var "n"))

theorem acceptGe : admit (debit [enough,pay]) = .ok () := rfl

theorem acceptLe : admit (debit [.require (.binary .le (.var "n") balance),pay]) = .ok () := rfl

theorem rejectBareSub : admit (debit [pay]) =
    .error "unchecked arithmetic or invalid range guard" := rfl

theorem rejectChangedAmount : admit (debit [enough,.assign .localVar "n" (.intLit 99),pay]) =
    .error "unchecked arithmetic or invalid range guard" := rfl

theorem rejectChangedBalance : admit (debit [enough,
    .storeMap "balances" (.cons (.env .caller) .nil) (.intLit 0),pay]) =
    .error "unchecked arithmetic or invalid range guard" := rfl

theorem rejectStaleGuardAfterCall :
    admit (debit [enough,.raw .call (.env .caller) (.intLit 0) "ok" "data",pay]) =
      .error "unchecked arithmetic or invalid range guard" := rfl

theorem rejectConditionalGuard :
    admit (debit [.ite (.boolLit false) [enough] [],pay]) =
    .error "unchecked arithmetic or invalid range guard" := rfl

end SteleBridge.Checks
