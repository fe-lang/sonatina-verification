import Frontend.Stele.Syntax

/-! # Scalar contract fixtures

The source shapes and selector constants follow the pinned EquiVM
Examples/{Truth,Pow,Reuse}/{Spec,Bytecode}.lean. -/

set_option autoImplicit false

namespace Frontend.Stele

def nonpayable : Stmt := .require (.binary .eq (.env .callvalue) (.intLit 0))

def truth : ContractDecl :=
  { name := "Truth"
    transitions := [{
      name := "truth", selector := 0x9e9f51d2, params := [], returnType := some .bool
      body := [nonpayable, .return [.boolLit true]] }] }

def pow : ContractDecl :=
  { name := "Pow"
    transitions := [{
      name := "pow2", selector := 0x442b7ffb, params := [⟨"n",.uint256⟩], returnType := some .uint256
      body := [
        nonpayable, .require (.binary .lt (.var "n") (.intLit 256)),
        .letDecl "r" (some .uint256) (.intLit 1),
        .letDecl "i" (some .uint256) (.intLit 0),
        .while (.binary .lt (.var "i") (.var "n")) [
          .letDecl "r" (some .uint256) (.binary .mul (.var "r") (.intLit 2)),
          .letDecl "i" (some .uint256) (.binary .add (.var "i") (.intLit 1)) ],
        .return [.var "r"] ] }] }

def fTransition : TransitionDecl :=
  { name := "f", selector := 0xb3de648b, params := [⟨"v",.uint256⟩], returnType := some .uint256
    body := [nonpayable,
      .return [.inRange .uint256
        (.binary .add (.binary .mul (.var "v") (.intLit 2)) (.intLit 1))]] }

def gTransition : TransitionDecl :=
  { name := "g", selector := 0xe420264a, params := [⟨"v",.uint256⟩], returnType := none
    body := [nonpayable, .internalCall "f" [.var "v"] "r",
      .assign .storage "s" (.var "r")] }

def reuse : ContractDecl :=
  { name := "C", storage := [{name := "s", ty := .uint256, slot := 0}]
    transitions := [fTransition,gTransition] }

end Frontend.Stele
