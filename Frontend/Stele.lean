import Stele
import Sonatina.MiniStele

/-!
# The translation from the Stele syntax of EquiVM to MiniStele

`elabFunction contract name` is the MiniStele function of a transition of a Stele contract,
or the reason for which the transition is not in the fragment.

**Names.** A local variable of MiniStele is a number. The parameters are the first variables,
in the order of their declarations, and each declaration in the body takes the next number.
The locals of Stele are one map for a function, and a declaration in a block stays after the
block. The translation ends the scope of a declaration with its block: it rejects a
declaration of a name that is in scope, and a use of a name after the block of its declaration
has no variable. For a program that the translation accepts, the two rules give the same
variable for each use.

**Storage.** A storage variable of the type `uint256` is one slot, and a storage variable of
the type `uint256[n]` is an array of `n` slots. The slots follow the order of the
declarations, as in the storage layout of Solidity for these types.

**Integers.** The integers of Stele have no bound, and the words of MiniStele are below
`2 ^ 256`. The translation accepts an expression of the type `uint256` when its value in
Stele is below `2 ^ 256` on each run: a literal below `2 ^ 256`, a parameter, a local
variable, a storage read, the value of the call, a division, a remainder, and a cast
`uint256(e)`. Under a cast, the sums, differences, and products of `e` are the operations of
MiniStele modulo `2 ^ 256`, which give the value of the cast. A sum, a difference, or a
product with no cast around it is not in the fragment.

**Booleans.** A boolean is the word `0` or `1`. `&&` and `||` are conditional expressions,
which evaluate the second operand as Stele does.

**Results.** A `return` is the last statement of the body. Each returned expression is the
value of one more local variable of the MiniStele function.

Reference: the Stele syntax and semantics of EquiVM (argotorg/EquiVM, modules `Stele.Syntax`
and `Stele.Semantics`).
-/

set_option autoImplicit false
set_option backward.match.sparseCases false

namespace Frontend

open Sonatina Sonatina.MiniStele

/-- The types of the fragment. -/
inductive Ty where
  | int
  | bool
  deriving DecidableEq, Repr

/-- The reasons for which the translation rejects a program. -/
inductive Error where
  /-- A use of a name that is not a local variable in scope. -/
  | unbound (name : String)
  /-- A declaration of a name that is in scope. -/
  | declared (name : String)
  /-- A reference to storage that is not a slot or an element of an array. -/
  | storage (name : String)
  /-- A storage variable with a type that is not `uint256` or `uint256[n]`. -/
  | storageType (name : String)
  /-- A reference to a part of a local variable. -/
  | localRef (name : String)
  /-- An integer literal that is negative or not below `2 ^ 256`. -/
  | literal
  /-- A sum, a difference, or a product with no cast `uint256(…)` around it. -/
  | uncast
  | notInt
  | notBool
  /-- A declaration whose type differs from the type of its expression. -/
  | declType (name : String)
  /-- An assignment whose expression has a different type from its variable. -/
  | assignType (name : String)
  /-- A conditional expression whose two cases have different types. -/
  | branchTypes
  /-- A comparison of two operands with different types. -/
  | operandTypes
  /-- A type, an operation, an expression, or a statement that is not in the fragment. -/
  | type
  | operation
  | expression
  | statement
  /-- A function whose returned expressions do not match its `uint256` return types. -/
  | returnType
  | noTransition (name : String)
  deriving BEq

/-- The place of a storage variable: one slot, or an array of `len` slots from `base`. -/
inductive Place where
  | slot (k : Nat)
  | array (base len : Nat)
  deriving DecidableEq, Repr

/-- The scope of a translation: the name and the type of each local variable by its number,
with `none` for a variable after the block of its declaration, and the place of each storage
variable. -/
structure Scope where
  vars : List (Option (String × Ty))
  places : List (String × Place)

/-- The number and the type of the local variable in scope with a name. -/
def findVar : List (Option (String × Ty)) → String → Option (Nat × Ty)
  | [], _ => none
  | none :: rest, x => (findVar rest x).map fun r => (r.1 + 1, r.2)
  | some (y, t) :: rest, x =>
      if x == y then some (0, t) else (findVar rest x).map fun r => (r.1 + 1, r.2)

/-- The place of the storage variable with a name. -/
def findPlace : List (String × Place) → String → Option Place
  | [], _ => none
  | (y, p) :: rest, x => if x == y then some p else findPlace rest x

/-- The scope after a block: the scope before the block, with no name for each variable that
the block declares. -/
def Scope.close (outer inner : Scope) : Scope :=
  { outer with
    vars := outer.vars ++ List.replicate (inner.vars.length - outer.vars.length) none }

/-- The type of the fragment for a type of a parameter or of a local variable. -/
def elabType : ABI.ABIType → Except Error Ty
  | .elem (.int (.uint bits)) => if bits.val = 256 then .ok .int else .error .type
  | .elem .bool => .ok .bool
  | _ => .error .type

/-- The places of the storage variables of a contract, from the slot `k`. -/
def elabLayout : Nat → List Stele.StorageDecl → Except Error (List (String × Place))
  | _, [] => .ok []
  | k, d :: rest =>
      match d.ty with
      | .elem (.int (.uint bits)) =>
          if bits.val = 256 then do pure ((d.name, .slot k) :: (← elabLayout (k + 1) rest))
          else .error (.storageType d.name)
      | .array (.elem (.int (.uint bits))) (n + 1) =>
          if bits.val = 256 then
            do pure ((d.name, .array k (n + 1)) :: (← elabLayout (k + (n + 1)) rest))
          else .error (.storageType d.name)
      | _ => .error (.storageType d.name)

/-- An expression of MiniStele with its type. -/
abbrev Typed : Type := Ty × SExpr

def asInt : Typed → Except Error SExpr
  | (.int, e) => .ok e
  | (.bool, _) => .error .notInt

def asBool : Typed → Except Error SExpr
  | (.bool, e) => .ok e
  | (.int, _) => .error .notBool

/-- The word of an integer literal. -/
def elabLit : Int → Except Error Typed
  | .ofNat k => if k < wordMod then .ok (.int, .lit k) else .error .literal
  | .negSucc _ => .error .literal

/-- The expression of an operation with two operands. A sum, a difference, and a product are
not in this list: they have a translation under a cast only. -/
def elabBinary : Stele.BinaryOp → Typed → Typed → Except Error Typed
  | .div, a, b => do pure (.int, .bin .div (← asInt a) (← asInt b))
  | .mod, a, b => do pure (.int, .bin .mod (← asInt a) (← asInt b))
  | .eq, a, b =>
      if a.1 = b.1 then .ok (.bool, .bin .eq a.2 b.2) else .error .operandTypes
  | .ne, a, b =>
      if a.1 = b.1 then .ok (.bool, .bin .eq (.bin .eq a.2 b.2) (.lit 0))
      else .error .operandTypes
  | .lt, a, b => do pure (.bool, .bin .lt (← asInt a) (← asInt b))
  | .gt, a, b => do pure (.bool, .bin .gt (← asInt a) (← asInt b))
  | .le, a, b => do pure (.bool, .bin .eq (.bin .gt (← asInt a) (← asInt b)) (.lit 0))
  | .ge, a, b => do pure (.bool, .bin .eq (.bin .lt (← asInt a) (← asInt b)) (.lit 0))
  | .and, a, b => do pure (.bool, .ite (← asBool a) (← asBool b) (.lit 0))
  | .or, a, b => do pure (.bool, .ite (← asBool a) (.lit 1) (← asBool b))
  | .add, _, _ => .error .uncast
  | .sub, _, _ => .error .uncast
  | .mul, _, _ => .error .uncast
  | _, _, _ => .error .operation

/-- The expression of MiniStele for an expression of Stele, with its type. With `modular`, the
expression is under a cast `uint256(…)`: its word is the value of the Stele expression modulo
`2 ^ 256`. With no `modular`, its word is the value of the Stele expression. -/
def elabExpr (scope : Scope) : Bool → Stele.Expr → Except Error Typed
  | _, .intLit n => elabLit n
  | _, .boolLit b => .ok (.bool, .lit (if b then 1 else 0))
  | _, .var x =>
      match findVar scope.vars x with
      | some r => .ok (r.2, .var r.1)
      | none => .error (.unbound x)
  | _, .env .callvalue => .ok (.int, .callvalue)
  | _, .storage ⟨base, []⟩ =>
      match findPlace scope.places base with
      | some (.slot k) => .ok (.int, .sload k)
      | _ => .error (.storage base)
  | _, .storage ⟨base, [.aindex i]⟩ =>
      match findPlace scope.places base with
      | some (.array b len) => do
          pure (.int, .aload b len (← asInt (← elabExpr scope false i)))
      | _ => .error (.storage base)
  | _, .cast e (.elem (.int (.uint bits))) =>
      if bits.val = 256 then do pure (.int, ← asInt (← elabExpr scope true e))
      else .error .type
  | _, .unary .not a => do
      pure (.bool, .bin .eq (← asBool (← elabExpr scope false a)) (.lit 0))
  | true, .binary .add a b => do
      pure (.int, .bin .add (← asInt (← elabExpr scope true a)) (← asInt (← elabExpr scope true b)))
  | true, .binary .sub a b => do
      pure (.int, .bin .sub (← asInt (← elabExpr scope true a)) (← asInt (← elabExpr scope true b)))
  | true, .binary .mul a b => do
      pure (.int, .bin .mul (← asInt (← elabExpr scope true a)) (← asInt (← elabExpr scope true b)))
  | _, .binary op a b => do
      elabBinary op (← elabExpr scope false a) (← elabExpr scope false b)
  | _, .ite c a b => do
      let c' ← asBool (← elabExpr scope false c)
      let a' ← elabExpr scope false a
      let b' ← elabExpr scope false b
      if a'.1 = b'.1 then pure (b'.1, .ite c' a'.2 b'.2) else throw .branchTypes
  | _, _ => .error .expression

/-- The statement of MiniStele for a write of the word `v` to a storage reference. -/
def elabStore (scope : Scope) (ref : Stele.StorageRef) (v : SExpr) : Except Error SStmt :=
  match ref.steps, findPlace scope.places ref.base with
  | [], some (.slot k) => .ok (.sstore k v)
  | [.aindex i], some (.array b len) => do
      pure (.astore b len (← asInt (← elabExpr scope false i)) v)
  | _, _ => .error (.storage ref.base)

mutual

/-- The statement of MiniStele for one statement of Stele, with the scope after it. -/
def elabStmt (scope : Scope) : Stele.Stmt → Except Error (Scope × SStmt)
  | .letDecl x ty e => do
      if (findVar scope.vars x).isSome then
        throw (.declared x)
      let e' ← elabExpr scope false e
      match ty with
      | some ty =>
          if (← elabType ty) ≠ e'.1 then
            throw (.declType x)
      | none => pure ()
      pure ({ scope with vars := scope.vars ++ [some (x, e'.1)] },
        .assign scope.vars.length e'.2)
  | .assign .localVar ref e =>
      match ref.steps, findVar scope.vars ref.base with
      | [], some r => do
          let e' ← elabExpr scope false e
          if e'.1 = r.2 then pure (scope, .assign r.1 e'.2)
          else throw (.assignType ref.base)
      | _, _ => .error (.localRef ref.base)
  | .assign .storage ref e => do
      let v ← asInt (← elabExpr scope false e)
      pure (scope, ← elabStore scope ref v)
  | .require e => do
      pure (scope, .require (← asBool (← elabExpr scope false e)))
  | .ite c yes no => do
      let c' ← asBool (← elabExpr scope false c)
      let t ← elabBlock scope yes
      let f ← elabBlock (scope.close t.1) no
      pure (scope.close f.1, .ifElse c' t.2 f.2)
  | .while c body => do
      let c' ← asBool (← elabExpr scope false c)
      let b ← elabBlock scope body
      pure (scope.close b.1, .whileLoop c' b.2)
  | _ => .error .statement

/-- The statement of MiniStele for a statement list of Stele, with the scope after it. -/
def elabBlock (scope : Scope) : List Stele.Stmt → Except Error (Scope × SStmt)
  | [] => .ok (scope, .skip)
  | s :: rest => do
      let r ← elabStmt scope s
      let rs ← elabBlock r.1 rest
      pure (rs.1, .seq r.2 rs.2)

end

/-- The local variables of the parameters of a function. -/
def elabParams : List Stele.Param → Except Error (List (Option (String × Ty)))
  | [] => .ok []
  | p :: rest => do
      let vars ← elabParams rest
      if (findVar vars p.name).isSome then
        throw (.declared p.name)
      match ← elabType p.ty with
      | .int => pure (some (p.name, .int) :: vars)
      | .bool => throw .type

/-- A statement list without its last `return`, and the expressions of that `return`. -/
def splitReturn : List Stele.Stmt → List Stele.Stmt × List Stele.Expr
  | [] => ([], [])
  | [.return es] => ([], es)
  | s :: rest => (s :: (splitReturn rest).1, (splitReturn rest).2)

/-- The assignments of the returned expressions to the local variables from `i`, with the
numbers of these variables. -/
def elabReturns (scope : Scope) : List Stele.Expr → Nat → Except Error (SStmt × List Nat)
  | [], _ => .ok (.skip, [])
  | e :: rest, i => do
      let e' ← asInt (← elabExpr scope false e)
      let r ← elabReturns scope rest (i + 1)
      pure (.seq (.assign i e') r.1, i :: r.2)

/-- Each return type is `uint256`. -/
def checkReturnTypes : List ABI.ABIType → Except Error Unit
  | [] => .ok ()
  | ty :: rest => do
      match ← elabType ty with
      | .int => checkReturnTypes rest
      | .bool => throw .returnType

/-- The MiniStele function of a transition of a contract. -/
def elabTransition (contract : Stele.ContractDecl) (t : Stele.TransitionDecl) :
    Except Error SFun := do
  let places ← elabLayout 0 contract.storage
  let params ← elabParams t.params
  let parts := splitReturn t.body
  if parts.2.length ≠ t.returnType.length then
    throw .returnType
  checkReturnTypes t.returnType
  let body ← elabBlock { vars := params, places := places } parts.1
  let rets ← elabReturns body.1 parts.2 body.1.vars.length
  pure
    { params := params.length
      locals := body.1.vars.length + parts.2.length - params.length
      body := .seq body.2 rets.1
      rets := rets.2 }

/-- The transition of a contract with a name. -/
def findTransition : List Stele.TransitionDecl → String → Option Stele.TransitionDecl
  | [], _ => none
  | t :: rest, name => if t.name == name then some t else findTransition rest name

/-- The MiniStele function of the transition of a contract with a name. -/
def elabFunction (contract : Stele.ContractDecl) (name : String) : Except Error SFun :=
  match findTransition contract.transitions name with
  | some t => elabTransition contract t
  | none => .error (.noTransition name)

end Frontend

/-- info: 'Frontend.elabFunction' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.elabFunction

/-- info: 'Frontend.elabLayout' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.elabLayout

/-- info: 'Frontend.instDecidableEqTy' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.instDecidableEqTy

/-- info: 'Frontend.instDecidableEqPlace' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.instDecidableEqPlace

/-- info: 'Frontend.instBEqError' does not depend on any axioms -/
#guard_msgs in
#print axioms Frontend.instBEqError
