/-! # Scalar Stele runtime declarations

The source ABI carries a selector supplied by the contract producer. Storage
indices refer to full-word scalar slots. Constructors, deployment and dynamic
objects are outside this runtime language. -/

set_option autoImplicit false
set_option genInjectivity false

namespace Frontend.Stele

inductive Ty where
  | uint256 | bool | address
  deriving DecidableEq

inductive EnvField where
  | callvalue | caller

inductive UnaryOp where
  | not

inductive BinaryOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge | and | or

mutual
inductive Expr where
  | intLit (n : Nat)
  | boolLit (b : Bool)
  | var (name : String)
  | env (field : EnvField)
  | storage (name : String)
  | mapped (name : String) (keys : Keys)
  | unary (op : UnaryOp) (e : Expr)
  | binary (op : BinaryOp) (a b : Expr)
  | inRange (ty : Ty) (e : Expr)

/-- Indices ordered from the declared root towards its full-word leaf. -/
inductive Keys where
  | nil
  | cons (key : Expr) (tail : Keys)
end

inductive Location where
  | localVar | storage

inductive Stmt where
  | letDecl (name : String) (ty : Option Ty) (value : Expr)
  | assign (loc : Location) (name : String) (value : Expr)
  | storeMap (name : String) (keys : Keys) (value : Expr)
  | emit (name : String) (args : List Expr)
  | require (cond : Expr)
  | ite (cond : Expr) (yes no : List Stmt)
  | while (cond : Expr) (body : List Stmt)
  | internalCall (name : String) (args : List Expr) (dest : String)
  | return (values : List Expr)

structure Param where
  name : String
  ty : Ty

structure StorageDecl extends Param where
  slot : Nat
  keys : List Ty := []

structure FunctionDecl where
  name : String
  params : List Param
  returnType : Option Ty
  body : List Stmt

structure TransitionDecl extends FunctionDecl where
  selector : Nat

structure ContractDecl where
  name : String
  storage : List StorageDecl := []
  functions : List FunctionDecl := []
  transitions : List TransitionDecl

inductive SteleError where
  | unknownLocal (name : String)
  | unknownSlot (name : String)
  | unknownCallable (name : String)
  | duplicate (name : String)
  | invalidSelector (selector : Nat)
  | invalidSlot (slot : Nat)
  | expected (want got : Ty)
  | invalidReturn
  | unsupported (construct : String)
  deriving DecidableEq

end Frontend.Stele
