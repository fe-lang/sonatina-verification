import Frontend.Stele.Procedure

/-! # Scalar Stele runtime declarations

The source ABI carries a selector supplied by the contract producer. Storage
indices refer to byte ranges within persistent or transient slots. Constructors and
dynamic objects are outside this runtime language. -/

set_option autoImplicit false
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

/-- Distinct lookup keys allow constructor locals and immutables to
share a spelling without shadowing each other. -/
inductive BindingName where
  | localVar (name : String)
  | immutable (name : String)
  deriving DecidableEq

structure Param where
  name : String
  ty : Ty

/-- A little-endian byte interval in a 32-byte word. -/
structure Slice where
  offset : Fin 32
  size : Fin 33
  fits : offset.val + size.val - 1 < 32
  deriving DecidableEq

def Slice.full : Slice := ⟨⟨0,by decide⟩,⟨32,by decide⟩,by decide⟩
def Slice.shift (s : Slice) := 8 * s.offset.val
def Slice.bits (s : Slice) := 8 * s.size.val
def Slice.mask (s : Slice) := 2 ^ s.bits - 1
def Slice.whole (s : Slice) := s.offset.val == 0 && s.size.val == 32

structure StorageDecl extends Param where
  slot : Nat
  keys : List Ty := []
  range : Slice := .full

inductive Field where
  | this | origin | gasprice | coinbase | timestamp | number | prevrandao
  | gaslimit | chainid | selfbalance | basefee

/-- Shift operands use amount first. Signed operations interpret words
as two's-complement integers. -/
inductive Arithmetic where
  | bitAnd | bitOr | bitXor | shl | shr | sar | sdiv | srem | exp

inductive Query where
  | balance | extcodesize | extcodehash | blockhash
  deriving DecidableEq

def Query.input : Query → Ty
  | .blockhash => .uint256
  | .balance | .extcodesize | .extcodehash => .address

inductive CallKind where
  | call | staticcall | delegatecall
  deriving DecidableEq

structure CallInfo (arity : Nat) where
  kind : CallKind
  selector : Option Nat

structure External where
  name : String
  selector : Nat
  params : List Ty
  deriving DecidableEq

def CallKind.ofPerm (perm : Bool) := if perm then CallKind.call else .staticcall

inductive ExtraOp where
  | query (q : Query)
  | env (f : Field)
  | bitNot
  | binary (op : Arithmetic)
  | transient (name : String)
  | immutable (name : String)
  /-- Constructor reads use the current private binding, before publication. -/
  | ctorLocal (name : String)
  | cast (t : Ty)
  | wrapping (op : BinaryOp)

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
  | extra (op : ExtraOp) (args : Keys)

/-- Indices ordered from the declared root towards its full-word leaf. -/
inductive Keys where
  | nil
  | cons (key : Expr) (tail : Keys)
end

inductive Location where
  | localVar | storage

/-- Type and code of a resolved, single-word, nonrecursive procedure. -/
structure Entry where
  name : String
  arg : Param
  ret : Ty
  code : Procedure
  nonpayable : Bool := false
  /-- Public routines also supply the entry for their own ABI selector. -/
  exportSelector : Option Nat := none

structure Declarations where
  immutables : List Param := []
  transient : List StorageDecl := []
  ctor : Bool := false
  procedures : List Entry := []
  external : List External := []

structure Tables extends Declarations where
  storage : List StorageDecl := []

inductive Stmt where
  | letDecl (name : String) (ty : Option Ty) (value : Expr)
  | assign (loc : Location) (name : String) (value : Expr)
  | setImmutable (name : String) (value : Expr)
  | tstore (name : String) (keys : Keys) (value : Expr)
  | storeMap (name : String) (keys : Keys) (value : Expr)
  | emit (name : String) (args : List Expr)
  | require (cond : Expr)
  | ite (cond : Expr) (yes no : List Stmt)
  | while (cond : Expr) (body : List Stmt)
  | for (init : List Stmt) (cond : Expr) (post body : List Stmt)
  | break
  | continue
  | internalCall (name : String) (args : List Expr) (dest : String)
  | letGas (dest : String)
  | external (perm : Bool) (receiver payment : Expr) (method : String)
      (args : List Expr) (ret : String)
  | checked (perm : Bool) (receiver payment : Expr) (method : String)
      (args : List Expr) (ret err : String) (onSuccess onFail : List Stmt)
  | raw (kind : CallKind) (receiver payment : Expr) (ok data : String)
  | return (values : List Expr)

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

structure ExtendedDecl extends ContractDecl where
  procedures : List Entry := []
  transient : List StorageDecl := []
  immutables : List Param := []
  receive : Option FunctionDecl := none
  fallback : Option FunctionDecl := none
  external : List External := []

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
