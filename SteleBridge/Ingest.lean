import SteleBridge.Same
import SteleBridge.Names
import SteleBridge.Selectors
import Frontend.Stele.Contracts

/-! # Scalar runtime ingestion from EquiVM

The translation is structural. The layout supplies absolute word slots and the
ABI signatures determine the selectors. Packed slots and non-scalar operations
are rejected before elaboration. -/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge

open Frontend.Stele

namespace Ingest

set_option backward.match.sparseCases false in
def integer : ABI.IntType → Except String Ty
  | .uint bits => if bits.val = 256 then .ok .uint256 else .error "expected uint256"
  | _ => .error "signed integer"

set_option backward.match.sparseCases false in
def scalar : ABI.ElemType → Except String Ty
  | .int i => integer i
  | .bool => .ok .bool
  | .address => .ok .address
  | _ => .error "unsupported scalar type"

set_option backward.match.sparseCases false in
def abi : ABI.ABIType → Except String Ty
  | .elem t => scalar t
  | _ => .error "non-scalar ABI type"

set_option backward.match.sparseCases false in
def localType : Stele.StorageType → Except String Ty
  | .elem t => scalar t
  | _ => .error "non-scalar storage or internal type"

set_option backward.match.sparseCases false in
def binary : Stele.BinaryOp → Except String BinaryOp
  | .add => .ok .add
  | .sub => .ok .sub
  | .mul => .ok .mul
  | .div => .ok .div
  | .mod => .ok .mod
  | .eq => .ok .eq
  | .ne => .ok .ne
  | .lt => .ok .lt
  | .le => .ok .le
  | .gt => .ok .gt
  | .ge => .ok .ge
  | .and => .ok .and
  | .or => .ok .or
  | .sdiv | .srem => .error "signed operation"
  | .exp => .error "exponentiation"
  | _ => .error "bitwise operation"

def refName (r : Stele.StorageRef) : Except String String :=
  if r.steps.isEmpty then .ok r.base else .error "non-scalar reference"

structure Bindings where
  immutables : List Param := []
  transient : List StorageDecl := []
  ctor : Bool := false

end Ingest

namespace Elab

def bin : BinaryOp → Stele.BinaryOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .div => .div
  | .mod => .mod
  | .eq => .eq
  | .ne => .ne
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge
  | .and => .and
  | .or => .or

def fieldName : Frontend.Stele.Field → Stele.EnvVar
  | .this => .this
  | .origin => .origin
  | .gasprice => .gasprice
  | .coinbase => .coinbase
  | .timestamp => .timestamp
  | .number => .number
  | .prevrandao => .prevrandao
  | .gaslimit => .gaslimit
  | .chainid => .chainid
  | .selfbalance => .selfbalance
  | .basefee => .basefee

def scalarName : Ty → ABI.ElemType
  | .uint256 => .int Reuse.uint256Int
  | .address => .address
  | .bool => .bool

def mathOp : Frontend.Stele.Arithmetic → Stele.BinaryOp
  | .bitAnd => .bitAnd Reuse.uint256Int
  | .bitOr => .bitOr Reuse.uint256Int
  | .bitXor => .bitXor Reuse.uint256Int
  | .shl => .shl Reuse.uint256Int
  | .shr => .shr Reuse.uint256Int
  | .sar => .shr (.sint ⟨256,by decide⟩)
  | .sdiv => .sdiv
  | .srem => .srem
  | .exp => .exp

def modular (e : Stele.Expr) : Stele.Expr :=
  .binary .mod e (.intLit (Int.ofNat (Nat.pow 2 256)))

set_option backward.match.sparseCases false in
mutual
def source : Expr → Stele.Expr
  | .intLit n => .intLit n
  | .boolLit b => .boolLit b
  | .var x => .var x
  | .env .caller => .env .caller
  | .env .callvalue => .env .callvalue
  | .storage x => .storage { base := x }
  | .mapped n xs => .storage ⟨n,sourceKeys xs⟩
  | .unary .not x => .unary .not (source x)
  | .binary op x y => .binary (bin op) (source x) (source y)
  | .inRange _ e => .inRange Reuse.uint256Int (source e)
  | .extra (.immutable d) .nil => .immutable d.name
  | .extra (.transient d) ks => .transient ⟨d.name,sourceKeys ks⟩
  | .extra (.env f) .nil => .env (fieldName f)
  | .extra (.cast t) (.cons a .nil) => .cast (source a) (.elem (scalarName t))
  | .extra .bitNot (.cons a .nil) => .unary (.bitNot Reuse.uint256Int) (source a)
  | .extra (.wrapping op) (.cons x (.cons y .nil)) =>
      modular (.binary (bin op) (source x) (source y))
  | .extra (.binary o) (.cons x (.cons y .nil)) =>
      match o with
      | .exp => modular (.binary .exp (source x) (source y))
      | _ => .binary (mathOp o) (source x) (source y)
  | .extra .. => .intLit 0

def sourceKeys : Keys → List Stele.StorageRefStep
  | .nil => []
  | .cons x xs => .mindex (source x) :: sourceKeys xs
end

end Elab

namespace Ingest

set_option backward.match.sparseCases false in
private def environment : Stele.EnvVar → Except String Frontend.Stele.Field
  | .origin => .ok .origin
  | .this => .ok .this
  | .timestamp => .ok .timestamp
  | .chainid => .ok .chainid
  | .selfbalance => .ok .selfbalance
  | .gasprice => .ok .gasprice
  | .number => .ok .number
  | .coinbase => .ok .coinbase
  | .gaslimit => .ok .gaslimit
  | .prevrandao => .ok .prevrandao
  | .basefee => .ok .basefee
  | _ => .error "unsupported environment field"

def transientSlot (b : Bindings) (name : String) : Except String StorageDecl :=
  match b.transient.find? (·.name == name) with
  | some v => .ok v
  | none => .error "unknown transient variable"

private def fixedOp (op : Frontend.Stele.Arithmetic) (ty : ABI.IntType) (x y : Expr) :
    Except String Expr := do
  unless ty.bitWidth.val == 256 do throw "bitwise operation requires 256 bits"
  return .extra (.binary op) (.cons x (.cons y .nil))

set_option backward.match.sparseCases false in
private def extraBinary (op : Stele.BinaryOp) (x y : Expr) : Except String Expr := do
  let args : Keys := .cons x (.cons y .nil)
  match op with
  | .bitAnd i => fixedOp .bitAnd i x y
  | .bitOr i => fixedOp .bitOr i x y
  | .bitXor i => fixedOp .bitXor i x y
  | .shl i => fixedOp .shl i x y
  | .shr (.sint n) => fixedOp .sar (.sint n) x y
  | .shr i => fixedOp .shr i x y
  | .sdiv => return .extra (.binary .sdiv) args
  | .srem => return .extra (.binary .srem) args
  | _ => return .binary (← binary op) x y

set_option backward.match.sparseCases false in
private def wrapping (op : Stele.BinaryOp) (x y : Expr) : Except String Expr := do
  let args : Keys := .cons x (.cons y .nil)
  match op with
  | .add => return .extra (.wrapping .add) args
  | .sub => return .extra (.wrapping .sub) args
  | .mul => return .extra (.wrapping .mul) args
  | .exp => return .extra (.binary .exp) args
  | _ => throw "expected wrapping addition, subtraction, multiplication or exponentiation"

set_option backward.match.sparseCases false in
mutual
def raw (b : Bindings) : Stele.Expr → Except String Expr
  | .intLit (.ofNat v) => if v < Nat.pow 2 256 then .ok (.intLit v)
                         else .error "integer literal outside uint256"
  | .intLit (.negSucc _) => .error "negative integer literal"
  | .boolLit b => .ok (.boolLit b)
  | .var n => .ok (.var n)
  | .env .callvalue => .ok (.env .callvalue)
  | .env .caller => .ok (.env .caller)
  | .env f => return .extra (.env (← environment f)) .nil
  | .storage ⟨n,[]⟩ => .ok (.storage n)
  | .storage ⟨n,x::xs⟩ => .mapped n <$> indices b (x::xs)
  | .transient ⟨n,xs⟩ => return .extra (.transient (← transientSlot b n)) (← indices b xs)
  | .immutable n => do
    let some v := b.immutables.find? (·.name == n) | throw "unknown immutable"
    return .extra (.immutable v) .nil
  | .cast x (.elem t) => return .extra (.cast (← scalar t)) (.cons (← raw b x) .nil)
  | .inRange i x => return .inRange (← integer i) (← raw b x)
  | .unary .not x => .unary .not <$> raw b x
  | .unary (.bitNot i) x => do
    unless i.bitWidth.val == 256 do throw "bitwise operation requires 256 bits"
    return .extra .bitNot (.cons (← raw b x) .nil)
  | .binary .mod (.binary op x y) (.intLit (.ofNat n)) => do
    let a ← raw b x
    let z ← raw b y
    if n = Nat.pow 2 256 then wrapping op a z
    else if n < Nat.pow 2 256 then return .binary .mod (← extraBinary op a z) (.intLit n)
    else throw "integer literal outside uint256"
  | .binary op x y => do extraBinary op (← raw b x) (← raw b y)
  | .newBytes .. => .error "newBytes"
  | .newArray .. => .error "newArray"
  | .structLit .. => .error "structLit"
  | .arrayLit .. => .error "arrayLit"
  | _ => .error "unsupported scalar expression"

def indices (b : Bindings) : List Stele.StorageRefStep → Except String Keys
  | [] => .ok .nil
  | .mindex x :: xs => return .cons (← raw b x) (← indices b xs)
  | _ => .error "expected mapping index"
end

/-- Invert the supported syntax after translation. This also checks
signedness, widths, and the modulus of explicit wrapping expressions. -/
def exprIn (b : Bindings) (e : Stele.Expr) : Except String Expr := do
  let a ← raw b e
  if same e (Elab.source a) then return a else throw "unsupported arithmetic interpretation"

def keysIn (b : Bindings) (e : List Stele.StorageRefStep) : Except String Keys := do
  let a ← indices b e
  if sameKeys e (Elab.sourceKeys a) then return a else throw "unsupported mapping index"

abbrev expr := exprIn {}
abbrev keys := keysIn {}

def location : Stele.VarOrigin → Except String Location
  | .localVar => .ok .localVar
  | .storage => .ok .storage
  | .transient => .error "transient"

set_option backward.match.sparseCases false in
mutual
  def stmtIn (b : Bindings) : Stele.Stmt → Except String Stmt
    | .letDecl n t v => do
      if secret n then throw "reserved name"
      return .letDecl n (← t.mapM abi) (← exprIn b v)
    | .assign .storage ⟨n,x::xs⟩ v => return .storeMap n (← keysIn b (x::xs)) (← exprIn b v)
    | .assign .transient ⟨n,xs⟩ v =>
      return .tstore (← transientSlot b n) (← keysIn b xs) (← exprIn b v)
    | .emit n args => return .emit n (← args.mapM (exprIn b))
    | .assign loc r v => do
      if secret r.base then throw "reserved name"
      return .assign (← location loc) (← refName r) (← exprIn b v)
    | .require c => .require <$> exprIn b c
    | .ite c y n => return .ite (← exprIn b c) (← blockIn b y) (← blockIn b n)
    | .while c body => return .while (← exprIn b c) (← blockIn b body)
    | .internalCall f args dest => return .internalCall f (← args.mapM (exprIn b)) dest
    | .return [] => .ok (.return [])
    | .return [v] => return .return [← exprIn b v]
    | .return _ => .error "multi-return"
    | .externalCall .. => .error "externalCall"
    | .lowLevelCall .. => .error "lowLevelCall"
    | .delegateCall .. => .error "delegateCall"
    | .setImmutable n v => do
      unless b.ctor do throw "immutable write outside constructor"
      let some d := b.immutables.find? (·.name == n) | throw "unknown immutable"
      return .letDecl (privateName n) (some d.ty) (← exprIn b v)
    | _ => .error "unsupported scalar statement"

  def blockIn (b : Bindings) : List Stele.Stmt → Except String (List Stmt)
    | [] => .ok []
    | s :: rest => return (← stmtIn b s) :: (← blockIn b rest)
end

abbrev stmt := stmtIn {}
abbrev block := blockIn {}

set_option backward.match.sparseCases false in
def resultType {α : Type} (read : α → Except String Ty) :
    List α → Except String (Option Ty)
  | [] => .ok none
  | [t] => some <$> read t
  | _ => .error "multi-return"

def function (f : Stele.FunctionDecl) : Except String FunctionDecl := do
  let params ← f.params.mapM fun p => return ⟨p.name, ← localType p.ty⟩
  return ⟨f.name, params, ← resultType localType f.returnType, ← block f.body⟩

def transitionIn (b : Bindings) (f : Stele.TransitionDecl) (sel : Nat) :
    Except String TransitionDecl := do
  let params ← f.params.mapM fun p => return ⟨p.name, ← abi p.ty⟩
  return ⟨⟨f.name, params, ← resultType abi f.returnType, ← blockIn b f.body⟩, sel⟩

set_option backward.match.sparseCases false in
def storageType : Stele.StorageType → Except String (List Ty × Ty)
  | .mapping k v => do
    let key ← scalar k
    let rest ← storageType v
    return (key :: rest.1, rest.2)
  | .elem t => return ([], ← scalar t)
  | _ => .error "unsupported storage type"

set_option backward.match.sparseCases false in
/-- Full-word leaves are checked against the concrete scalar layout.
For a mapping the base is the declaration index and the supplied layout
must agree on all indexed paths (the Layout.Agrees obligation). -/
def storage (layout : Stele.StorageLayout) (row : Stele.StorageDecl × Nat) :
    Except String StorageDecl := do
  let (keys,ty) ← storageType row.1.ty
  if keys.isEmpty then
    let some (.leaf loc) := layout ⟨row.1.name, []⟩ | throw "no scalar slot in storage layout"
    unless loc.offset.val == 0 && loc.size.val == 32 && loc.bitOffset.isNone do
      throw "packed storage slot"
    unless (← scalar loc.type) = ty do throw "storage type mismatch"
    return ⟨⟨row.1.name,ty⟩,loc.slot.toNat,[]⟩
  else
    unless ty = .uint256 do throw "mapping leaf must be uint256"
    unless row.2 < Nat.pow 2 256 do throw "mapping base out of range"
    return ⟨⟨row.1.name,ty⟩,row.2,keys⟩

abbrev transition := transitionIn {}

noncomputable def selector (t : Stele.TransitionDecl) : Nat :=
  let bytes := (Ethereum.KEC (String.toByteArray (Stele.transitionSigStr t))).extract 0 4
  bytes.data.toList.foldl (fun n b => 256 * n + b.toNat) 0

def contract (c : Stele.ContractDecl) (layout : Stele.StorageLayout)
    (selectors : List Nat) : Except String ContractDecl := do
  unless c.constants.isEmpty do throw "constants"
  unless c.immutables.isEmpty do throw "immutables"
  unless c.transient.isEmpty do throw "transient"
  unless c.structs.isEmpty do throw "structs"
  unless c.fallback.isNone && c.receive.isNone do throw "fallback or receive"
  unless selectors.length = c.transitions.length do throw "selector count"
  return {
    name := c.name
    storage := ← c.storage.zipIdx.mapM (storage layout)
    functions := ← c.functions.mapM function
    transitions := ← (c.transitions.zip selectors).mapM (fun (t,s) => transition t s)
  }

end Ingest

noncomputable def ingest (c : Stele.ContractDecl) (layout : Stele.StorageLayout) :
    Except String ContractDecl :=
  Ingest.contract c layout (c.transitions.map Ingest.selector)

theorem ingestTruth :
    ingest truthContract truthConfig.storageBackend.locate? = .ok truth := by
  change Ingest.contract _ _ [Ingest.selector truthTransition] = _
  unfold Ingest.selector
  rw [truthSelector]
  with_unfolding_all rfl

theorem ingestPow :
    ingest Pow.powContract powConfig.storageBackend.locate? = .ok pow := by
  change Ingest.contract _ _ [Ingest.selector Pow.powTransition] = _
  unfold Ingest.selector
  rw [powSelector]
  with_unfolding_all rfl

theorem ingestReuse :
    ingest Reuse.cContract cConfig.storageBackend.locate? = .ok reuse := by
  change Ingest.contract _ _ [Ingest.selector Reuse.fTransition, Ingest.selector Reuse.gTransition] = _
  unfold Ingest.selector
  rw [fSelector, gSelector]
  with_unfolding_all rfl

end SteleBridge
