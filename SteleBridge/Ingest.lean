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
private def integer : ABI.IntType → Except String Ty
  | .uint bits => if bits.val = 256 then .ok .uint256 else .error "expected uint256"
  | _ => .error "signed integer"

set_option backward.match.sparseCases false in
private def scalar : ABI.ElemType → Except String Ty
  | .int i => integer i
  | .bool => .ok .bool
  | .address => .ok .address
  | _ => .error "unsupported scalar type"

set_option backward.match.sparseCases false in
private def abi : ABI.ABIType → Except String Ty
  | .elem t => scalar t
  | _ => .error "non-scalar ABI type"

set_option backward.match.sparseCases false in
private def localType : Stele.StorageType → Except String Ty
  | .elem t => scalar t
  | _ => .error "non-scalar storage or internal type"

set_option backward.match.sparseCases false in
private def binary : Stele.BinaryOp → Except String BinaryOp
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

private def refName (r : Stele.StorageRef) : Except String String :=
  if r.steps.isEmpty then .ok r.base else .error "non-scalar reference"

set_option backward.match.sparseCases false in
def expr : Stele.Expr → Except String Expr
  | .intLit (.ofNat v) => if v < Nat.pow 2 256 then .ok (.intLit v)
                         else .error "integer literal outside uint256"
  | .intLit (.negSucc _) => .error "negative integer literal"
  | .boolLit b => .ok (.boolLit b)
  | .var n => .ok (.var n)
  | .env .callvalue => .ok (.env .callvalue)
  | .env .caller => .ok (.env .caller)
  | .env _ => .error "unsupported environment read"
  | .storage r => .storage <$> refName r
  | .inRange i x => return .inRange (← integer i) (← expr x)
  | .unary .not x => .unary .not <$> expr x
  | .unary _ _ => .error "signed or bitwise unary operation"
  | .binary op x y => return .binary (← binary op) (← expr x) (← expr y)
  | .newBytes .. => .error "newBytes"
  | .newArray .. => .error "newArray"
  | .structLit .. => .error "structLit"
  | .arrayLit .. => .error "arrayLit"
  | .immutable .. => .error "immutable"
  | .transient .. => .error "transient"
  | _ => .error "unsupported scalar expression"

private def location : Stele.VarOrigin → Except String Location
  | .localVar => .ok .localVar
  | .storage => .ok .storage
  | .transient => .error "transient"

set_option backward.match.sparseCases false in
mutual
  def stmt : Stele.Stmt → Except String Stmt
    | .letDecl n t v => return .letDecl n (← t.mapM abi) (← expr v)
    | .assign loc r v => return .assign (← location loc) (← refName r) (← expr v)
    | .require c => .require <$> expr c
    | .ite c y n => return .ite (← expr c) (← block y) (← block n)
    | .while c body => return .while (← expr c) (← block body)
    | .internalCall f args dest => return .internalCall f (← args.mapM expr) dest
    | .return [] => .ok (.return [])
    | .return [v] => return .return [← expr v]
    | .return _ => .error "multi-return"
    | .externalCall .. => .error "externalCall"
    | .lowLevelCall .. => .error "lowLevelCall"
    | .delegateCall .. => .error "delegateCall"
    | .setImmutable .. => .error "immutable"
    | _ => .error "unsupported scalar statement"

  def block : List Stele.Stmt → Except String (List Stmt)
    | [] => .ok []
    | s :: rest => return (← stmt s) :: (← block rest)
end

set_option backward.match.sparseCases false in
private def resultType {α : Type} (read : α → Except String Ty) :
    List α → Except String (Option Ty)
  | [] => .ok none
  | [t] => some <$> read t
  | _ => .error "multi-return"

private def function (f : Stele.FunctionDecl) : Except String FunctionDecl := do
  let params ← f.params.mapM fun p => return ⟨p.name, ← localType p.ty⟩
  return ⟨f.name, params, ← resultType localType f.returnType, ← block f.body⟩

private def transition (f : Stele.TransitionDecl) (sel : Nat) :
    Except String TransitionDecl := do
  let params ← f.params.mapM fun p => return ⟨p.name, ← abi p.ty⟩
  return ⟨⟨f.name, params, ← resultType abi f.returnType, ← block f.body⟩, sel⟩

set_option backward.match.sparseCases false in
private def storage (layout : Stele.StorageLayout) (d : Stele.StorageDecl) :
    Except String StorageDecl := do
  let ty ← localType d.ty
  let some (.leaf loc) := layout ⟨d.name, []⟩ | throw "no scalar slot in storage layout"
  unless loc.offset.val == 0 && loc.size.val == 32 && loc.bitOffset.isNone do
    throw "packed storage slot"
  unless (← scalar loc.type) = ty do throw "storage type mismatch"
  return ⟨⟨d.name,ty⟩,loc.slot.toNat⟩

noncomputable def selector (t : Stele.TransitionDecl) : Nat :=
  let bytes := (Ethereum.KEC (String.toByteArray (Stele.transitionSigStr t))).extract 0 4
  bytes.data.toList.foldl (fun n b => 256 * n + b.toNat) 0

def contract (c : Stele.ContractDecl) (layout : Stele.StorageLayout)
    (selectors : List Nat) : Except String ContractDecl := do
  unless c.ctor.params.isEmpty && c.ctor.body.isEmpty do throw "constructor"
  unless c.constants.isEmpty do throw "constants"
  unless c.immutables.isEmpty do throw "immutables"
  unless c.transient.isEmpty do throw "transient"
  unless c.structs.isEmpty do throw "structs"
  unless c.fallback.isNone && c.receive.isNone do throw "fallback or receive"
  unless selectors.length = c.transitions.length do throw "selector count"
  return {
    name := c.name
    storage := ← c.storage.mapM (storage layout)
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
  rfl

theorem ingestPow :
    ingest Pow.powContract powConfig.storageBackend.locate? = .ok pow := by
  change Ingest.contract _ _ [Ingest.selector Pow.powTransition] = _
  unfold Ingest.selector
  rw [powSelector]
  rfl

theorem ingestReuse :
    ingest Reuse.cContract cConfig.storageBackend.locate? = .ok reuse := by
  change Ingest.contract _ _ [Ingest.selector Reuse.fTransition, Ingest.selector Reuse.gTransition] = _
  unfold Ingest.selector
  rw [fSelector, gSelector]
  rfl

end SteleBridge
