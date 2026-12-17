import SteleBridge.Ingest
import SteleBridge.Grants
import SteleBridge.Static
import SonatinaExamples.Stele.Link
import Frontend.Stele.Elaborate

/-!
# Executable scalar contract admission and emission

The input layout carries numeric selectors. The independent `Layout.Agrees`
obligation binds their four bytes to EquiVM's Keccak computation. The executable
path only needs a table lookup for each declaration. Both the source config
and ingestion use the same Solidity storage layout.
-/

set_option autoImplicit false
set_option genInjectivity false

namespace SteleBridge
open Frontend.Stele SonatinaExamples.Stele

structure Layout where
  storage : Stele.StorageLayout
  selectors : List Nat

def Layout.Agrees (layout : Layout) (c : Stele.ContractDecl) : Prop :=
  c.transitions.map (fun t =>
    (Ethereum.KEC (String.toByteArray (Stele.transitionSigStr t))).extract 0 4) =
    layout.selectors.map (fun sel => ByteArray.mk (Sonatina.beBytes 4 sel).toArray)

noncomputable def Layout.cfg (layout : Layout) : Stele.Config :=
  { storageBackend := Stele.solidityStorageBackend layout.storage
    externalABI := Stele.defaultExternalCallABI
    selfDeployment := Stele.genSolidityConstructorDeployment [] }

namespace Admission

set_option backward.match.sparseCases false in
/-- Under a single range guard the elaborator checks a binary expression
on scalar leaves, or the final result of a nonnegative affine expression.
A further range guard introduces a fresh checked subtree. -/
def checked : Expr → Bool
  | .intLit n => decide (n < Sonatina.wordMod)
  | .boolLit _ | .var _ | .env _ | .storage _ => true
  | .unary _ x => checked x
  | .binary .add _ _ | .binary .sub _ _ | .binary .mul _ _ => false
  | .binary _ x y => checked x && checked y
  | .inRange .uint256 (.binary .add (.binary .mul x (.intLit _)) (.intLit _)) => checked x
  | .inRange .uint256 (.binary _ x y) => checked x && checked y
  | .inRange .uint256 x => checked x
  | .inRange _ _ => false

def expression (x : Expr) : Except String Unit :=
  if checked x then .ok () else .error "unchecked arithmetic or invalid range guard"

set_option backward.match.sparseCases false in
mutual
  def statement : Stmt → Except String Unit
    | .letDecl _ _ x | .assign _ _ x | .require x => expression x
    | .ite c y n => do expression c; statements y; statements n
    | .while c body => do expression c; statements body
    | .internalCall .. => .error "internal call requires shared dispatcher"
    | .return [] => .ok ()
    | .return [x] => expression x
    | .return _ => .error "multi-return"

  def statements : List Stmt → Except String Unit
    | [] => .ok ()
    | s :: ss => do statement s; statements ss
end

def transitions : List TransitionDecl → Except String Unit
  | [] => .ok ()
  | t :: ts => do
    unless t.selector < Nat.pow 2 32 do throw "selector exceeds four bytes"
    if ts.any (fun u => u.selector == t.selector) then throw "duplicate selector"
    unless 4 + 32 * t.params.length < Nat.pow 2 255 + 4 do throw "ABI argument area too large"
    statements t.body
    transitions ts

end Admission

/-- Ingestion checks every storage location against the supplied layout.
Only full-word uint256 storage has no additional canonical-value invariant. -/
def admit (src : ContractDecl) : Except String Unit := do
  unless src.storage.all (fun s => decide (s.ty = Ty.uint256)) do
    throw "automatic certification requires uint256 storage"
  unless src.functions.isEmpty do throw "internal functions require shared dispatcher"
  if src.transitions.isEmpty then throw "no transitions"
  Admission.transitions src.transitions

abbrev Compiled := Sonatina.Driver.Artifact (compilerFor mixedReturn).target

/-- Mixed scalar and void returns use the same typed target. -/
def prepare (src : ContractDecl) : Except String Compiled :=
  match admit src with
  | .error e => .error e
  | .ok () =>
    match elaborateABI src with
    | .error _ => .error "scalar elaboration failed"
    | .ok d =>
      if Grants.safe (!src.storage.isEmpty) (!src.storage.isEmpty) d then
        match (compilerFor mixedReturn).target.prepare d with
        | .error _ => .error "EVM lowering or assembly failed"
        | .ok a =>
          if (Sonatina.encode a.val.code).length < Sonatina.wordMod then
            if src.storage.isEmpty || Static.checked a.val.source a.val.code then .ok a.val
            else .error "static monitor and ordinary lowering disagree"
          else .error "code size exceeds PC range"
      else .error "undeclared storage access"

def compileWith (layout : Layout) (c : Stele.ContractDecl) : Except String Compiled :=
  match Ingest.contract c layout.storage layout.selectors with
  | .error e => .error e
  | .ok src =>
    if src.storage.isEmpty = c.storage.isEmpty then prepare src
    else .error "storage declaration mismatch"

def compile (layout : Layout) (c : Stele.ContractDecl) : Except String (List Sonatina.Opcode) :=
  (compileWith layout c).map (·.code)

theorem compile_ok {layout : Layout} {c : Stele.ContractDecl} {code}
    (h : compile layout c = .ok code) :
    ∃ (src : ContractDecl) (a : Compiled),
      Ingest.contract c layout.storage layout.selectors = .ok src ∧
      admit src = .ok () ∧ elaborateABI src = .ok a.source ∧
      a.code = code ∧ (Sonatina.encode code).length < Sonatina.wordMod ∧
      src.storage.isEmpty = c.storage.isEmpty ∧
      Grants.safe (!src.storage.isEmpty) (!src.storage.isEmpty) a.source = true ∧
      (c.storage.isEmpty = true ∨ Static.checked a.source a.code = true) := by
  unfold compile compileWith at h
  split at h
  · cases h
  next src hi =>
    split at h
    · rename_i hs
      unfold prepare at h
      split at h
      · cases h
      next ha =>
        split at h
        · cases h
        next d he =>
          split at h
          · rename_i hg
            split at h
            · cases h
            next a _ =>
              split at h
              · rename_i len
                split at h
                · rename_i monitor
                  cases h
                  rw [hs] at monitor
                  exact ⟨src, a.val, hi, ha, he.trans (congrArg Except.ok a.property.symm),
                    rfl, len, hs, a.property.symm ▸ hg, Bool.or_eq_true_iff.mp monitor⟩
                · cases h
              · cases h
          · cases h
    · cases h

end SteleBridge
