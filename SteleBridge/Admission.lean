import SteleBridge.Cells
import SteleBridge.Decode
import SteleBridge.SourceHost
import SteleBridge.Ingest
import SteleBridge.Grants
import SteleBridge.Static
import SonatinaExamples.Stele.Link
import Frontend.Stele.Elaborate

/-!
# Executable scalar contract admission and emission

The input layout carries numeric selectors. The independent `Layout.Agrees`
obligation binds their four bytes to EquiVM's Keccak computation. The executable
path looks up scalar locations and emits a hash for each mapping dimension.
The agreement proof relates both to the configured Solidity layout.
-/

set_option autoImplicit false
namespace SteleBridge
open Frontend.Stele SonatinaExamples.Stele

structure Layout where
  storage : Stele.StorageLayout
  selectors : List Nat
  transient : Stele.StorageLayout := fun _ => none
  external : List External := []

inductive Encoded : List Ty → List Stele.Value → List Nat → Prop
  | nil : Encoded [] [] []
  | cons {t v n ts vs ns} : n < Sonatina.wordMod → Decode.unpack t n = some v →
      Encoded ts vs ns → Encoded (t::ts) (v::vs) (n::ns)

def MatchesABI (cfg : Stele.Config) (m : External) :=
  (∀ vs ns, Encoded m.params vs ns →
    cfg.externalABI.encode? m.name vs = some ⟨(payload (some m.selector) ns).toArray⟩) ∧
  (∀ bytes, cfg.externalABI.decode? m.name bytes = Stele.defaultDecodeReturn? m.name bytes)

def Layout.Agrees (layout : Layout) (cfg : Stele.Config) (c : Stele.ContractDecl) : Prop :=
  c.transitions.map (fun t =>
    (Ethereum.KEC (String.toByteArray (Stele.transitionSigStr t))).extract 0 4) =
    layout.selectors.map (fun sel => ByteArray.mk (Sonatina.beBytes 4 sel).toArray)
  ∧ cfg.storageBackend = Stele.solidityStorageBackend layout.storage
  ∧ (cfg.externalABI.decodeCalldata? = Stele.defaultExternalCallABI.decodeCalldata? ∧
    ∀ m ∈ layout.external, MatchesABI cfg m)
  ∧ Cells.Covers layout.storage c.storage
  ∧ (c.transient ≠ [] → cfg.transientBackend = Stele.solidityTransientStorageBackend layout.transient)
  ∧ Cells.Covers layout.transient c.transient

noncomputable def Layout.cfg (layout : Layout) : Stele.Config :=
  { storageBackend := Stele.solidityStorageBackend layout.storage
    externalABI := Stele.defaultExternalCallABI
    selfDeployment := Stele.genSolidityConstructorDeployment [] }

namespace Admission

def member {α : Type} [DecidableEq α] (a : α) (xs : List α) : Bool :=
  xs.any fun x => decide (a = x)

theorem mem {α : Type} [DecidableEq α] {a : α} {xs : List α}
    (h : member a xs = true) : a ∈ xs := by
  obtain ⟨x,m,e⟩ := List.any_eq_true.mp h
  exact (of_decide_eq_true e).symm ▸ m

deriving instance DecidableEq for UnaryOp, BinaryOp, EnvField
deriving instance DecidableEq for Param, StorageDecl, Frontend.Stele.Field, Frontend.Stele.Arithmetic, ExtraOp
deriving instance DecidableEq for Expr, Keys

set_option backward.match.sparseCases false in
/-- Signed arithmetic on unsigned scalar expressions needs a clear high bit. -/
def lowHalf : Expr → Bool
  | .intLit n => decide (n < Nat.pow 2 255)
  | .binary .mod _ (.intLit n) => decide (n ≤ Nat.pow 2 255)
  | _ => false

set_option backward.match.sparseCases false in
def extraSafe : ExtraOp → Keys → Bool
  | .binary .sar, .cons a _ => lowHalf a
  | .binary .sdiv, .cons a (.cons b _) | .binary .srem, .cons a (.cons b _) => lowHalf a && lowHalf b
  | _, _ => true

set_option backward.match.sparseCases false in
mutual
  /-- A range guard checks the final result. An inner range guard starts
  another checked subtree. Mapping keys are independent expressions. -/
  def checkedIn (ctx : Ingest.Bindings) : Expr → Bool
    | .intLit n => decide (n < Sonatina.wordMod)
    | .boolLit _ | .env _ | .storage _ => true
    | .var n => !(secret n)
    | .mapped _ keys => checkedKeysIn ctx keys
    | .unary _ x => checkedIn ctx x
    | .binary .add _ _ | .binary .sub _ _ | .binary .mul _ _ => false
    | .binary _ x y => checkedIn ctx x && checkedIn ctx y
    | .inRange .uint256 (.binary .add (.binary .mul x (.intLit _)) (.intLit _)) => checkedIn ctx x
    | .inRange .uint256 (.binary _ x y) => checkedIn ctx x && checkedIn ctx y
    | .inRange .uint256 x => checkedIn ctx x
    | .inRange _ _ => false
    | .extra (.ctorLocal n localName) ks =>
      (ctx.ctor && decide (localName = privateName n)) && checkedKeysIn ctx ks
    | .extra (.immutable d) ks => (!ctx.ctor && Admission.member d ctx.immutables) && checkedKeysIn ctx ks
    | .extra (.transient d) ks => Admission.member d ctx.transient && checkedKeysIn ctx ks
    | .extra op ks => extraSafe op ks && checkedKeysIn ctx ks

  def checkedKeysIn (ctx : Ingest.Bindings) : Keys → Bool
    | .nil => true
    | .cons x xs => checkedIn ctx x && checkedKeysIn ctx xs
end

/-- Each pair records a dominating greater-than-or-equal test. -/
abbrev Facts := List (Expr × Expr)

set_option backward.match.sparseCases false in
def remember (fs : Facts) : Expr → Facts
  | .binary .ge x y => (x,y) :: fs
  | .binary .le y x => (x,y) :: fs
  | _ => fs

/-- After a mutation keep pure comparisons whose local operands survive.
Any storage read could alias a write. -/
def stable (writes : List String) : Expr → Bool
  | .intLit _ | .boolLit _ | .env _ => true
  | .var name => !secret name && !(writes.any (fun x => x == name))
  | .unary _ x | .inRange _ x => stable writes x
  | .binary _ x y => stable writes x && stable writes y
  | .storage _ | .mapped .. | .extra .. => false

def retain (writes : List String) (fs : Facts) : Facts :=
  fs.filter fun p => stable writes p.1 && stable writes p.2

set_option backward.match.sparseCases false in
def advance (fs : Facts) : Stmt → Facts
  | .require e => remember fs e
  | .letDecl n .. | .assign .localVar n _ => retain [n] fs
  | .assign .storage .. | .storeMap .. => retain [] fs
  | .emit .. => fs
  | _ => []

set_option backward.match.sparseCases false in
def guardedIn (ctx : Ingest.Bindings) (fs : Facts) : Expr → Bool
  | .binary .sub x y => checkedIn ctx x && checkedIn ctx y && fs.any (fun p => decide (p.1 = x) && decide (p.2 = y))
  | _ => false

def expressionIn (ctx : Ingest.Bindings) (x : Expr) (fs : Facts := []) : Except String Unit :=
  if checkedIn ctx x || guardedIn ctx fs x then .ok () else .error "unchecked arithmetic or invalid range guard"

def argumentsIn (ctx : Ingest.Bindings) (fs : Facts) : List Expr → Except String Unit
  | [] => .ok ()
  | x :: xs => do expressionIn ctx x fs; argumentsIn ctx fs xs

def channel (p : CallKind) (eth : Expr) (names : List String) : Bool :=
  names.all (fun n => !secret n) && (p == .call || decide (eth = .intLit 0))

def callIn (ctx : Ingest.Bindings) (fs : Facts) (p : CallKind) (recv eth : Expr)
    (names : List String) : Except String Unit := do
  unless channel p eth names do throw "reserved binding or nonzero static call payment"
  expressionIn ctx recv fs
  expressionIn ctx eth fs

def typedIn (ctx : Ingest.Bindings) (fs : Facts) (perm : Bool) (recv eth : Expr)
    (names : List String) (m : External) (args : List Expr) : Except String Unit := do
  unless m.selector < Nat.pow 2 32 ∧ 4 + m.params.length * 32 < Sonatina.wordMod do
    throw "method selector or payload too large"
  callIn ctx fs (.ofPerm perm) recv eth names
  argumentsIn ctx fs args

set_option backward.match.sparseCases false in
mutual
  def statementIn (ctx : Ingest.Bindings) (fs : Facts) : Stmt → Except String Unit
    | .letDecl _ _ x | .assign _ _ x | .require x => expressionIn ctx x fs
    | .storeMap _ ks x => do
      expressionIn ctx x fs
      unless checkedKeysIn ctx ks do throw "unchecked arithmetic in mapping key"
    | .tstore d ks x => do
      expressionIn ctx x fs
      unless Admission.member d ctx.transient && checkedKeysIn ctx ks do throw "invalid transient slot"
    | .emit _ args => argumentsIn ctx fs args
    | .ite c y n => do expressionIn ctx c fs; scanIn ctx [] y; scanIn ctx [] n
    | .while c body => do expressionIn ctx c; scanIn ctx [] body
    | .for init c post body => do
      scanIn ctx [] init
      expressionIn ctx c
      scanIn ctx [] post
      scanIn ctx [] body
    | .break | .continue => .ok ()
    | .letGas n => if secret n then throw "reserved name" else .ok ()
    | .raw kind recv eth ok data => callIn ctx fs kind recv eth [ok,data]
    | .external perm recv eth m args ret => typedIn ctx fs perm recv eth [ret] m args
    | .checked perm recv eth m args ret err y n => do
      typedIn ctx fs perm recv eth [ret,err] m args
      scanIn ctx [] y
      scanIn ctx [] n
    | .invoke _ arg _ => expressionIn ctx arg fs
    | .internalCall .. => .error "internal call requires shared dispatcher"
    | .return [] => .ok ()
    | .return [x] => if ctx.ctor then .error "explicit constructor return" else expressionIn ctx x fs
    | .return _ => .error "multi-return"

  def scanIn (ctx : Ingest.Bindings) (fs : Facts) : List Stmt → Except String Unit
    | [] => .ok ()
    | s :: ss => do statementIn ctx fs s; scanIn ctx (advance fs s) ss
end

abbrev statementsIn (ctx : Ingest.Bindings) := scanIn ctx []

def transitionsIn (ctx : Ingest.Bindings) : List TransitionDecl → Except String Unit
  | [] => .ok ()
  | t :: ts => do
    unless t.selector < Nat.pow 2 32 do throw "selector exceeds four bytes"
    if ts.any (fun u => u.selector == t.selector) then throw "duplicate selector"
    unless 4 + 32 * t.params.length < Nat.pow 2 255 + 4 do throw "ABI argument area too large"
    unless t.params.all (fun p => !secret p.name) do throw "reserved parameter name"
    statementsIn ctx t.body
    transitionsIn ctx ts

abbrev checked := checkedIn {}
abbrev statements := statementsIn {}
abbrev transitions := transitionsIn {}

end Admission

/-- Ingestion checks every storage location against the supplied layout.
Packed scalar fields are normalized on load. -/
def admit (src : ContractDecl) : Except String Unit := do
  unless src.functions.isEmpty do throw "internal functions require shared dispatcher"
  Admission.transitions src.transitions

def bindings (src : ExtendedDecl) : Ingest.Bindings :=
  { immutables := src.immutables, transient := src.transient, procedures := src.procedures, external := src.external }

def Ingest.handler (b : Bindings) (t : Stele.TransitionDecl) :
    Except String FunctionDecl := do
  unless t.params.isEmpty && t.returnType.isEmpty do throw "expected no-argument void handler"
  return (← transitionIn b t 0).toFunctionDecl

def Ingest.distinct : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

set_option backward.match.sparseCases false in
/-- Resolve private procedures before elaborating entry points. Each body
is checked with no procedures in scope and must use only the arithmetic
and revert vocabulary. Its caller may have arbitrary effects. -/
def Ingest.procedure (f : Stele.FunctionDecl) : Except String Entry := do
  let [arg] := f.params | throw "expected one internal parameter"
  let [ret] := f.returnType | throw "expected one internal result"
  if secret arg.name then throw "reserved parameter name"
  let param : Param := ⟨arg.name, ← localType arg.ty⟩
  let ty ← localType ret
  let body ← block f.body
  Admission.statements body
  match Internal.procedure [] param ty body with
  | .ok p => return ⟨f.name,param,ty,p⟩
  | .error _ => throw "cannot verify internal procedure"

/-- Selectors, both storage layouts, and the immutable namespace are
validated once, before translating any transition or default handler. -/
def Ingest.extended (layout : Layout) (c : Stele.ContractDecl) : Except String ExtendedDecl := do
  unless c.constants.isEmpty && c.structs.isEmpty do
    throw "automatic dispatcher requires direct scalar transitions"
  unless layout.selectors.length = c.transitions.length do throw "selector count"
  unless distinct (c.immutables.map Stele.ImmutableDecl.name) do throw "duplicate immutable"
  let imms ← c.immutables.mapM fun d => return Param.mk d.name (← scalar d.ty)
  let ts ← c.transient.zipIdx.mapM (storage layout.transient)
  let entries ← c.functions.mapM procedure
  let b : Bindings := { immutables := imms, transient := ts, procedures := entries, external := layout.external }
  return {
    name := c.name
    storage := ← c.storage.zipIdx.mapM (storage layout.storage)
    transient := ts
    procedures := entries
    external := layout.external
    immutables := imms
    receive := ← c.receive.mapM (handler b)
    fallback := ← c.fallback.mapM (handler b)
    transitions := ← (c.transitions.zip layout.selectors).mapM fun (t,s) => transitionIn b t s
  }

def admitHandler (b : Ingest.Bindings) : Option FunctionDecl → Except String Unit
  | some f => Admission.statementsIn b f.body
  | none => .ok ()

def named (ds : List StorageDecl) (v : StorageDecl) : Bool :=
  match ds.find? (fun d => d.name == v.name) with
  | some x => decide (x = v)
  | none => false

def admitExtended (src : ExtendedDecl) : Except String Unit := do
  unless src.transient.all (named src.transient) do
    throw "expected unique transient slots"
  admitHandler (bindings src) src.receive
  admitHandler (bindings src) src.fallback
  Admission.transitionsIn (bindings src) src.transitions

abbrev Compiled := Sonatina.Typed.Driver.Artifact Static.target

/-- Mixed scalar and void returns use the same typed target. -/
def prepare (src : ExtendedDecl) : Except String Compiled :=
  match admitExtended src with
  | .error e => .error e
  | .ok () =>
    match elaborateExtended src with
    | .error _ => .error "scalar elaboration failed"
    | .ok d =>
      if Grants.safe true true d.term then
        match Static.target.prepare d with
        | .error _ => .error "EVM lowering or assembly failed"
        | .ok a =>
          if Sonatina.runtimeFits a.val.code then .ok a.val
          else .error "runtime exceeds EIP-170 limit"
      else .error "undeclared storage access"

def compileWith (layout : Layout) (c : Stele.ContractDecl) : Except String Compiled :=
  (Ingest.extended layout c).bind prepare

def compile (layout : Layout) (c : Stele.ContractDecl) : Except String (List Sonatina.Opcode) :=
  (compileWith layout c).map (·.code)

theorem compile_ok {layout : Layout} {c : Stele.ContractDecl} {code}
    (h : compile layout c = .ok code) :
    ∃ (src : ExtendedDecl) (a : Compiled),
      Ingest.extended layout c = .ok src ∧
      admitExtended src = .ok () ∧ elaborateExtended src = .ok a.source ∧
      a.code = code ∧ (Sonatina.encode code).length < Sonatina.wordMod := by
  unfold compile compileWith at h
  cases hi : Ingest.extended layout c <;> rw [hi] at h
  · cases h
  rename_i src
  change (prepare src).map _ = _ at h
  unfold prepare at h
  split at h
  · cases h
  next ha =>
    split at h
    · cases h
    next d he =>
      split at h
      · split at h
        · cases h
        next a _ =>
          split at h
          · rename_i len
            cases h
            exact ⟨src, a.val, rfl, ha, he.trans (congrArg Except.ok a.property.symm),
              rfl, Nat.lt_of_le_of_lt ((Sonatina.runtimeFits_iff _).mp len) (by decide)⟩
          · cases h
      · cases h

end SteleBridge
