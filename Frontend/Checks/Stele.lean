import Frontend.Stele.Constructor
import Frontend.Stele
import Frontend.Stele.Contracts

/-! # Scalar ABI, scoped assignments and call resolution -/

set_option autoImplicit false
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
  { test (.mapped "m" keys) with storage := [⟨⟨"m",leaf⟩,0,[.bool,.address,.uint256],.full⟩] }

private def indices := Keys.cons (.boolLit true) (.cons (.env .caller) (.cons (.var "x") .nil))

theorem nestedKeys : localError (lookupMap indices) = none := by decide +kernel

theorem rejectMissingIndex : localError (lookupMap (.cons (.boolLit true) .nil)) =
    some (.unsupported "mapping key count") := by decide +kernel

theorem rejectWrongKeyType : localError (lookupMap (.cons (.var "x") .nil)) =
    some (.expected .bool .uint256) := by decide +kernel

theorem rejectMappingLeaf : localError (lookupMap indices .bool) =
    some (.expected .uint256 .bool) := by decide +kernel

theorem rejectIndexedScalar : localError
    { test (.mapped "m" .nil) with storage := [⟨⟨"m",.bool⟩,0,[],.full⟩] } =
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

/-- An empty dispatcher has no open labels. Its ABI still observes the
same clean abort, even at zero fuel. -/
theorem emptyDispatcher :
    let d := (elaborateABI { truth with transitions := [] }).toOption.get (by decide +kernel)
    d.thin = .skip (.skip .nil) ∧ d.eval (ElgotModel.fuel machine ops) ⟨⟩ (state 0) 0 = some (.inl ()) :=
  ⟨rfl,rfl⟩

/-- Returning a zero word and returning no bytes choose different exits.
A constructor publishes exactly one frame, even with no immutables. -/
theorem staticExits :
    let scalar := (elaborateABI (test (.intLit 0))).toOption.get (by decide +kernel)
    let void := (elaborateABI {name := "Simple", transitions := [
      { name := "done", selector := 1, params := [], returnType := none, body := [] }]}).toOption.get
        (by decide +kernel)
    let init := (Constructor.elaborate ⟨[],[],[],{}⟩ []).toOption.get (by decide +kernel)
    scalar.thin = .skip (.keep .nil) ∧ void.thin = .keep (.skip .nil) ∧
      init.thinΔ = .keep .nil := ⟨rfl,rfl,rfl⟩

private def taggedCtor : Constructor.Decl :=
  { params := [⟨"#x", .uint256⟩]
    declarations := { immutables := [⟨"x", .uint256⟩] }
    slots := []
    body := [.setImmutable "x" (.var "#x"),
      .letDecl "#x" none (.intLit 7),
      .setImmutable "x" (.binary .add (.extra (.ctorLocal "x") .nil) (.var "#x"))] }

/-- A local named "#x" and immutable "x" can both be read after rebinding. -/
theorem taggedNames :
    let prog := (Constructor.elaborate taggedCtor taggedCtor.imms).toOption.get (by decide +kernel)
    let inputs := Constructor.initial (fun _ => 5) taggedCtor.inputs
    let result := prog.term.evalIn (ElgotModel.fuel machine ops) prog.thinΔ
      (prog.thinΓ.select inputs) (state 0) 1
    result.map (Sum.elim (fun _ => (0 : Nat)) (fun z => ExitVal.get (V := V) (A := W) z.1)) = some 12 := by
  decide +kernel

private def ctorError (d : Constructor.Decl) (outs : List Param) : Option SteleError :=
  match Constructor.elaborate d outs with
  | .error e => some e
  | .ok _ => none

theorem constructorChecks :
    ctorError {taggedCtor with body := [.setImmutable "x" (.extra (.immutable "x") .nil)]} [] =
      some (.unsupported "runtime immutable reference in constructor") ∧
    ctorError taggedCtor [⟨"other",.bool⟩] = some (.unknownSlot "other") ∧
    ctorError taggedCtor [⟨"x",.bool⟩] = some (.expected .uint256 .bool) ∧
    ctorError { taggedCtor with slots := [⟨⟨"s",.uint256⟩,Sonatina.wordMod,[],.full⟩] } [] =
      some (.invalidSlot Sonatina.wordMod) := by decide +kernel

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
  (storageTerm.term.relIffFuelIn machine ops storageTerm.thin _ _ _).mpr ⟨1,rfl⟩

private def low : StorageDecl := ⟨⟨"flag",.bool⟩,0,[],⟨⟨0,by decide⟩,⟨1,by decide⟩,by decide⟩⟩
private def middle : StorageDecl := ⟨⟨"a",.address⟩,0,[],⟨⟨2,by decide⟩,⟨20,by decide⟩,by decide⟩⟩
private def upper : StorageDecl := ⟨⟨"small",.uint256⟩,0,[],⟨⟨29,by decide⟩,⟨2,by decide⟩,by decide⟩⟩

set_option backward.match.sparseCases false in
/-- Dirty, noncanonical bytes outside each field survive both persistent
and transient writes. A dirty Boolean reads as true. -/
private def packedResult : Option (Nat × Nat × Nat) := do
  let src := {fixture .uint256 [
    .require (.storage "flag"),
    .assign .storage "a" (.env .caller),
    .assign .storage "flag" (.boolLit false),
    .require (.binary .eq (.storage "a") (.env .caller)),
    .tstore upper.name .nil (.var "x"),
    .return [.extra (.transient upper.name) .nil]] with storage := [low,middle]}
  let d ← (elaborateExtended { toContractDecl := src, transient := [upper] }).toOption
  let initial := {state 0x123456 with
    store := fun _ => Sonatina.wordMod - 1
    aux.transient := fun _ => Sonatina.wordMod - 1 }
  let .inr (.inr (.inl r),t) ← d.eval (ElgotModel.fuel machine ops) ⟨⟩ initial 2 | none
  return (r, t.store 0, t.aux.transient 0)

theorem packedNeighbors :
    packedResult = some (0x3456,
      Sonatina.wordMod - 2^(22*8) + 0x07ff00,
      Sonatina.wordMod - 1 - (0xffff - 0x3456) * 2^(29*8)) := by decide +kernel

theorem rejectOverlap :
    localError {storage with storage := [low, { middle with range := ⟨⟨0,by decide⟩,⟨20,by decide⟩,by decide⟩ }]} =
      some (.duplicate "flag") := by decide +kernel

/-- A private scalar function is callable from its public client. -/
private def internalOnly : ContractDecl :=
  { reuse with functions := [fTransition.toFunctionDecl], transitions := [gTransition] }

theorem internalEntry :
    (elaborateABI internalOnly).toOption.isSome = true ∧
    ((prepareContract internalOnly).toOption.map (·.procedures.length)) = some 1 := by decide +kernel

theorem rejectCollidingNames :
    localError {reuse with functions := [fTransition.toFunctionDecl]} = some (.duplicate "f") :=
  by decide +kernel

private def guarded : Option Bool := do
  let g := {gTransition with body := .require (.boolLit false) :: gTransition.body}
  let c ← (prepareContract {reuse with transitions := [fTransition,g]}).toOption
  let d ← (elaborateExtended c).toOption
  let s := {state 1 with
    aux.procedures := c.procedures
    fields := ⟨7,0,36,fun i => if i == 0 then g.selector * 2^224 else 1⟩}
  let out ← d.eval (ElgotModel.fuel machine ops) ⟨⟩ s 2
  return out.isLeft

theorem noHoistPastDistinctGuard : guarded = some true := by decide +kernel

private def extError (c : ExtendedDecl) : Option SteleError :=
  match elaborateExtended c with
  | .error e => some e
  | .ok _ => none

private def quote : External := ⟨"quote",0x12345678,[.uint256,.address]⟩

private def query (body : List Stmt) : ExtendedDecl :=
  { toContractDecl := fixture .uint256 body, external := [quote] }

/-- A private entry cannot shadow a public transition of the same name.
A public entry may be used by its own ABI arm and by other procedures. -/
theorem procedureNamespace :
    let table := (prepareContract internalOnly).toOption.get (by decide +kernel)
    let collision := {table with transitions := [fTransition]}
    let two := {table with procedures := table.procedures ++ table.procedures}
    (extError collision, extError two, extError ((prepareContract reuse).toOption.get (by decide +kernel))) =
      (some (.duplicate "f"), some (.duplicate "f"), none) := by decide +kernel

/-- The declarations are checked even when their slots and methods are unused. -/
theorem rejectInvalidTables :
    extError { query [] with transient := [{upper with slot := Sonatina.wordMod}] } =
      some (.invalidSlot Sonatina.wordMod) ∧
    extError { query [] with external := [{quote with selector := 2^32}] } =
      some (.invalidSelector (2^32)) ∧
    extError { query [] with external := [quote,quote] } = some (.duplicate quote.name) ∧
    extError { query [] with immutables := [⟨"v",.uint256⟩,⟨"v",.bool⟩] } = some (.duplicate "v") :=
  by decide +kernel

theorem rejectUndeclaredBindings :
    extError (query [.return [.extra (.transient "t") .nil]]) = some (.unknownSlot "t") ∧
    extError (query [.tstore "t" .nil (.intLit 1)]) = some (.unknownSlot "t") ∧
    extError (query [.return [.extra (.immutable "x") .nil]]) = some (.unknownSlot "x") ∧
    ctorError { taggedCtor with body := [.setImmutable "other" (.intLit 1)] } [] =
      some (.unknownSlot "other") := by decide +kernel

theorem rejectUndeclaredCalls :
    extError (query [.external true (.env .caller) (.intLit 0) "absent" [] "v"]) =
      some (.unknownCallable "absent") ∧
    extError (query [.checked true (.env .caller) (.intLit 0) "absent" [] "v" "err" [] []]) =
      some (.unknownCallable "absent") ∧
    extError (query [.internalCall quote.name [.var "x"] "v"]) = some (.unknownCallable quote.name) :=
  by decide +kernel

theorem rejectExternalArity :
    extError (query [
      .external true (.env .caller) (.intLit 0) quote.name [.var "x"] "r", .return [.var "r"]]) =
      some (.unsupported "external argument count") := by decide +kernel

/-- Raw data must shadow the argument even when it is outside the scalar fragment. -/
theorem rejectShadowedRaw :
    localError (fixture .uint256 [
      .raw .delegatecall (.env .caller) (.intLit 0) "ok" "x", .return [.var "x"]]) =
      some (.unknownLocal "x") := by decide +kernel

set_option backward.match.sparseCases false in
/-- Check the ordered input words, both continuations, and the distinction
between a failed callee and a successful callee with malformed output. -/
private def tryQuote (ok : Bool) (len : Nat) : Option (Option Nat) := do
  let d ← (elaborateExtended (query [
    .checked true (.env .caller) (.intLit 0) quote.name [.var "x",.env .caller] "answer" "error"
      [.return [.var "answer"]] [.return [.intLit 19]]])).toOption
  let host : Host := {send := fun _ kind target amount sel args _ =>
    if kind == .call && target == 7 && amount == 0 && sel == some quote.selector && args == [5,7]
    then {success := ok,size := len,word := 35}
    else {success := true,size := 0}}
  let v ← d.eval (ElgotModel.fuel machine ops) ⟨⟩ {state 5 with aux.host := host} 2
  match v with
  | .inl _ => return none
  | .inr (.inr (.inl n),_) => return some n
  | _ => none

theorem checkedReplies :
    (tryQuote true 33,tryQuote false 0,tryQuote true 31) =
      (some (some 35),some (some 19),some none) := by decide +kernel

/-- A byte-string binding cannot travel through a scalar frame, even when
its name coincides with the outer parameter. Rejoining does not need it. -/
private def hideData : Stmt :=
  .raw .delegatecall (.env .caller) (.intLit 0) "ok" "x"

private def hideError : Stmt :=
  .checked true (.env .caller) (.intLit 0) quote.name [.intLit 1,.env .caller] "value" "x" [] []

theorem omitByteBindings :
    let finish := Stmt.return [.intLit 7]
    (localError (fixture .uint256 [.ite (.boolLit true) [hideData] [],finish]),
     extError (query [.while (.boolLit false) [hideError],finish]),
     extError (query [.ite (.boolLit true) [hideError] [],.return [.var "x"]])) =
      (none,none,some (.unknownLocal "x")) := by decide +kernel

set_option backward.match.sparseCases false in
private def onlyFirst : {A : Sonatina.Sequent.Ty Unit} → {Γ Δ : Ctx Unit} → Consumer L A Γ Δ → Bool
  | _, _, _, .splitFst _ => true
  | _, _, _, _ => false

private def projectsHead : Bool :=
  let x : Internal.Var := ⟨.localVar "x",.uint256⟩
  let slots := [x,⟨.localVar "y",.uint256⟩,⟨.localVar "z",.uint256⟩]
  match Internal.unpack (Internal.resume [x] .here) (Γ := []) (Δ := [W]) slots [] with
  | .ok k => onlyFirst k.term
  | .error _ => false

/-- Selecting only the head leaves no administrative cut on the dead tail. -/
theorem deadFrameTail : projectsHead = true := by decide +kernel

theorem scalarWrites :
    (Internal.stmt {} hideData).writes = [.localVar "ok"] ∧
    (Internal.stmt {external := [quote]} hideError).writes = [.localVar "value"] := by decide +kernel

/-- A private leaf may ignore its parameter and omit its normal exit. -/
theorem ignoredArgument :
    let arg : Param := ⟨"x",.uint256⟩
    (Internal.procedure {} arg .uint256 [.return [.intLit 3]]).toOption.isSome = true ∧
    (Procedure.extract Internal.fail).isSome = true :=
  by decide +kernel

end Frontend.Checks.Stele
