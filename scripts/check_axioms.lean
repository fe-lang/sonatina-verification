import Lean
import LeanChecker.Replay

/-!
# Compiled-Environment Axiom, Import-Wall, Coverage, & Doc-Symbol Checker

Inspects compiled `.olean` environments directly via memoized transitive axiom collection
(self-checked against `Lean.collectAxioms`), banned primitive checks (`sorryAx`, `ofReduce*`,
`trustCompiler`, `axiom`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `unsafe`, `opaque`,
and `noncomputable` outside bridges), `Prelude` self-sufficiency, test/check import isolation,
workspace coverage, partitioned kernel replay, and semantic verification of
``[`Symbol`](Path/To/Module.lean)`` references in tracked Markdown files.

Usage:
  lake env lean --run scripts/check_axioms.lean [--profile] [--no-replay | --replay-only | --replay-partition NAME]
-/

open Lean

def forbiddenEverywhere : NameSet :=
  NameSet.empty
    |>.insert ``sorryAx
    |>.insert ``Lean.ofReduceBool
    |>.insert ``Lean.ofReduceNat
    |>.insert `Lean.ofReduceString
    |>.insert ``Lean.trustCompiler

def parseModuleName (s : String) : Name :=
  (s.splitOn ".").foldl (init := .anonymous) fun acc part =>
    if part.isEmpty then acc else .str acc part

def isTestMod (m : Name) : Bool :=
  m.getRoot.toString.endsWith "Tests" ||
  m.components.contains `Checks ||
  m.components.contains `Tests

def isCoreModule (m : Name) : Bool := (`Sonatina.Core).isPrefixOf m

/-- Imports name workspace roots. Only the toolchain's Init is implicit.
For a bridge, oracleImports names permitted direct external roots. -/
structure Policy where
  imports : List Name
  propAxioms : List Name := []
  typeAxioms : List Name := []
  bridge : Bool := false
  oracleImports : List Name := []

private def policy (m : Name) : Option Policy :=
  let constructive := [``propext, ``Quot.sound]
  let optIn := m == `Prelude.Axiom || m == `PreludeTests.Axiom
  match m.getRoot with
  | `Prelude => some { imports := [`Prelude], propAxioms := if optIn then [``Quot.sound] else [] }
  | `PreludeTests => some { imports := [`Prelude, `PreludeTests], propAxioms := if optIn then [``Quot.sound] else [] }
  | `Sonatina => some { imports := [`Prelude, `Sonatina], propAxioms := constructive }
  | `Backend => some { imports := [`Prelude, `Sonatina, `Backend], propAxioms := constructive }
  | `Frontend => some { imports := [`Prelude, `Sonatina, `Frontend], propAxioms := constructive }
  | `SonatinaExamples => some {
      imports := [`Prelude, `Sonatina, `Backend, `Frontend, `SonatinaExamples], propAxioms := constructive }
  | `EvmBridge => some {
      imports := [`Prelude, `Sonatina, `Backend, `Frontend, `EvmBridge]
      propAxioms := ``Classical.choice :: constructive, bridge := true, oracleImports := [`Ethereum, `Mathlib] }
  | `SteleBridge => some {
      imports := [`Prelude, `Sonatina, `Backend, `Frontend, `SonatinaExamples, `EvmBridge, `SteleBridge]
      propAxioms := ``Classical.choice :: constructive, bridge := true
      oracleImports := [`Stele, `ABI, `EVM, `Ethereum, `Mathlib, `Reasoning, `Examples] }
  | `SteleBridgeAuto => some {
      imports := [`Prelude, `Sonatina, `Backend, `Frontend, `SonatinaExamples, `EvmBridge, `SteleBridge, `SteleBridgeAuto]
      propAxioms := ``Classical.choice :: constructive, bridge := true
      oracleImports := [`Stele, `ABI, `EVM, `Ethereum, `Mathlib, `Reasoning, `Examples] }
  | _ => none

/-- A package may need other toolchain modules transitively. Direct package
imports and all references to the oracles themselves must be authorized.
Example imports are limited to source specs and their immutable declarations. -/
private def Policy.external (rule : Policy) (m : Name) (direct : Bool) : Bool :=
  let root := m.getRoot
  let oracle := [`Stele, `ABI, `EVM, `Examples, `Ethereum, `Mathlib, `Reasoning].contains root
  root == `Init || (rule.bridge && ((!direct && !oracle) || rule.oracleImports.contains root) &&
    (root != `Examples || [`Examples.Truth.Spec, `Examples.Pow.Spec, `Examples.Reuse.Spec, `Examples.ERC20.Spec,
      `Examples.CtorTruth.Spec, `Examples.CtorStore.Spec, `Examples.TinyImmutable.Spec,
      `Examples.TinyImmutable.Immutables, `Examples.Caller.Spec, `Examples.SimpleAuction.Spec].contains m))

def isPropSort : Expr → Bool
  | .sort .zero => true
  | _ => false

def isPropOrPredicate (e : Expr) : MetaM Bool :=
  Meta.withTransparency .all do
    if ← Meta.isProp e then
      return true
    Meta.forallTelescopeReducing e fun _ body => do
      let body ← Meta.whnf body
      pure (isPropSort body)

def unionNameSet (a b : NameSet) : NameSet :=
  b.foldl (init := a) fun acc n => acc.insert n

def directDeps (cinfo : ConstantInfo) : NameSet :=
  match cinfo with
  | .defnInfo v => unionNameSet v.type.getUsedConstantsAsSet v.value.getUsedConstantsAsSet
  | .thmInfo v => unionNameSet v.type.getUsedConstantsAsSet v.value.getUsedConstantsAsSet
  | .opaqueInfo v => unionNameSet v.type.getUsedConstantsAsSet v.value.getUsedConstantsAsSet
  | .inductInfo v => v.ctors.foldl (init := v.type.getUsedConstantsAsSet) fun acc c => acc.insert c
  | .ctorInfo v => v.type.getUsedConstantsAsSet
  | .recInfo v => v.type.getUsedConstantsAsSet
  | .axiomInfo v => v.type.getUsedConstantsAsSet
  | .quotInfo _ => {}

structure AxState where
  cache : Std.HashMap Name NameSet := {}
  nextIdx : Nat := 0
  indices : Std.HashMap Name Nat := {}
  onStack : NameSet := {}
  stack : Array Name := #[]
  axsMap : Std.HashMap Name NameSet := {}

partial def collectAxiomsMemo (env : Environment) (n : Name) :
    StateM AxState (NameSet × Nat) := do
  let st ← get
  if let some cached := st.cache[n]? then
    return (cached, st.nextIdx)
  let some cinfo := env.find? n
    | return ({}, st.nextIdx)
  let myIdx := st.nextIdx
  set {
    st with
    nextIdx := myIdx + 1
    indices := st.indices.insert n myIdx
    onStack := st.onStack.insert n
    stack := st.stack.push n
  }
  let mut uLow := myIdx
  let mut uAxs : NameSet :=
    match cinfo with
    | .axiomInfo _ => NameSet.empty.insert n
    | _ => {}
  for d in (directDeps cinfo).toList do
    let stNow ← get
    if let some cached := stNow.cache[d]? then
      uAxs := unionNameSet uAxs cached
    else if stNow.onStack.contains d then
      let dIdx := stNow.indices[d]?.getD myIdx
      if dIdx < uLow then
        uLow := dIdx
    else if (env.find? d).isSome then
      let (dAxs, dLow) ← collectAxiomsMemo env d
      uAxs := unionNameSet uAxs dAxs
      if dLow < uLow then
        uLow := dLow
  modify fun s => { s with axsMap := s.axsMap.insert n uAxs }
  if uLow == myIdx then
    let mut scc : Array Name := #[]
    let mut sccAxs := uAxs
    let mut s ← get
    repeat
      let some w := s.stack.back? | break
      s := { s with stack := s.stack.pop, onStack := s.onStack.erase w }
      scc := scc.push w
      if let some wAxs := s.axsMap[w]? then
        sccAxs := unionNameSet sccAxs wAxs
      if w == n then
        break
    let mut newCache := s.cache
    let mut newAxsMap := s.axsMap
    for w in scc do
      newCache := newCache.insert w sccAxs
      newAxsMap := newAxsMap.erase w
    set { s with cache := newCache, axsMap := newAxsMap }
    return (sccAxs, uLow)
  else
    return (uAxs, uLow)

def sameNameSet (a b : NameSet) : Bool :=
  a.size == b.size && a.all fun n => b.contains n

partial def collectDirModules (ext : String) (dir : System.FilePath) (modPref : Name) : IO (Array Name) := do
  if !(← dir.pathExists) then
    return #[]
  let entries ← dir.readDir
  let mut out : Array Name := #[]
  for entry in entries do
    let fn := entry.fileName
    let p := entry.path
    if ext == "olean" && (fn.endsWith ".olean.private" || fn.endsWith ".olean.server") then
      throw <| IO.userError s!"unsupported multipart workspace artifact: {p}"
    if ← p.isDir then
      let sub ← collectDirModules ext p (.str modPref fn)
      out := out ++ sub
    else if p.extension == some ext then
      if let some stem := p.fileStem then
        out := out.push (.str modPref stem)
  return out

partial def reachableNames (graph : Std.HashMap Name (Array Name)) (roots : Array Name) : NameSet :=
  go roots.toList {}
where
  go : List Name → NameSet → NameSet
  | [], seen => seen
  | cur :: rest, seen =>
      if seen.contains cur then
        go rest seen
      else
        let seen := seen.insert cur
        let deps := graph[cur]?.getD #[]
        go (deps.foldl (init := rest) fun acc d => if seen.contains d then acc else d :: acc) seen

abbrev Imports := Std.HashMap Name (Array Name)

/-- Walk through package modules too. Checking the root name of a direct
import alone misses both relays and third-party modules named like ours. -/
def checkImportWalls (built : NameSet) (graph : Imports) : Array String := Id.run do
  let mut failures := #[]
  for modName in built do
    let some rule := policy modName
      | failures := failures.push s!"[IMPORT WALL] unregistered workspace root for `{modName}`"
        continue
    if isCoreModule modName && (isTestMod modName || modName.components.contains `Examples) then
      failures := failures.push s!"[CORE LOCATION] move check or example `{modName}` outside Sonatina.Core"
    let deps := reachableNames graph (graph[modName]?.getD #[])
    let mut reported : NameSet := {}
    for m in deps do
      let root := m.getRoot
      if !built.contains m then
        if rule.external m ((graph[modName]?.getD #[]).contains m) then continue
        unless reported.contains root do
          failures := failures.push s!"[IMPORT WALL] {modName} reaches external module `{m}` ({root})"
          reported := reported.insert root
      else if !rule.imports.contains root ||
          ((`Backend.Reg).isPrefixOf modName && (`Backend.Evm).isPrefixOf m) ||
          ((`Backend.Evm).isPrefixOf modName && (`Backend.Reg).isPrefixOf m) ||
          (isCoreModule modName && root != `Prelude && !isCoreModule m) ||
          (isTestMod m && (!isTestMod modName || root != modName.getRoot)) ||
          (m == `Prelude.Axiom && modName != `PreludeTests.Axiom) || m == `PreludeTests.Axiom then
        failures := failures.push s!"[IMPORT WALL] {modName} reaches forbidden workspace module `{m}`"
  return failures

/-- An import alone does not use a compiler API. Follow declaration references
from clients outside Core, including the example compiler and excluding tests.
Only a full workspace check has all the clients available. -/
def checkCoreClients (mods : Array Name) (decls : Array (Name × Name × ConstantInfo)) :
    Array String := Id.run do
  let mut graph : Std.HashMap Name (Array Name) := {}
  let mut clients : Array Name := #[]
  for (name, modName, info) in decls do
    if isCoreModule modName then
      graph := graph.insert name (directDeps info).toList.toArray
    else if !isTestMod modName then
      clients := clients ++ (directDeps info).toList.toArray
  let used := reachableNames graph clients
  let mut consumed : NameSet := {}
  for (name, modName, _) in decls do
    if used.contains name then
      consumed := consumed.insert modName
  let mut failures := #[]
  for m in mods do
    if isCoreModule m && m != `Sonatina.Core && !consumed.contains m then
      failures := failures.push s!"[UNUSED CORE] `{m}` has no declaration used by a non-test client outside Core"
  return failures

/-- Check sources against the loaded build, including files which Lake
never saw. A module with definitions needs a test client in its own library. -/
def checkOrphansAndCoverage (built : NameSet) (graph : Imports) (nonempty : NameSet) :
    IO (Array String) := do
  let mut failures := #[]
  let roots := built.foldl (init := NameSet.empty) fun acc m => acc.insert m.getRoot
  for root in roots do
    let path := System.FilePath.mk root.toString
    let mut sources ← collectDirModules "lean" path root
    if ← path.addExtension "lean" |>.pathExists then sources := sources.push root
    let checks := built.toList.toArray.filter fun m =>
      isTestMod m && (m.getRoot == root || m.getRoot.toString == s!"{root}Tests")
    let covered := reachableNames graph checks
    for m in sources do
      if !built.contains m then
        let kind := if isTestMod m then "TEST" else "MODULE"
        failures := failures.push s!"[ORPHAN {kind}] `{m}` on disk has no workspace build output"
      else if !checks.isEmpty && !isTestMod m && nonempty.contains m && !covered.contains m then
        failures := failures.push s!"[NO CHECK COVERAGE] `{m}` is not imported by a check for `{root}`"
  return failures

private def isExternalUrl (s : String) : Bool :=
  let arr := s.toList.toArray
  if h : 0 < arr.size then
    let c0 := arr[0]
    if !c0.isAlpha then
      false
    else Id.run do
      for i in [1:arr.size] do
        let c := arr[i]!
        if c == ':' then
          return true
        if !(c.isAlphanum || c == '+' || c == '-' || c == '.') then
          return false
      return false
  else
    false

private def parentDir (path : String) : String :=
  match (path.splitOn "/").reverse with
  | [] => ""
  | [_] => ""
  | _ :: rest => "/".intercalate rest.reverse

private def normalizeRelPath (baseDir : String) (relTarget : String) : Option String := Id.run do
  let baseParts := if baseDir.isEmpty then [] else baseDir.splitOn "/"
  let relParts := relTarget.splitOn "/"
  let mut stack : Array String := #[]
  for part in baseParts ++ relParts do
    if part.isEmpty || part == "." then
      continue
    else if part == ".." then
      if stack.isEmpty then
        return none
      stack := stack.pop
    else
      stack := stack.push part
  return some ("/".intercalate stack.toList)

private def isWhitespaceChar (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def stripLinkTitle (raw : String) : String := Id.run do
  let t := raw.trimAscii.toString
  let arr := t.toList.toArray
  let mut out := ""
  for c in arr do
    if isWhitespaceChar c then
      break
    out := out.push c
  return out

private def extractCodeSpans (label : String) : Array String := Id.run do
  let arr := label.toList.toArray
  let n := arr.size
  let mut out : Array String := #[]
  let mut i := 0
  while i < n do
    let c := arr[i]!
    if c == '\\' && i + 1 < n then
      i := i + 2
      continue
    if c == '`' then
      let mut j := i
      while j < n && arr[j]! == '`' do
        j := j + 1
      let ticks := j - i
      let mut k := j
      let mut closed := false
      while k < n do
        if arr[k]! == '`' then
          let mut m := k
          while m < n && arr[m]! == '`' do
            m := m + 1
          if m - k == ticks then
            let mut inner := ""
            for idx in [j:k] do
              inner := inner.push arr[idx]!
            out := out.push inner
            i := m
            closed := true
            break
          k := m
        else
          k := k + 1
      if !closed then
        i := j
    else
      i := i + 1
  return out

private def parseRefDef? (line : String) : Option (String × String) := Id.run do
  let arr := line.toList.toArray
  let n := arr.size
  let mut i := 0
  while i < n && i < 3 && arr[i]! == ' ' do
    i := i + 1
  if i >= n || arr[i]! != '[' then
    return none
  let mut j := i + 1
  while j < n && arr[j]! != ']' do
    if arr[j]! == '\\' && j + 1 < n then
      j := j + 2
    else
      j := j + 1
  if j + 1 >= n || arr[j]! != ']' || arr[j + 1]! != ':' then
    return none
  let mut label := ""
  for idx in [i + 1:j] do
    label := label.push arr[idx]!
  let mut p := j + 2
  while p < n && isWhitespaceChar arr[p]! do
    p := p + 1
  if p >= n then
    return none
  let mut rest := ""
  for idx in [p:n] do
    rest := rest.push arr[idx]!
  let dest0 := stripLinkTitle rest
  let dest :=
    if dest0.startsWith "<" && dest0.endsWith ">" && dest0.length >= 2 then
      ((dest0.drop 1).dropEnd 1).toString
    else
      dest0
  return some (label, dest)

private def extractMarkdownLinks (text : String) : Array (Nat × String × String) := Id.run do
  let lines := text.splitOn "\n"
  let mut links : Array (Nat × String × String) := #[]
  let mut fenceChar : Option Char := none
  let mut fenceLen : Nat := 0
  let mut lineno : Nat := 0

  for rawLine in lines do
    lineno := lineno + 1
    let line := if rawLine.endsWith "\r" then (rawLine.dropEnd 1).toString else rawLine
    let arr := line.toList.toArray
    let n := arr.size
    let mut indent := 0
    while indent < n && arr[indent]! == ' ' do
      indent := indent + 1

    match fenceChar with
    | some fc =>
      if indent <= 3 then
        let mut r := indent
        while r < n && arr[r]! == fc do
          r := r + 1
        if r - indent >= fenceLen then
          let mut onlySpace := true
          for idx in [r:n] do
            if !isWhitespaceChar arr[idx]! then
              onlySpace := false
              break
          if onlySpace then
            fenceChar := none
            fenceLen := 0
      continue
    | none =>
      if indent <= 3 && indent + 2 < n && (arr[indent]! == '`' || arr[indent]! == '~') then
        let fc := arr[indent]!
        let mut r := indent
        while r < n && arr[r]! == fc do
          r := r + 1
        let run := r - indent
        if run >= 3 then
          let mut okFence := true
          if fc == '`' then
            for idx in [r:n] do
              if arr[idx]! == '`' then
                okFence := false
                break
          if okFence then
            fenceChar := some fc
            fenceLen := run
            continue

    if let some (refLbl, refDest) := parseRefDef? line then
      links := links.push (lineno, refLbl, refDest)
      continue

    let mut i := 0
    while i < n do
      let c := arr[i]!
      if c == '\\' && i + 1 < n then
        i := i + 2
        continue
      if c == '`' then
        let mut j := i
        while j < n && arr[j]! == '`' do
          j := j + 1
        let ticks := j - i
        let mut k := j
        let mut closed := false
        while k < n do
          if arr[k]! == '`' then
            let mut m := k
            while m < n && arr[m]! == '`' do
              m := m + 1
            if m - k == ticks then
              i := m
              closed := true
              break
            k := m
          else
            k := k + 1
        if !closed then
          i := j
        continue
      if c == '[' then
        let mut j := i + 1
        let mut depth : Nat := 1
        while j < n && depth > 0 do
          let ch := arr[j]!
          if ch == '\\' && j + 1 < n then
            j := j + 2
            continue
          if ch == '`' then
            let t0 := j
            while j < n && arr[j]! == '`' do
              j := j + 1
            let ticks := j - t0
            let mut k := j
            while k < n do
              if arr[k]! == '`' then
                let mut m := k
                while m < n && arr[m]! == '`' do
                  m := m + 1
                if m - k == ticks then
                  j := m
                  break
                k := m
              else
                k := k + 1
            continue
          if ch == '[' then
            depth := depth + 1
          else if ch == ']' then
            depth := depth - 1
            if depth == 0 then
              break
          j := j + 1
        if depth == 0 && j + 1 < n && arr[j + 1]! == '(' then
          let mut label := ""
          for idx in [i + 1:j] do
            label := label.push arr[idx]!
          let mut p := j + 2
          while p < n && (arr[p]! == ' ' || arr[p]! == '\t') do
            p := p + 1
          if p < n && arr[p]! == '<' then
            let mut endA := p + 1
            while endA < n && arr[endA]! != '>' do
              endA := endA + 1
            if endA < n && arr[endA]! == '>' then
              let mut closeP := endA + 1
              while closeP < n && arr[closeP]! != ')' do
                closeP := closeP + 1
              if closeP < n && arr[closeP]! == ')' then
                let mut dest := ""
                for idx in [p + 1:endA] do
                  dest := dest.push arr[idx]!
                links := links.push (lineno, label, dest.trimAscii.toString)
                i := closeP + 1
                continue
          let mut pDepth : Nat := 1
          let mut q := p
          while q < n && pDepth > 0 do
            let ch := arr[q]!
            if ch == '\\' && q + 1 < n then
              q := q + 2
              continue
            if ch == '(' then
              pDepth := pDepth + 1
            else if ch == ')' then
              pDepth := pDepth - 1
              if pDepth == 0 then
                break
            q := q + 1
          if pDepth == 0 then
            let mut rawDest := ""
            for idx in [p:q] do
              rawDest := rawDest.push arr[idx]!
            links := links.push (lineno, label, stripLinkTitle rawDest)
            i := q + 1
            continue
        i := i + 1
        continue
      i := i + 1
  return links

private def isSuffixOf (suf full : List String) : Bool :=
  let k := suf.length
  let m := full.length
  m >= k && full.drop (m - k) == suf

abbrev Decls := Array (Name × Name × ConstantInfo)

private def buildModuleDeclIndex (env : Environment) (decls : Decls) :
    CoreM (Std.HashMap Name (Array (List String))) := do
  let mut idx : Std.HashMap Name (Array (List String)) := {}
  for (name, modName, cinfo) in decls do
    let hasRange := (← Lean.findDeclarationRanges? name).isSome
    let isProj := env.isProjectionFn name
    let isCtor := match cinfo with | .ctorInfo _ => true | _ => false
    if hasRange || isProj || isCtor then
      let userName := Lean.privateToUserName name
      let mut arr := idx[modName]?.getD #[]
      arr := arr.push (userName.components.map toString)
      if let .inductInfo _ := cinfo then
        if let some sinfo := Lean.getStructureInfo? env name then
          for field in sinfo.fieldNames do
            let fieldName := userName ++ field
            arr := arr.push (fieldName.components.map toString)
      idx := idx.insert modName arr
  return idx

private def trackedMarkdownFiles : IO (Except String (Array String)) := do
  let out ← IO.Process.output { cmd := "git", args := #["ls-files", "-z"] }
  if out.exitCode != 0 then
    return .error s!"`git ls-files -z` failed (exit {out.exitCode}): {out.stderr.trimAscii.toString}"
  let nul := String.singleton (Char.ofNat 0)
  let files := (out.stdout.splitOn nul).foldl (init := #[]) fun acc entry =>
    if !entry.isEmpty && entry.endsWith ".md" then acc.push entry else acc
  return .ok files

def checkDocSymbols (env : Environment) (decls : Decls) (loadedMods : NameSet) :
    CoreM (Array String × Nat) := do
  let mut failures : Array String := #[]
  let mut checkedSyms : Nat := 0
  let mdFiles ← match ← (trackedMarkdownFiles : IO _) with
    | .ok fs => pure fs
    | .error err =>
        return (#[s!"[DOC SYMBOL] {err}"], 0)
  let declIndex ← buildModuleDeclIndex env decls

  for mdFile in mdFiles do
    let mdPath := System.FilePath.mk mdFile
    if !(← mdPath.pathExists) then
      continue
    let text ← IO.FS.readFile mdPath
    let mdDir := parentDir mdFile
    for (lineno, label, rawDest) in extractMarkdownLinks text do
      if rawDest.isEmpty || isExternalUrl rawDest then
        continue
      let pathPart := (rawDest.splitOn "#").headD ""
      if !pathPart.endsWith ".lean" then
        continue
      let some relPath := normalizeRelPath mdDir pathPart
        | failures := failures.push s!"[DOC SYMBOL] {mdFile}:{lineno}: target escapes workspace: `{rawDest}`"
          continue
      if !(← System.FilePath.mk relPath |>.pathExists) then
        failures := failures.push s!"[DOC LINK MISSING] {mdFile}:{lineno}: missing Lean target `{relPath}`"
        continue
      let codeSpans := extractCodeSpans label
      if codeSpans.isEmpty then
        continue
      let modPath := (relPath.dropEnd 5).toString.replace "/" "."
      let targetMod := parseModuleName modPath
      if !loadedMods.contains targetMod then
        unless relPath.startsWith "scripts/" do
          failures := failures.push s!"[DOC SYMBOL] {mdFile}:{lineno}: unaudited module `{targetMod}`"
        continue
      let modDecls := declIndex[targetMod]?.getD #[]
      for rawSym in codeSpans do
        let sym := rawSym.trimAscii.toString
        if sym == targetMod.toString || sym == relPath || sym == pathPart then
          continue
        checkedSyms := checkedSyms + 1
        let hasSpace := sym.toList.any isWhitespaceChar
        let symParts := sym.splitOn "."
        let validIdent := !sym.isEmpty && !hasSpace && symParts.all fun p => !p.isEmpty
        let hits := (modDecls.filter (isSuffixOf symParts ·)).toList.eraseDups
        if !validIdent || hits.isEmpty then
          failures := failures.push
            s!"[DOC SYMBOL] {mdFile}:{lineno}: `{sym}` not found in compiled module `{targetMod}` ({relPath})"
        else if hits.length > 1 && !hits.contains symParts then
          failures := failures.push s!"[DOC SYMBOL] {mdFile}:{lineno}: ambiguous `{sym}` in `{targetMod}`: {hits}"
  return (failures, checkedSyms)

def inspectAll (env : Environment) (built : NameSet) (graph : Imports) (decls : Decls) :
    MetaM (Array String × Nat) := do
  let csimpThms := (Lean.Compiler.CSimp.ext.getState env).thmNames
  let mut failures := checkImportWalls built graph
  let mut memoState : AxState := {}
  failures := failures ++ checkCoreClients built.toList.toArray decls
  let nonempty := decls.foldl (init := NameSet.empty) fun acc (_, m, _) => acc.insert m
  failures := failures ++ (← (checkOrphansAndCoverage built graph nonempty : IO _))
  let (docFailures, docSymCount) ← checkDocSymbols env decls built
  failures := failures ++ docFailures

  let mut candidates : Array (String × String × Name × Name) := #[]
  for (declName, modName, cinfo) in decls do
    match cinfo with
    | .defnInfo _ | .thmInfo _ =>
      candidates := candidates.push (modName.toString, declName.toString, declName, modName)
    | _ => continue
  let sortedCandidates := candidates.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1
  let mut sampleMods : NameSet := {}
  let mut selfCheckTargets : Array Name := #[]
  for (_, _, declName, modName) in sortedCandidates do
    if selfCheckTargets.size >= 8 then
      break
    if sampleMods.contains modName then
      continue
    sampleMods := sampleMods.insert modName
    selfCheckTargets := selfCheckTargets.push declName
  if (env.find? `Prelude.Axiom.funext).isSome && !selfCheckTargets.contains `Prelude.Axiom.funext then
    selfCheckTargets := selfCheckTargets.push `Prelude.Axiom.funext

  if selfCheckTargets.isEmpty then
    failures := failures.push "[SELF-CHECK EMPTY] no workspace definitions or theorems were loaded"
  else
    for sc in selfCheckTargets do
      let ((memoSet, _), nextState) := (collectAxiomsMemo env sc).run memoState
      memoState := nextState
      let refArr ← Lean.collectAxioms sc
      let refSet := refArr.foldl (init := NameSet.empty) fun acc a => acc.insert a
      unless sameNameSet memoSet refSet do
        let mList := memoSet.toList.map toString
        let rList := refSet.toList.map toString
        failures := failures.push s!"[SELF-CHECK MISMATCH] {sc}: memo={mList} vs Lean.collectAxioms={rList}"

  for (declName, modName, cinfo) in decls do
    let top := modName.getRoot
    let rule := (policy modName).getD { imports := [] }

    if let .axiomInfo _ := cinfo then
      failures := failures.push s!"[AXIOM DECL] {modName}: {declName}"

    if let some impl := Lean.Compiler.getImplementedBy? env declName then
      failures := failures.push s!"[IMPLEMENTED_BY] {modName}: {declName} -> {impl}"

    if Lean.isExtern env declName then
      failures := failures.push s!"[EXTERN] {modName}: {declName}"

    if csimpThms.contains declName then
      failures := failures.push s!"[CSIMP] {modName}: {declName}"

    if cinfo.isUnsafe || (cinfo.isPartial && (Lean.Compiler.isUnsafeRecName? declName).isNone) then
      failures := failures.push s!"[UNSAFE] {modName}: {declName}"

    if let .opaqueInfo _ := cinfo then
      failures := failures.push s!"[OPAQUE] {modName}: {declName}"

    let noncomp := Lean.isNoncomputable env declName
    if noncomp && !rule.bridge then
      failures := failures.push s!"[NONCOMPUTABLE IN {top}] {modName}: {declName}"

    let ((axsSet, _), nextState) := (collectAxiomsMemo env declName).run memoState
    memoState := nextState
    if axsSet.isEmpty then continue
    let propLike ← isPropOrPredicate cinfo.type
    let ceiling := if propLike || (noncomp && rule.bridge) then rule.propAxioms else rule.typeAxioms
    for ax in axsSet do
      if forbiddenEverywhere.contains ax then
        failures := failures.push s!"[FORBIDDEN AXIOM] {modName}: {declName} uses {ax}"
      else if !ceiling.contains ax then
        let kind := if propLike then "PROP" else "EXEC"
        failures := failures.push s!"[{kind} AXIOM IN {top}] {modName}: {declName} uses {ax}"

  return (failures, docSymCount)

/-- Use the built files, including executables and off-prefix globs, as the
manifest for every mode. Only single-part workspace artifacts are supported. -/
private def buildDir : System.FilePath := ".lake/build/lib/lean"

private def discover : IO NameSet := do
  let files ← collectDirModules "olean" buildDir .anonymous
  if files.isEmpty then throw <| IO.userError "no workspace .oleans found, run lake build"
  let mut built : NameSet := {}
  for m in files do
    let expected := modToFilePath buildDir m "olean"
    if (← realPathNormalized (← findOLean m)) != (← realPathNormalized expected) then
      throw <| IO.userError s!"workspace module `{m}` shadowed on the Lean search path"
    if built.contains m then throw <| IO.userError s!"duplicate workspace module: {m}"
    built := built.insert m
  return built

private def checkInit (lib : System.FilePath) (m : Name) : IO Unit := do
  if m.getRoot == `Init then
    if (← realPathNormalized (← findOLean m)) != (← realPathNormalized (modToFilePath lib m "olean")) then
      throw <| IO.userError s!"external module `{m}` shadows the toolchain"

private def importsOf (names : NameSet) : Array Import :=
  names.toList.toArray.map fun m => { module := m }

private def audit (lib : System.FilePath) (built : NameSet) : IO UInt32 := do
  let env ← importModules (importsOf built) {} 0 (loadExts := true)
  let mut decls : Decls := #[]
  let mut graph : Imports := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    graph := graph.insert m (data.imports.map (·.module))
    checkInit lib m
    if built.contains m then
      for ci in data.constants do
        decls := decls.push (ci.name, m, ci)
  for m in built do
    unless graph.contains m do throw <| IO.userError s!"unaudited workspace artifact: {m}"

  let ctx : Core.Context := { fileName := "scripts/check_axioms.lean", fileMap := default }
  let ((failures, links), _) ← Core.CoreM.toIO
    (Meta.MetaM.run' (inspectAll env built graph decls)) ctx { env }
  if !failures.isEmpty then
    for f in failures do IO.eprintln s!"FAIL: {f}"
    IO.eprintln s!"check_axioms: FAILED ({failures.size} violations across {decls.size} declarations)."
    return 1
  IO.println s!"check_axioms: PASS ({built.size} modules, {decls.size} declarations, {links} doc symbols, import walls and coverage)."
  return 0

/-- A missing policy fails audit but never exempts a module from replay. -/
private def isBridge (m : Name) : Bool := (policy m).any (·.bridge)

private structure Partition where
  bridge : Option Name
  members : NameSet

private def Partition.label (p : Partition) : String :=
  p.bridge.map Name.toString |>.getD "core"

private def partitions (built : NameSet) : IO (Array Partition) := do
  let mut roots : NameSet := {}
  let mut core : NameSet := {}
  for m in built do
    if isBridge m then roots := roots.insert m.getRoot
    else core := core.insert m
  let mut parts : Array Partition := #[⟨none, core⟩]
  -- Stable Kahn order on the bridge policies. A row includes its own
  -- namespace for internal imports, which are replayed together.
  let mut pending := roots.toList.mergeSort Name.lt
  for _ in [:pending.length] do
    let some root := pending.find? (fun b => (policy b).any fun rule =>
      rule.imports.all fun dep => dep == b || !pending.contains dep)
      | throw <| IO.userError s!"cycle in bridge replay dependencies: {pending}"
    pending := pending.erase root
    if root == `core then throw <| IO.userError "reserved replay partition name: core"
    parts := parts.push ⟨some root, built.filter (·.getRoot == root)⟩
  let mut seen : NameSet := {}
  for p in parts do
    for m in p.members do
      if seen.contains m then throw <| IO.userError s!"overlapping replay partitions at {m}"
      seen := seen.insert m
  unless sameNameSet seen built do throw <| IO.userError "incomplete kernel replay manifest"
  return parts

private structure Targets where
  constants : Std.HashMap Name ConstantInfo
  imports : NameSet
  regions : Array CompactedRegion
  partialCount : Nat
  owners : Std.HashMap Name Name

/-- Read only the target files, without constructing an environment or
following imports. Constants point into the compacted regions. The worker
owns these mappings until it exits, including throughout kernel replay. -/
private def readTargets (members : NameSet) (profile := false) : IO Targets := do
  let mut owners : Std.HashMap Name Name := {}
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut imports : NameSet := {}
  let mut regions := #[]
  let mut partialCount := 0
  for m in members do
    let (data, region) ← readModuleData (modToFilePath buildDir m "olean")
    regions := regions.push region
    if data.isModule then throw <| IO.userError s!"unsupported multipart workspace module: {m}"
    if data.constNames.size != data.constants.size then
      throw <| IO.userError s!"inconsistent declaration index for {m}"
    for imp in data.imports do
      unless members.contains imp.module do imports := imports.insert imp.module
    for name in data.constNames, ci in data.constants do
      if name != ci.name then throw <| IO.userError s!"mismatched declaration name in {m}: {name}"
      if constants.contains name then throw <| IO.userError s!"duplicate workspace declaration: {name}"
      -- replay' processes logical declarations. Generated recursive runtime
      -- helpers remain in the map and undergo the full axiom audit.
      if ci.isPartial then partialCount := partialCount + 1
      if ci.isUnsafe || (ci.isPartial && (Lean.Compiler.isUnsafeRecName? name).isNone) then
        throw <| IO.userError s!"unreplayable declaration: {name}"
      if profile then owners := owners.insert name m
      constants := constants.insert name ci
  return ⟨constants, imports, regions, partialCount, owners⟩

/-- Check direct edges before loading the base, then its entire closure.
A bridge can use checked core modules and its oracle's dependencies. -/
private def checkBase (lib : System.FilePath) (built : NameSet) (p : Partition)
    (m : Name) (direct : Bool) : IO Unit := do
  if isBridge m then
    unless built.contains m && p.bridge.any (fun b =>
        m.getRoot != b && (policy b).any (·.imports.contains m.getRoot)) do
      throw <| IO.userError s!"{p.label} replay base contains forbidden bridge module: {m}"
  checkInit lib m
  if let some root := p.bridge then
    if !built.contains m then
      unless (policy root).any (·.external m direct) do
        throw <| IO.userError s!"{root} replay forbids external import {m}"
  else if built.contains m || m.getRoot != `Init then
    throw <| IO.userError s!"core replay requires a toolchain Init base, found {m}"

/-- Visit dependencies first so that charging a call to LeanChecker’s
replayConstant does not also charge it for the proofs it references.
LeanChecker itself still handles mutual blocks and postponed checks. -/
private partial def visitDeps (cs : Std.HashMap Name ConstantInfo) (n : Name) :
    StateM (NameSet × Array Name) Unit := do
  unless (← get).1.contains n do return
  modify fun (todo, ns) => (todo.erase n, ns)
  for d in cs[n]!.getUsedConstantsAsSet do visitDeps cs d
  modify fun (todo, ns) => (todo, ns.push n)

private def profiledReplay (base : Environment) (t : Targets) (p : Partition) : IO Unit := do
  let mut remaining : NameSet := {}
  for (n, ci) in t.constants do
    unless ci.isPartial do remaining := remaining.insert n
  let (_, (_, order)) := (show StateM (NameSet × Array Name) Unit from do
    for n in remaining do visitDeps t.constants n).run (remaining, #[])
  unless order.size == remaining.size do throw <| IO.userError "incomplete replay order"
  let timed : Environment.Replay'.M (Array (Name × Nat)) := do
    let mut times := #[]
    for n in order do
      let start ← IO.monoNanosNow
      Environment.Replay'.replayConstant n
      times := times.push (n, (← IO.monoNanosNow) - start)
    Environment.Replay'.checkPostponedConstructors
    Environment.Replay'.checkPostponedRecursors
    return times
  let (times, st) ← (timed.run { newConstants := t.constants }).run { env := base.toKernelEnv, remaining }
  unless st.remaining.isEmpty && st.pending.isEmpty do
    throw <| IO.userError "unfinished profile replay"
  let mut byModule : Std.HashMap Name Nat := {}
  for m in p.members do byModule := byModule.insert m 0
  for (n, ns) in times do
    let m := t.owners[n]!
    byModule := byModule.insert m (byModule[m]! + ns)
  for (m, ns) in byModule.toArray.qsort (fun a b => a.2 > b.2) do
    IO.println s!"profile [{p.label}] module {ns / 1000} us {m}"
  for (n, ns) in (times.qsort (fun a b => a.2 > b.2)).take 15 do
    IO.println s!"profile [{p.label}] decl {ns / 1000} us {t.owners[n]!} {n}"

/-- In profile mode only, use wait4 to report the isolated worker's
high-water mark. Darwin reports bytes and Linux reports KiB. -/
private def measureWorker (label : String) : IO UInt32 := do
  let wrapper := "import os,sys\n" ++
    "pid = os.posix_spawn(sys.argv[2],sys.argv[2:],os.environ)\n" ++
    "_,status,usage = os.wait4(pid,0)\n" ++
    "rss = usage.ru_maxrss * (1 if sys.platform=='darwin' else 1024)\n" ++
    "print('profile ['+sys.argv[1]+'] peak RSS',rss,'bytes')\n" ++
    "sys.exit(os.waitstatus_to_exitcode(status))"
  let proc ← IO.Process.spawn { cmd := "python3", args :=
    #["-c", wrapper, label, (← IO.appPath).toString, "-DautoImplicit=false",
      "-DrelaxedAutoImplicit=false", "-DwarningAsError=true", "--run",
      "scripts/check_axioms.lean", "--profile-worker", label] }
  proc.wait

private def replayPartition (lib : System.FilePath) (built : NameSet) (p : Partition)
    (profile : Bool) : IO UInt32 := do
  let start ← IO.monoMsNow
  let targets ← readTargets p.members profile
  for m in targets.imports do checkBase lib built p m true
  let baseEnv ← importModules (importsOf targets.imports) {} 0 (loadExts := false)
  for m in baseEnv.header.moduleNames do checkBase lib built p m false
  -- The replayer can reuse an existing theorem of the same type. Every
  -- target declaration must instead be fresh in this base environment.
  for (name, _) in targets.constants do
    if baseEnv.contains name then throw <| IO.userError s!"declaration already in replay base: {name}"
  let kernel ← IO.monoMsNow
  if profile then profiledReplay baseEnv targets p
  else discard <| baseEnv.replay' targets.constants
  let stop ← IO.monoMsNow
  IO.println s!"kernel replay [{p.label}]: PASS ({targets.regions.size} modules, \
    {targets.constants.size} entries, {targets.partialCount} partial runtime helpers, \
    {stop - kernel} ms kernel, {stop - start} ms total)"
  return 0

/-- Inherit Lake's search path and the running toolchain. Waiting here
ensures each environment has been reclaimed before starting the next. -/
private def child (args : Array String) : IO UInt32 := do
  (← IO.getStdout).flush
  let proc ← IO.Process.spawn {
    cmd := (← IO.appPath).toString
    args := #["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true",
              "--run", "scripts/check_axioms.lean"] ++ args }
  proc.wait

private def replayAll (built : NameSet) (parts : Array Partition) (profile : Bool) : IO UInt32 := do
  let start ← IO.monoMsNow
  -- Global preflight catches duplicate names even across disjoint bases.
  let count := (← readTargets built).constants.size
  for p in parts do
    let status ← if profile then measureWorker p.label else child #["--replay-partition", p.label]
    if status != 0 then
      IO.eprintln s!"kernel replay [{p.label}]: FAILED (exit {status})"
      return status
  IO.println s!"kernel replay: PASS ({built.size} modules, {count} entries, \
    {parts.size} partitions, {(← IO.monoMsNow) - start} ms)"
  return 0

def main (args : List String) : IO UInt32 := do
  let profile := args.contains "--profile"
  let args := args.filter (· != "--profile")
  if args.isEmpty then
    let status ← child #["--no-replay"]
    if status != 0 then return status
  let sysroot ← findSysroot
  initSearchPath sysroot
  let lib ← getLibDir sysroot
  let built ← discover
  match args with
  | ["--no-replay"] => audit lib built
  | [] | ["--replay-only"] => replayAll built (← partitions built) profile
  | [mode, label] =>
    if mode != "--replay-partition" && mode != "--profile-worker" then return 1
    let some p := (← partitions built).find? (·.label == label)
      | throw <| IO.userError s!"unknown replay partition: {label}"
    if profile then return ← measureWorker label
    replayPartition lib built p (mode == "--profile-worker")
  | _ =>
    IO.eprintln "Usage: lake env lean --run scripts/check_axioms.lean [--profile] [--no-replay | --replay-only | --replay-partition NAME]"
    return 1
