import Lean

/-!
# Compiled-Environment Axiom, Import-Wall, Coverage, & Doc-Symbol Checker

Inspects compiled `.olean` environments directly via memoized transitive axiom collection
(self-checked against `Lean.collectAxioms`), banned primitive checks (`sorryAx`, `ofReduce*`,
`trustCompiler`, `axiom`, `@[implemented_by]`, `@[extern]`, `@[csimp]`, `unsafe`, `opaque`,
and non-`EvmBridge` `noncomputable`), `Prelude` self-sufficiency, test/check import isolation,
dynamic `lakefile.toml` orphan & check-coverage checks, and semantic verification of
``[`Symbol`](Path/To/Module.lean)`` references in tracked Markdown files.

Usage:
  lake env lean --run scripts/check_axioms.lean [--root MOD ...]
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

def isPreludeOptIn (modName : Name) : Bool :=
  modName == `Prelude.Axiom

private def stripTomlComments (raw : String) : String := Id.run do
  let chars := raw.toList
  let arr := chars.toArray
  let n := arr.size
  let mut out := ""
  let mut i := 0
  let mut inQuote : Option Char := none
  let mut triple : Bool := false
  while i < n do
    let c := arr[i]!
    match inQuote with
    | some q =>
      if triple then
        if i + 2 < n && arr[i]! == q && arr[i + 1]! == q && arr[i + 2]! == q then
          out := out.push q |>.push q |>.push q
          inQuote := none
          triple := false
          i := i + 3
        else if q == '"' && c == '\\' && i + 1 < n then
          out := out.push c |>.push arr[i + 1]!
          i := i + 2
        else
          out := out.push c
          i := i + 1
      else
        if q == '"' && c == '\\' && i + 1 < n then
          out := out.push c |>.push arr[i + 1]!
          i := i + 2
        else
          out := out.push c
          if c == q then
            inQuote := none
          i := i + 1
    | none =>
      if i + 2 < n && (c == '"' || c == '\'') && arr[i + 1]! == c && arr[i + 2]! == c then
        inQuote := some c
        triple := true
        out := out.push c |>.push c |>.push c
        i := i + 3
      else if c == '"' || c == '\'' then
        inQuote := some c
        triple := false
        out := out.push c
        i := i + 1
      else if c == '#' then
        while i < n && arr[i]! != '\n' do
          i := i + 1
      else
        out := out.push c
        i := i + 1
  return out

private def extractQuotedStrings (s : String) : Array String := Id.run do
  let arr := s.toList.toArray
  let n := arr.size
  let mut out : Array String := #[]
  let mut i := 0
  while i < n do
    if arr[i]! == '"' then
      i := i + 1
      let mut cur := ""
      while i < n && arr[i]! != '"' do
        if arr[i]! == '\\' && i + 1 < n then
          cur := cur.push arr[i + 1]!
          i := i + 2
        else
          cur := cur.push arr[i]!
          i := i + 1
      if i < n && arr[i]! == '"' then
        i := i + 1
      out := out.push cur
    else if arr[i]! == '\'' then
      i := i + 1
      let mut cur := ""
      while i < n && arr[i]! != '\'' do
        cur := cur.push arr[i]!
        i := i + 1
      if i < n && arr[i]! == '\'' then
        i := i + 1
      out := out.push cur
    else
      i := i + 1
  return out

private def bracketBalance (s : String) : Int := Id.run do
  let arr := s.toList.toArray
  let n := arr.size
  let mut bal : Int := 0
  let mut inQuote : Option Char := none
  let mut i := 0
  while i < n do
    let c := arr[i]!
    match inQuote with
    | some '"' =>
      if c == '\\' && i + 1 < n then
        i := i + 2
      else
        if c == '"' then inQuote := none
        i := i + 1
    | some _ =>
      if c == '\'' then inQuote := none
      i := i + 1
    | none =>
      if c == '"' || c == '\'' then
        inQuote := some c
      else if c == '[' then
        bal := bal + 1
      else if c == ']' then
        bal := bal - 1
      i := i + 1
  return bal

private def stripSurroundingQuotes (s : String) : String :=
  let t := s.trimAscii.toString
  if t.length >= 2 && ((t.startsWith "\"" && t.endsWith "\"") || (t.startsWith "'" && t.endsWith "'")) then
    (t.drop 1).dropEnd 1 |>.toString
  else
    t

def parseLakefileLibs : IO (Array (Name × Array Name)) := do
  let raw ← IO.FS.readFile "lakefile.toml"
  let cleaned := stripTomlComments raw
  let lines := cleaned.splitOn "\n"
  let mut libs : Array (Name × Array Name) := #[]
  let mut inLeanLib := false
  let mut curName : Option String := none
  let mut curRoots : Option (Array String) := none
  let mut collectingRoots := false
  let mut rootsBuf := ""
  let mut rootsBal : Int := 0

  let flush (inLib : Bool) (cName : Option String) (cRoots : Option (Array String))
      (acc : Array (Name × Array Name)) : Array (Name × Array Name) :=
    if !inLib then acc
    else
      match cName with
      | none => acc
      | some nStr =>
        let libName := parseModuleName nStr
        let roots := match cRoots with
          | some rs => if rs.isEmpty then #[libName] else rs.map parseModuleName
          | none => #[libName]
        acc.push (libName, roots)

  for line in lines do
    let s := line.trimAscii.toString
    if collectingRoots then
      rootsBuf := rootsBuf ++ " " ++ s
      rootsBal := rootsBal + bracketBalance s
      if rootsBal <= 0 then
        curRoots := some (extractQuotedStrings rootsBuf)
        collectingRoots := false
        rootsBuf := ""
        rootsBal := 0
      continue
    if s.isEmpty then
      continue
    if s.startsWith "[[" && s.endsWith "]]" then
      libs := flush inLeanLib curName curRoots libs
      let sec := ((s.drop 2).dropEnd 2).trimAscii.toString
      inLeanLib := sec == "lean_lib"
      curName := none
      curRoots := none
      continue
    if s.startsWith "[" && s.endsWith "]" then
      libs := flush inLeanLib curName curRoots libs
      inLeanLib := false
      curName := none
      curRoots := none
      continue
    if !inLeanLib then
      continue
    match s.splitOn "=" with
    | lhs :: rhsParts =>
      if rhsParts.isEmpty then
        continue
      let key := stripSurroundingQuotes lhs
      let val := ("=".intercalate rhsParts).trimAscii.toString
      if key == "name" then
        let qs := extractQuotedStrings val
        if h : 0 < qs.size then
          curName := some qs[0]
      else if key == "roots" then
        let bal := bracketBalance val
        if bal <= 0 then
          curRoots := some (extractQuotedStrings val)
        else
          collectingRoots := true
          rootsBuf := val
          rootsBal := bal
    | [] => continue

  if collectingRoots then
    curRoots := some (extractQuotedStrings rootsBuf)
  libs := flush inLeanLib curName curRoots libs
  return libs

/-- True for compiler-generated recursors/matchers that do not correspond to user declarations. -/
def isCompilerAux (env : Environment) (n : Name) : Bool :=
  isRecCore env n || Lean.isAuxRecursor env n || isNoConfusion env n || Lean.Meta.isMatcherCore env n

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

partial def collectDirModules (dir : System.FilePath) (modPref : Name) : IO (Array Name) := do
  if !(← dir.pathExists) then
    return #[]
  let entries ← dir.readDir
  let mut out : Array Name := #[]
  for entry in entries do
    let fn := entry.fileName
    if fn.startsWith "." then
      continue
    let p := entry.path
    if ← p.isDir then
      let sub ← collectDirModules p (.str modPref fn)
      out := out ++ sub
    else if p.extension == some "lean" then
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

def checkImportWalls (repoRoots : NameSet) (modNames : Array Name)
    (modData : Array ModuleData) : Array String := Id.run do
  let mut failures : Array String := #[]
  for i in [:modNames.size] do
    let modName := modNames[i]!
    let top := modName.getRoot
    if !repoRoots.contains top then
      continue
    if isCoreModule modName && (isTestMod modName || modName.components.contains `Examples) then
      failures := failures.push s!"[CORE LOCATION] move check or example `{modName}` outside Sonatina.Core"
    let imps := (modData[i]?.map (·.imports)).getD #[]
    for imp in imps do
      let m := imp.module
      let impRoot := m.getRoot
      if impRoot == `Init then
        continue
      if (top == `Sonatina || top == `Backend || top == `SonatinaExamples) &&
          [`EvmBridge, `Ethereum, `EquiVM, `Mathlib].contains impRoot then
        failures := failures.push s!"[IMPORT WALL] {modName}: only EvmBridge may connect the compiler to `{m}`"
        continue
      if top == `Sonatina && impRoot == `Backend then
        failures := failures.push s!"[IMPORT WALL] {modName}: target-independent code cannot import `{m}`"
        continue
      if isTestMod modName && isTestMod m && top != impRoot then
        failures := failures.push s!"[IMPORT WALL] {modName}: cannot import test/check `{m}` from another root"
        continue
      if isCoreModule modName && impRoot != `Prelude && !isCoreModule m then
        failures := failures.push s!"[IMPORT WALL] {modName}: Core may import Init/Prelude/Core only (got `{m}`)"
        continue
      if impRoot == `SonatinaExamples && top != impRoot && !isTestMod modName then
        failures := failures.push s!"[IMPORT WALL] {modName}: compiler libraries cannot depend on example `{m}`"
        continue
      if top == `Prelude && impRoot != `Prelude then
        failures := failures.push s!"[IMPORT WALL] {modName}: Prelude may import Init/Prelude only (got `{m}`)"
        continue
      if m == `Prelude.Axiom && modName != `PreludeTests.Axiom then
        failures := failures.push s!"[IMPORT WALL] {modName}: `import Prelude.Axiom` forbidden outside PreludeTests.Axiom"
        continue
      if m == `PreludeTests.Axiom then
        failures := failures.push s!"[IMPORT WALL] {modName}: `import PreludeTests.Axiom` forbidden"
        continue
      if !isTestMod modName && repoRoots.contains impRoot && isTestMod m then
        failures := failures.push s!"[IMPORT WALL] {modName}: non-test module cannot import test/check `{m}`"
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

private def libDiskPath (libName : Name) : System.FilePath :=
  System.FilePath.mk ("/".intercalate (libName.components.map toString))

def checkOrphansAndCoverage (libs : Array (Name × Array Name)) (repoRoots : NameSet)
    (modNames : Array Name) (modData : Array ModuleData) (loadedMods : NameSet) :
    IO (Array String) := do
  let mut failures : Array String := #[]
  let mut impGraph : Std.HashMap Name (Array Name) := {}
  let mut loadedRepoMods : Array Name := #[]
  for i in [:modNames.size] do
    let modName := modNames[i]!
    if repoRoots.contains modName.getRoot then
      loadedRepoMods := loadedRepoMods.push modName
      let imps := (modData[i]?.map (·.imports)).getD #[]
      impGraph := impGraph.insert modName (imps.map (·.module))

  for (libName, libRoots) in libs do
    let mut scanRoots : Array Name := #[libName]
    for r in libRoots do
      let rg := r.getRoot
      if !scanRoots.contains rg then
        scanRoots := scanRoots.push rg
    let mut diskMods : Array Name := #[]
    for sr in scanRoots do
      let libFile := System.FilePath.mk (s!"{libDiskPath sr}.lean")
      let libDir := libDiskPath sr
      if ← libFile.pathExists then
        if !diskMods.contains sr then
          diskMods := diskMods.push sr
      let subMods ← collectDirModules libDir sr
      for m in subMods do
        if !diskMods.contains m then
          diskMods := diskMods.push m

    if libName.toString.endsWith "Tests" then
      if loadedRepoMods.any (·.getRoot == libName.getRoot) then
        for m in diskMods do
          if !loadedMods.contains m then
            failures := failures.push s!"[ORPHAN TEST] `{m}` on disk is not loaded (missing from lakefile roots?)"
    else
      if libRoots.any loadedMods.contains then
        let reachable := reachableNames impGraph libRoots
        for m in diskMods do
          if !isPreludeOptIn m && !reachable.contains m then
            failures := failures.push s!"[ORPHAN MODULE] `{m}` on disk is not reachable from `{libRoots.toList}`"
        let rootNames := libRoots.map (·.getRoot)
        let libChecks := loadedRepoMods.filter fun m =>
          isTestMod m && (m.getRoot == libName.getRoot || rootNames.contains m.getRoot || m.getRoot.toString == s!"{libName.getRoot}Tests")
        if !libChecks.isEmpty then
          let covered := reachableNames impGraph libChecks
          for m in diskMods do
            if !isPreludeOptIn m && !isTestMod m && !libRoots.contains m && !covered.contains m then
              failures := failures.push s!"[NO CHECK COVERAGE] `{m}` is not imported by any test/check module for `{libName}`"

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

private def buildModuleDeclIndex (env : Environment) (modNames : Array Name) :
    CoreM (Std.HashMap Name (Array (List String))) := do
  let mut idx : Std.HashMap Name (Array (List String)) := {}
  for (name, cinfo) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? name | continue
    let some modName := modNames[modIdx.toNat]? | continue
    if isCompilerAux env name then
      continue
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

def checkDocSymbols (env : Environment) (modNames : Array Name) (loadedMods : NameSet) :
    CoreM (Array String × Nat) := do
  let mut failures : Array String := #[]
  let mut checkedSyms : Nat := 0
  let mdFiles ← match ← (trackedMarkdownFiles : IO _) with
    | .ok fs => pure fs
    | .error err =>
        return (#[s!"[DOC SYMBOL] {err}"], 0)
  let declIndex ← buildModuleDeclIndex env modNames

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
        if !validIdent || !modDecls.any (isSuffixOf symParts ·) then
          failures := failures.push
            s!"[DOC SYMBOL] {mdFile}:{lineno}: `{sym}` not found in compiled module `{targetMod}` ({relPath})"
  return (failures, checkedSyms)

def inspectAll (env : Environment) (libs : Array (Name × Array Name)) :
    MetaM (Array String × Nat × Nat) := do
  let mut repoRoots : NameSet := {}
  for (libName, roots) in libs do
    repoRoots := repoRoots.insert libName.getRoot
    for r in roots do
      repoRoots := repoRoots.insert r.getRoot

  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let csimpThms := (Lean.Compiler.CSimp.ext.getState env).thmNames
  let decls : Array (Name × Name × ConstantInfo) :=
    env.constants.fold (init := #[]) fun acc name cinfo =>
      match env.getModuleIdxFor? name with
      | none => acc
      | some modIdx =>
          match modNames[modIdx.toNat]? with
          | none => acc
          | some modName =>
              if repoRoots.contains modName.getRoot then
                acc.push (name, modName, cinfo)
              else
                acc

  let mut failures : Array String := checkImportWalls repoRoots modNames modData
  let mut checkedCount : Nat := 0
  let mut memoState : AxState := {}

  let mut loadedMods : NameSet := {}
  for m in modNames do
    loadedMods := loadedMods.insert m

  if libs.all (fun (_, roots) => roots.all loadedMods.contains) then
    failures := failures ++ checkCoreClients modNames decls

  let orphanFailures ←
    (checkOrphansAndCoverage libs repoRoots modNames modData loadedMods : IO (Array String))
  failures := failures ++ orphanFailures

  let (docFailures, docSymCount) ← checkDocSymbols env modNames loadedMods
  failures := failures ++ docFailures

  let mut candidates : Array (String × String × Name × Name) := #[]
  for (declName, modName, cinfo) in decls do
    if isCompilerAux env declName then
      continue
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
    checkedCount := checkedCount + 1

    if let .axiomInfo _ := cinfo then
      failures := failures.push s!"[AXIOM DECL] {modName}: {declName}"

    if let some impl := Lean.Compiler.getImplementedBy? env declName then
      failures := failures.push s!"[IMPLEMENTED_BY] {modName}: {declName} -> {impl}"

    if Lean.isExtern env declName then
      failures := failures.push s!"[EXTERN] {modName}: {declName}"

    if csimpThms.contains declName then
      failures := failures.push s!"[CSIMP] {modName}: {declName}"

    if cinfo.isUnsafe then
      failures := failures.push s!"[UNSAFE] {modName}: {declName}"

    if let .opaqueInfo _ := cinfo then
      failures := failures.push s!"[OPAQUE] {modName}: {declName}"

    if top != `EvmBridge && Lean.isNoncomputable env declName then
      failures := failures.push s!"[NONCOMPUTABLE IN {top}] {modName}: {declName}"

    if isCompilerAux env declName then
      continue

    let ((axsSet, _), nextState) := (collectAxiomsMemo env declName).run memoState
    memoState := nextState
    if axsSet.isEmpty then
      continue
    let axs := axsSet.foldl (init := #[]) fun arr a => arr.push a

    for ax in axs do
      if forbiddenEverywhere.contains ax then
        failures := failures.push s!"[FORBIDDEN AXIOM] {modName}: {declName} uses {ax}"

    if top == `Prelude || top == `PreludeTests then
      if modName == `Prelude.Axiom || modName == `PreludeTests.Axiom then
        for ax in axs do
          if ax != ``Quot.sound then
            failures := failures.push s!"[PRELUDE AXIOM CEILING] {modName}: {declName} uses {ax}"
      else
        for ax in axs do
          failures := failures.push s!"[PRELUDE AXIOM] {modName}: {declName} uses {ax}"
    else
      let isPropLike ← isPropOrPredicate cinfo.type
      if top != `EvmBridge then
        if !isPropLike then
          let nonForbidden := axs.filter fun ax => !forbiddenEverywhere.contains ax
          for ax in nonForbidden do
            failures := failures.push s!"[EXEC AXIOM] {modName}: {declName} uses {ax}"
        else
          for ax in axs do
            if !forbiddenEverywhere.contains ax && ax != ``propext && ax != ``Quot.sound then
              failures := failures.push s!"[PROP AXIOM IN {top}] {modName}: {declName} uses {ax}"
      else
        if !isPropLike && !Lean.isNoncomputable env declName then
          let nonForbidden := axs.filter fun ax => !forbiddenEverywhere.contains ax
          for ax in nonForbidden do
            failures := failures.push s!"[EXEC AXIOM IN EvmBridge] {modName}: {declName} uses {ax}"
        else
          for ax in axs do
            if !forbiddenEverywhere.contains ax &&
               ax != ``propext && ax != ``Classical.choice && ax != ``Quot.sound then
              failures := failures.push s!"[AXIOM CEILING IN EvmBridge] {modName}: {declName} uses {ax}"

  return (failures, checkedCount, docSymCount)

def parseCliArgs (args : List String) : Except String (Array String) :=
  go args #[]
where
  go : List String → Array String → Except String (Array String)
    | [], roots => .ok roots
    | "--root" :: [], _ => .error "missing module name after `--root`"
    | "--root" :: modStr :: rest, roots =>
        if modStr.startsWith "-" then
          .error s!"expected module name after `--root`, got flag `{modStr}`"
        else
          go rest (roots.push modStr)
    | unknown :: _, _ => .error s!"unknown flag `{unknown}`"

def runCheckAxioms (cliRoots : Array String := #[]) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let libs ← parseLakefileLibs
  if libs.isEmpty then
    IO.eprintln "check_axioms error: no `[[lean_lib]]` entries found in lakefile.toml"
    return 1

  let mut roots : Array Import := #[]
  let mut seen : NameSet := {}
  if cliRoots.isEmpty then
    for (_, libRoots) in libs do
      for r in libRoots do
        if !seen.contains r then
          roots := roots.push { module := r }
          seen := seen.insert r
  else
    for modStr in cliRoots do
      let m := parseModuleName modStr
      if m != .anonymous && !seen.contains m then
        roots := roots.push { module := m }
        seen := seen.insert m

  if seen.contains `Prelude then
    for (relPath, modName) in [("Prelude/Axiom.lean", `Prelude.Axiom)] do
      if (← System.FilePath.mk relPath |>.pathExists) && !seen.contains modName then
        roots := roots.push { module := modName }
        seen := seen.insert modName

  let env ← importModules roots {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := { fileName := "scripts/check_axioms.lean", fileMap := default }
  let st : Core.State := { env := env }
  let ((failures, checkedCount, docSymCount), _) ←
    Core.CoreM.toIO (Meta.MetaM.run' (inspectAll env libs)) ctx st

  if failures.isEmpty then
    IO.println s!"check_axioms: PASS ({checkedCount} repo declarations, {docSymCount} doc symbol links, import walls, and coverage verified)."
    return 0
  else
    for f in failures do
      IO.eprintln s!"FAIL: {f}"
    IO.eprintln s!"check_axioms: FAILED ({failures.size} violations across {checkedCount} declarations and {docSymCount} doc symbol links)."
    return 1

def main (args : List String) : IO UInt32 := do
  match parseCliArgs args with
  | .error msg =>
      IO.eprintln s!"check_axioms error: {msg}"
      IO.eprintln "Usage: lake env lean --run scripts/check_axioms.lean [--root MOD ...]"
      return 1
  | .ok cliRoots =>
      runCheckAxioms cliRoots
