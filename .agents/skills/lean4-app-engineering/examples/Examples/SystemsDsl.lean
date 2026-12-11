module

public import Std.Internal.Parsec.String
meta import Std.Internal.Parsec.String
public meta import Lean

public section

namespace Examples.SystemsDsl

/-! ## 1. Structured Parsing with `Std.Internal.Parsec.String` -/

open Std.Internal.Parsec
open Std.Internal.Parsec.String

private def identChar : Parser Char :=
  satisfy fun c => c.isAlphanum || c == '_' || c == '-'

private def identStr : Parser String := many1Chars identChar

/-- Parses a single `key=value` setting with optional whitespace. -/
def parseSetting : Parser (String × String) := do
  ws
  let k ← identStr
  ws
  skipChar '='
  ws
  let v ← many1Chars (satisfy fun c => c != '\n' && c != ';')
  return (k, v.trimAscii.copy)

#guard
  match parseSetting.run "  timeout_ms = 2500 " with
  | .ok ("timeout_ms", "2500") => true
  | _ => false

#guard
  match parseSetting.run "missing_equals" with
  | .error _ => true
  | .ok _ => false

/-! ## 2. Proof-Carrying UTF-8 Scanner (Zero Unchecked Byte Indexing) -/

/-- Counts whitespace-delimited words without allocating `List Char` or unchecked byte offsets. -/
def countWords (s : String) : Nat := Id.run do
  let mut pos := s.startPos
  let mut inWord := false
  let mut count := 0
  while h : pos ≠ s.endPos do
    let c := pos.get h
    if c.isWhitespace then
      inWord := false
    else if !inWord then
      inWord := true
      count := count + 1
    pos := pos.next h
  return count

#guard countWords "  lean4   dependent  types\t🚀  " == 4
#guard countWords "   " == 0

/-! ## 3. Compile-Time Validated Domain DSL (`meta` Elaborator under `module`) -/

/-- A parsed, non-empty URL route segment (literal or `:param`). -/
inductive RouteSegment where
  | literal (text : String)
  | param (name : String)
deriving DecidableEq, Repr

/-- Validated route pattern whose segments are parsed and checked at compile time. -/
structure RoutePattern where
  segments : Array RouteSegment
deriving DecidableEq, Repr

/-- Compile-time syntax for checked route literals: `route! "/users/:id/posts"`. -/
syntax:max "route! " str : term

section MetaElab
open Lean Elab Term

private meta def parseRouteMeta (stx : Syntax) (raw : String) : TermElabM (Array (TSyntax `term)) := do
  if !raw.startsWith "/" then
    throwErrorAt stx "route must start with '/'"
  if raw == "/" then
    return #[]
  let parts := (raw.drop 1).split '/' |>.toArray
  let mut segTerms : Array (TSyntax `term) := #[]
  for part in parts do
    if part.isEmpty then
      throwErrorAt stx "route contains an empty segment ('//')"
    else if part.startsWith ":" then
      let pname := (part.drop 1).copy
      if pname.isEmpty then
        throwErrorAt stx "route parameter ':' must have a name"
      segTerms := segTerms.push (← `(RouteSegment.param $(quote pname)))
    else
      segTerms := segTerms.push (← `(RouteSegment.literal $(quote part.copy)))
  return segTerms

/--
Elaborator runs purely at compile time (`meta`) and never links into runtime executables.
Invalid routes become immediate compile errors pointing at the literal token.
-/
@[term_elab «termRoute!_»]
meta def elabRouteLit : TermElab := fun stx _expectedType? => do
  match stx with
  | `(route! $s:str) =>
    let segs ← parseRouteMeta s s.getString
    elabTerm (← `(RoutePattern.mk #[$segs,*])) (some (mkConst ``RoutePattern))
  | _ => throwUnsupportedSyntax

end MetaElab

def rootRoute : RoutePattern := route! "/"
def userPostsRoute : RoutePattern := route! "/users/:id/posts"

#guard rootRoute.segments == #[]
#guard userPostsRoute.segments == #[.literal "users", .param "id", .literal "posts"]

/-! ## 4. Idiomatic Safe Opaque Handle Pattern for C FFI (Lean ≥ 4.26 ABI) -/

/--
In a real FFI module backed by C (`lean_register_external_class` + `lean_alloc_external`),
hide the external pointer behind a `NonemptyType` opaque type and pass handles as `@&` (borrowed).
On Lean ≥ 4.26, `IO`/`BaseIO` C functions take NO trailing `world` arg, and `BaseIO` returns
raw `α` (not `lean_io_result_mk_ok`):

```lean
private opaque NativePoolPointed : NonemptyType
def NativePool : Type := NativePoolPointed.type
instance : Nonempty NativePool := NativePoolPointed.property

@[extern "mylib_pool_new"]      -- C: LEAN_EXPORT lean_obj_res mylib_pool_new(uint32_t threads)
opaque NativePool.new (threads : UInt32) : IO NativePool

@[extern "mylib_pool_close"]    -- C: LEAN_EXPORT lean_obj_res mylib_pool_close(b_lean_obj_arg pool)
opaque NativePool.close (pool : @& NativePool) : BaseIO Unit
```
-/
private opaque NativeHandlePointed : NonemptyType
def NativeHandle : Type := NativeHandlePointed.type
instance : Nonempty NativeHandle := NativeHandlePointed.property

end Examples.SystemsDsl
