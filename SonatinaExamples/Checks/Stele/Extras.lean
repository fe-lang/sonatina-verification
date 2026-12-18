import SonatinaExamples.Stele.Link
import Frontend.Stele

/-! # Executable Cancun feature combinations
The transient mapping uses a two-word hash distinct from the persistent
storage namespace. The values in the table cover both signed operands and
the shift-operand ordering of the scalar frontend. -/

set_option autoImplicit false
namespace SonatinaExamples.Checks.SteleExtras
open Sonatina SonatinaExamples.Stele _root_.Frontend.Stele

private def bin (op : _root_.Frontend.Stele.Arithmetic) (x y : Nat) : Expr :=
  .extra (.binary op) (.cons (.intLit x) (.cons (.intLit y) .nil))

private def wrap (op : BinaryOp) (x y : Nat) : Expr :=
  .extra (.wrapping op) (.cons (.intLit x) (.cons (.intLit y) .nil))

private def address (f : Field) : Expr :=
  .extra (.cast .uint256) (.cons (.extra (.env f) .nil) .nil)

private def probes : List (Expr × Nat) := [
  (address .this, 17), (address .origin, 18), (address .coinbase, 19),
  (.extra (.env .gasprice) .nil, 7), (.extra (.env .gaslimit) .nil, 8),
  (.extra (.env .number) .nil, 9), (.extra (.env .prevrandao) .nil, 10),
  (.extra (.env .basefee) .nil, 11),
  (.extra (.env .chainid) .nil, 1234),
  (.extra (.env .selfbalance) .nil, 98),
  (.extra (.env .timestamp) .nil, 5),
  (.extra .bitNot (.cons (.intLit 0) .nil), wordMod - 1),
  (bin .bitAnd 43 240, 32), (bin .bitOr 43 240, 251), (bin .bitXor 43 240, 219),
  (bin .shl 3 5, 96), (bin .shr 33 5, 1), (bin .sar (wordMod-8) 2, wordMod-2),
  (bin .sdiv (wordMod-10) 3, wordMod-3), (bin .srem (wordMod-10) 3, wordMod-1),
  (bin .exp 3 8, 6561),
  (.extra (.cast .uint256) (.cons
    (.extra (.cast .address) (.cons (.intLit (2^160+9)) .nil)) .nil), 9),
  (wrap .add (wordMod-1) 2, 1), (wrap .sub 0 2, wordMod-2), (wrap .mul (2^255) 2, 0) ]

private def temp : StorageDecl := ⟨⟨"scratch",.uint256⟩,9,[.address,.uint256],.full⟩
private def indices : Keys := .cons (.env .caller) (.cons (.intLit 3) .nil)

private def sample (x : Expr) : ExtendedDecl :=
  { name := "Probe"
    transient := [temp]
    transitions := [
      { name := "run", selector := 7, params := [], returnType := some .uint256
        body := [.tstore temp.name indices x, .return [.extra (.transient temp.name) indices]] },
      { name := "read", selector := 8, params := [], returnType := some .uint256
        body := [.return [.extra (.transient temp.name) indices]] }]
    receive := some ⟨"receive",[],none,[.return []]⟩
    fallback := some ⟨"fallback",[],none,[.require (.boolLit false)]⟩ }

private def run (code : List Opcode) (bytes : Bytes) : Option (Option Bytes) := do
  let cd : CallData := {
    caller := 17, callvalue := 0, bytes, chainid := 1234,
    address := 17, origin := 18, coinbase := 19,
    gasprice := 7, gaslimit := 8, number := 9, prevrandao := 10, basefee := 11,
    timestamp := 5, selfbalance := 98, hash := fun xs => readBE 32 xs + readBE 32 (xs.drop 32) }
  let w := { World.entry (fun _ => 1000) with transient := fun k => k }
  let (_,res) ← Machine.run cd code code.length ⟨0,[],w⟩
  match res with
  | .returned data st _ _ _ => if st 29 = 1000 then some (some data) else none
  | .reverted _ => some none

set_option backward.match.sparseCases false in
private def code (x : Expr) : Option (List Opcode) := do
  let ⟨_, .keep (.keep .nil), d⟩ ← (elaborateExtended (sample x)).toOption | none
  ((compilerFor (Δ := _root_.Frontend.Stele.ABIExits) abiReturns).target.emit d).toOption

def sweep : Bool :=
  match code (.intLit 5) with
  | none => false
  | some c =>
    run c [] == some (some []) && run c [1] == some none && run c (beBytes 4 9) == some none &&
    run c (beBytes 4 8) == some (some (beBytes 32 (3 + (17 + 9)))) &&
    ((code (bin .sdiv 7 0)).bind (run · (beBytes 4 7))) == some none &&
    probes.all fun (x,n) => ((code x).bind (run · (beBytes 4 7))) == some (some (beBytes 32 n))

end SonatinaExamples.Checks.SteleExtras
