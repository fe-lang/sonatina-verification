import SonatinaExamples.Stele.Constructor
import SonatinaExamples.Stele
import SonatinaExamples.Checks.Stele.Extras

/-! # Scalar runtime acceptance checks

The symbolic theorems quantify over calldata and the entry world. The
executable sweep also observes the emitted layout, gas and ABI bytes at
the boundary inputs, without encoding long traces in the kernel. -/

set_option autoImplicit false
namespace SonatinaExamples.Checks.Stele
open Sonatina SonatinaExamples.Stele

theorem overflow (cd : CallData) (w : World) (h : cd.size < wordMod)
    (over : wordMod ≤ 2 * cd.word 4 + 1) :
    ∃ g, Machine.EndsIn cd Reuse.artifact.val.code (Reuse.allowed cd) ⟨0,[],w⟩ g
      (.reverted []) := by
  have stop : Reuse.answer cd w = .reverted [] :=
    if_neg fun ok => Nat.not_lt_of_ge over ok.2.2
  rw [← stop]
  exact Reuse.runABI cd w h

set_option backward.match.sparseCases false in
/-- One multiply, one dynamic return and one store in the combined runtime. -/
private def shared : List Opcode → Bool
  | code =>
    code.countP (fun op => match op with | .plain .mul => true | _ => false) == 1 &&
    code.countP (fun op => match op with | .sstore => true | _ => false) == 1 &&
    (code.zip code.tail).countP (fun ops => match ops with
      | (.swap i,.jump) => i.val == 0
      | _ => false) == 1

private def sample (code : List Opcode) (bytes : Bytes) (gas : Nat)
    (expected : Option Bytes) (slot := 100) (value := 0) : Bool :=
  match Machine.run (CallData.basic 23 value bytes fun _ => 0) code 20000
      ⟨0,[],World.entry (fun i => 100+i)⟩ with
  | none => false
  | some (g,.returned data st logs _ _) =>
    g == gas && some data == expected && st 0 == slot && st 1 == 101 && logs.isEmpty
  | some (g,.reverted data) => g == gas && expected.isNone && data.isEmpty

set_option backward.match.sparseCases false in
/-- A successful void method must be distinguishable from returning a zero
word even when no internal call is present. -/
private def mixed : Bool := Id.run do
  let decl : _root_.Frontend.Stele.ContractDecl := {
    name := "VoidAndZero"
    transitions := [
      {name := "noop", selector := 1, params := [], returnType := none, body := [.return []]},
      {name := "zero", selector := 2, params := [], returnType := some .uint256,
       body := [.return [.intLit 0]]}] }
  let .ok ⟨_, .keep (.keep .nil), term⟩ := _root_.Frontend.Stele.elaborateABI decl | return false
  let .ok code := (compilerFor (Δ := _root_.Frontend.Stele.ABIExits) abiReturns).target.emit term | return false
  let result := fun sel =>
    match Machine.run (CallData.basic 0 0 (beBytes 4 sel) fun _ => 0) code code.length ⟨0,[],World.entry (fun _ => 0)⟩ with
    | some (_,.returned data _ _ _ _) => some data
    | _ => none
  return code.countP (fun op => match op with | .stop => true | _ => false) == 1 &&
    code.countP (fun op => match op with | .ret => true | _ => false) == 1 &&
    result 1 == some [] && result 2 == some (beBytes 32 0)

private def publisherEntry : Option (Nat × List Nat × Option Nat × Option Nat) := do
  let d ← (_root_.Frontend.Stele.Constructor.elaborate ⟨[],[],[],{}⟩ []).toOption
  let b ← (Constructor.body d).toOption
  let x := b.main.block
  return (x.body.byteSize,x.support,x.falls,x.gas)

/-- The empty constructor falls directly into the sole publisher at height
zero. Its open body needs neither a label import nor a terminal instruction. -/
theorem emptyConstructor : publisherEntry = some (0,[],some 0,some 0) := by decide +kernel

open _root_.Frontend.Stele in
private def methods (unused : Bool) : ContractDecl :=
  let arg : Param := ⟨"x",.uint256⟩
  let scalar := fun name e => FunctionDecl.mk name [arg] (some .uint256) [.return [e]]
  let add := scalar "inc" (.binary .add (.var "x") (.intLit 1))
  let twice := scalar "twice" (.binary .mul (.var "x") (.intLit 2))
  let ignored := scalar "unused" (.intLit 0xdead)
  { name := "MultiEntry"
    functions := if unused then [add,ignored,twice] else [add,twice]
    transitions := [
      { name := "choose", selector := 1, params := [arg], returnType := some .uint256
        body := [.ite (.binary .lt (.var "x") (.intLit 3))
          [.internalCall "inc" [.var "x"] "r",.return [.var "r"]]
          [.internalCall "twice" [.var "x"] "r",.return [.var "r"]]] },
      { name := "check", selector := 2, params := [arg], returnType := none
        body := [.internalCall "twice" [.var "x"] "y",
                 .internalCall "inc" [.var "y"] "z",
                 .require (.binary .eq (.var "z") (.intLit 9)),.return []] }] }

open _root_.Frontend.Stele in
set_option backward.match.sparseCases false in
private def linked (unused : Bool) : Option (List Opcode) := do
  let c ← (prepareContract (methods unused)).toOption
  guard (c.procedures.length == if unused then 3 else 2)
  let ⟨_, .keep (.keep .nil), d⟩ ← (elaborateExtended c).toOption | none
  ((compilerFor (Δ := _root_.Frontend.Stele.ABIExits) abiReturns c.procedures (fixed := true)).target.emit d).toOption

set_option backward.match.sparseCases false in
/-- Index 1 is dead, so inserting a routine between two live entries does
not change the emitted bytes. Both branches and the sequence call the
same two bodies. The second method checks their composition at runtime. -/
def multiEntry : Bool := Id.run do
  let some code := linked true | return false
  let some live := linked false | return false
  let run := fun sel x =>
    let cd := CallData.basic 0 0 (beBytes 4 sel ++ beBytes 32 x) fun _ => 0
    match Machine.run cd code 512 ⟨0,[],World.entry (fun _ => 0)⟩ with
    | some (_,.returned data _ _ _ _) => some (some data)
    | some (_,.reverted []) => some none
    | _ => none
  return encode code == encode live &&
    code.countP (fun op => match op with | .plain .mul => true | _ => false) == 1 &&
    code.countP (fun op => match op with | .plain .add => true | _ => false) == 1 &&
    run 1 2 == some (some (beBytes 32 3)) && run 1 4 == some (some (beBytes 32 8)) &&
    run 2 4 == some (some []) && run 2 5 == some none

/-- One kernel reduction checks link-time thinning and all four executions. -/
theorem multiEntryChecked : multiEntry = true := by decide +kernel

def sweep : Bool :=
  let t := Truth.artifact.val
  let p := Pow.artifact.val
  let r := Reuse.artifact.val
  let sel := beBytes 4 0x9e9f51d2
  let pow := beBytes 4 0x442b7ffb
  let f := beBytes 4 Reuse.fId
  let g := beBytes 4 Reuse.gId
  let word := beBytes 32
  let out := fun n => some (word n)
  SteleExtras.sweep && mixed && multiEntry && (encode t.code).length == 85 && t.metrics.peak == 3 && t.metrics.gas == some 103 &&
  (encode p.code).length == 206 && p.metrics.peak == 5 &&
  (encode r.code).length == 353 && r.metrics.peak == 5 && shared r.code &&
  sample t.code sel 103 (out 1) && sample t.code sel 90 none (value := 1) &&
  sample t.code (sel ++ [0]) 103 (out 1) && sample t.code (beBytes 4 123) 66 none &&
  [0,1,5,10,255].all (fun n => sample p.code (pow ++ word n) (254 + 85*n) (out (2^n))) &&
  sample p.code (pow ++ word 256) 166 none &&
  sample p.code (pow ++ word 2) 143 none (value := 1) &&
  sample p.code pow 92 none && sample p.code (beBytes 4 123 ++ word 2) 68 none &&
  [7,2^255 - 1].all (fun v =>
    sample r.code (f ++ word v) 223 (out (2*v+1)) &&
    sample r.code (g ++ word v) 22367 (some []) (2*v+1)) &&
  sample r.code (f ++ word (2^255)) 183 none && sample r.code (g ++ word (2^255)) 238 none &&
  sample r.code (g ++ word 7) 173 none (value := 1) &&
  sample r.code f 91 none && sample r.code (beBytes 4 123 ++ word 7) 98 none &&
  sample p.code (pow ++ word 5 ++ [99]) 679 (out 32) &&
  sample r.code (g ++ word 7 ++ [0]) 22367 (some []) 15 &&
  sample t.code [0,0,0] 29 none && [p.code,r.code].all (fun code => sample code [0,0,0] 31 none)

end SonatinaExamples.Checks.Stele
