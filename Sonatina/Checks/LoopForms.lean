import Sonatina.LoopForms

/-!
# Checks of the loop forms

On a signature with a test `pos`, a decrement `dec`, an operation `inv` and a subtraction
`step` that stops below zero:

1. the regions after the three motions of `Sonatina.LoopForms`;
2. the seven realizations of Lawrence, "Optimizing compilation with the Value State Dependence
   Graph", University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4: the boxes of
   each diagram, its result, the number of boxes that a run takes, and the number of runs of
   the operation that the motion moves;
3. the unfolding of one loop of a region with two loops, of the two loops with two forms, and
   of the inner loop and of the outer loop of a nest: the boxes of each diagram and the boxes
   that a run takes;
4. `Region.realize_rel` for the two motions with a condition, on each run of the two regions;
5. axiom audit of the executable definitions of `Sonatina.Sequential`, `Sonatina.Control`,
   `Sonatina.Lowering`, `Sonatina.Sharing`, `Sonatina.Motion`, and `Sonatina.LoopForms`.
-/

set_option autoImplicit false

namespace Sonatina.Checks.LoopForms

open Sonatina.Region

/-! ### The signature -/

inductive Op where
  | dec
  | pos
  | inv
  | step
  deriving DecidableEq, Repr

def sig : Signature Unit Unit where
  Op := Op
  inVals
    | .dec => [()]
    | .pos => [()]
    | .inv => [()]
    | .step => [(), ()]
  outVals _ := [()]
  effects _ := []

instance : DecidableEq sig.Op := inferInstanceAs (DecidableEq Op)

abbrev Val (_ : Unit) := Nat
abbrev Part (_ : Unit) := Unit

def mk (n : Nat) : Tagged Val := ⟨(), n⟩

/-- The number of a list of one value. -/
def arg1 : List (Tagged Val) → Option Nat
  | [] => none
  | x :: rest =>
      match rest with
      | [] => some x.2
      | _ :: _ => none

/-- The numbers of a list of two values. -/
def arg2 : List (Tagged Val) → Option (Nat × Nat)
  | [] => none
  | x :: rest =>
      match rest with
      | [] => none
      | y :: rest' =>
          match rest' with
          | [] => some (x.2, y.2)
          | _ :: _ => none

/-- `dec n = n - 1`, `pos n` is the flag of `0 < n`, `inv n = n + 1`, and `step n c = n - c`,
which stops the run when `n < c`. -/
def opSem : OpSem sig Val Part where
  eval o args _ :=
    match o with
    | .dec => (arg1 args).map fun n => ([mk (n - 1)], [])
    | .pos => (arg1 args).map fun n => ([mk (if 0 < n then 1 else 0)], [])
    | .inv => (arg1 args).map fun n => ([mk (n + 1)], [])
    | .step => (arg2 args).bind fun p => if p.2 ≤ p.1 then some ([mk (p.1 - p.2)], []) else none
  stopsOn o args _ :=
    match o with
    | .dec => false
    | .pos => false
    | .inv => false
    | .step =>
        match arg2 args with
        | some p => decide (p.1 < p.2)
        | none => false

def asBool : Tagged Val → Option Bool := fun v => some (v.2 != 0)

theorem eval_some {o : Op} {args : List (Tagged Val)} {fp : Footprint Part}
    {outs : List (Tagged Val)} {fp' : Footprint Part}
    (h : opSem.eval o args fp = some (outs, fp')) : fp' = [] ∧ ∃ n, outs = [mk n] := by
  cases o with
  | dec =>
    have h' : (arg1 args).map (fun n => ([mk (n - 1)], ([] : Footprint Part))) =
        some (outs, fp') := h
    cases ha : arg1 args with
    | none => rw [ha] at h'; cases h'
    | some n =>
      rw [ha] at h'
      injection h' with h'
      injection h' with h₁ h₂
      exact ⟨h₂.symm, _, h₁.symm⟩
  | pos =>
    have h' : (arg1 args).map (fun n => ([mk (if 0 < n then 1 else 0)], ([] : Footprint Part))) =
        some (outs, fp') := h
    cases ha : arg1 args with
    | none => rw [ha] at h'; cases h'
    | some n =>
      rw [ha] at h'
      injection h' with h'
      injection h' with h₁ h₂
      exact ⟨h₂.symm, _, h₁.symm⟩
  | inv =>
    have h' : (arg1 args).map (fun n => ([mk (n + 1)], ([] : Footprint Part))) =
        some (outs, fp') := h
    cases ha : arg1 args with
    | none => rw [ha] at h'; cases h'
    | some n =>
      rw [ha] at h'
      injection h' with h'
      injection h' with h₁ h₂
      exact ⟨h₂.symm, _, h₁.symm⟩
  | step =>
    have h' : (arg2 args).bind (fun p =>
        if p.2 ≤ p.1 then some ([mk (p.1 - p.2)], ([] : Footprint Part)) else none) =
        some (outs, fp') := h
    cases ha : arg2 args with
    | none => rw [ha] at h'; cases h'
    | some p =>
      rw [ha] at h'
      have h'' : (if p.2 ≤ p.1 then some ([mk (p.1 - p.2)], ([] : Footprint Part)) else none) =
          some (outs, fp') := h'
      by_cases hp : p.2 ≤ p.1
      · rw [if_pos hp] at h''
        injection h'' with h''
        injection h'' with h₁ h₂
        exact ⟨h₂.symm, _, h₁.symm⟩
      · rw [if_neg hp] at h''
        cases h''

theorem opSem_lawful : opSem.Lawful where
  out_typed o args fp outs fp' _ he := by
    obtain ⟨_, n, rfl⟩ := eval_some he
    exact ⟨rfl, trivial⟩
  footprint_sub o args fp outs fp' he p hp := by
    obtain ⟨rfl, _⟩ := eval_some he
    cases hp
  footprint_nodup o args fp outs fp' he := by
    obtain ⟨rfl, _⟩ := eval_some he
    exact List.nodup_nil
  footprint_complete o args fp outs fp' _ e heff := by
    cases heff

theorem opSem_outArity : opSem.OutArity := by
  intro o args fp outs fp' he
  obtain ⟨_, n, rfl⟩ := eval_some he
  rfl

/-- `while (pos x) { x := dec x }`. -/
def while1 : Region sig := whileLoop1Region (S := sig) () Op.pos Op.dec

/-- `while (pos x) { x := step x (inv k) }`. -/
def whileInv : Region sig := whileLoopInvRegion (S := sig) () Op.pos Op.inv Op.step

/-! ### 1. The regions after the motions -/

/-- The loop body of `whileInv` without `inv`: its result is the last loop value. -/
def stepBody : Region sig :=
  .mk [(), (), ()] [] [.op Op.step [.arg 0, .arg 2] [], .op Op.pos [.res 0 0] []]
    [.res 1 0, .res 0 0, .arg 1, .arg 2] []

/-- `peelGuarded`: `if (pos x) { c := inv k; do { x := step x c } while (pos x) }`. -/
example : (Motion.peelGuarded 1).apply whileInv =
    .mk [(), ()] []
      [.op Op.pos [.arg 0] [],
       .gamma (.res 0 0) [.arg 0, .arg 1] []
         [.mk [(), ()] []
            [.op Op.inv [.arg 1] [], .theta [.arg 0, .arg 1, .res 0 0] [] stepBody]
            [.res 1 0] [],
          whileLoopInvElse ()]]
      [.res 1 0] [] := rfl

/-- `hoisted`: `c := inv k; if (pos x) { do { x := step x c } while (pos x) }`. -/
example : (Motion.hoisted 0 1).apply whileInv =
    .mk [(), ()] []
      [.op Op.inv [.arg 1] [],
       .op Op.pos [.arg 0] [],
       .gamma (.res 1 0) [.arg 0, .arg 1, .res 0 0] []
         [.mk [(), (), ()] [] [.theta [.arg 0, .arg 1, .arg 2] [] stepBody] [.res 0 0] [],
          .mk [(), (), ()] [] [] [.arg 0] []]]
      [.res 2 0] [] := rfl

/-- `pipelined`: `y := dec x; if (pos x) { do { x := y; y := dec y } while (pos x) }`. -/
example : (Motion.pipelined 1).apply while1 =
    .mk [()] []
      [.op Op.pos [.arg 0] [],
       .op Op.dec [.arg 0] [],
       .gamma (.res 0 0) [.arg 0, .res 1 0] []
         [.mk [(), ()] []
            [.theta [.arg 0, .arg 1] []
               (.mk [(), ()] [] [.op Op.pos [.arg 1] [], .op Op.dec [.arg 1] []]
                 [.res 0 0, .arg 1, .res 1 0] [])]
            [.res 0 0] [],
          .mk [(), ()] [] [] [.arg 0] []]]
      [.res 2 0] [] := rfl

/-! ### 2. The seven realizations -/

/-- The operations of the boxes of a realization; `none` is a branch box. -/
def kinds (m : Motion) (c : Unfolding) (r : Region sig) : Option (List (Option Op)) :=
  (realize () 4 m c r).map fun w => w.boxes.map fun b =>
    match b.kind with
    | .op o => some o
    | .branch _ => none

/-- A run of a realization on `xs`: the output numbers, the number of boxes of the run, and
the number of runs of the operation `o`. -/
def run (m : Motion) (c : Unfolding) (r : Region sig) (o : Op) (xs : List Nat) :
    Option (List Nat × Nat × Nat) :=
  match realize () 4 m c r with
  | none => none
  | some w =>
      match w.exec opSem asBool 200 0 (xs.map mk) (fun _ => ()) with
      | none => none
      | some (_, outs, _, log) => some (outs.map (·.2), log.length, w.dynamicOpCount log o)

/-- The diagram of `while1` before sharing has a test at the entry and a test in the loop. -/
example : (lowerRegion (tableCfg ()) 4 [] while1).map (·.boxes.length) = some 5 := rfl

/-- Fig. 5.8: one test for the entry and the repeat. -/
example : kinds .keep .rolled while1 = some [some .pos, none, some .dec] := rfl

/-- The first round outside the loop. -/
example : kinds .keep (.unpeeled fun _ => true) while1 =
    some [some .pos, none, some .dec, some .pos, none, some .dec] := rfl

/-- Fig. 5.9(b): two rounds for a back edge. -/
example : kinds .keep (.unrolled2 fun _ => true) while1 =
    some [some .pos, none, some .dec, some .pos, none, some .dec] := rfl

/-- Fig. 5.9(a): the decrement ahead of the test, one box for the entry and the repeat. -/
example : kinds (.pipelined 1) .rolled while1 = some [some .pos, some .dec, none] := rfl

/-- Fig. 5.10(b): `inv` in the loop. -/
example : kinds .keep .rolled whileInv = some [some .pos, none, some .inv, some .step] := rfl

/-- Fig. 5.10(a): `inv` before the test. -/
example : kinds (.hoisted 0 1) .rolled whileInv =
    some [some .inv, some .pos, none, some .step] := rfl

/-- §5.4.1: `inv` under the test, and a test in the loop. -/
example : kinds (.peelGuarded 1) .rolled whileInv =
    some [some .pos, none, some .inv, some .step, some .pos, none] := rfl

/-- Three rounds of `while1`: the result `0`, and three decrements in eleven boxes; the
pipelined form computes one more decrement. -/
example : run .keep .rolled while1 .dec [3] = some ([0], 11, 3) := rfl
example : run .keep (.unpeeled fun _ => true) while1 .dec [3] = some ([0], 11, 3) := rfl
example : run .keep (.unrolled2 fun _ => true) while1 .dec [3] = some ([0], 11, 3) := rfl
example : run (.pipelined 1) .rolled while1 .dec [3] = some ([0], 12, 4) := rfl

/-- No round of `while1`: the pipelined form computes one decrement. -/
example : run .keep .rolled while1 .dec [0] = some ([0], 2, 0) := rfl
example : run .keep (.unpeeled fun _ => true) while1 .dec [0] = some ([0], 2, 0) := rfl
example : run .keep (.unrolled2 fun _ => true) while1 .dec [0] = some ([0], 2, 0) := rfl
example : run (.pipelined 1) .rolled while1 .dec [0] = some ([0], 3, 1) := rfl

/-- Four rounds of `whileInv`: `inv` runs four times in the loop and one time outside it. -/
example : run .keep .rolled whileInv .inv [8, 1] = some ([0], 18, 4) := rfl
example : run (.hoisted 0 1) .rolled whileInv .inv [8, 1] = some ([0], 15, 1) := rfl
example : run (.peelGuarded 1) .rolled whileInv .inv [8, 1] = some ([0], 15, 1) := rfl

/-- No round of `whileInv`: only the hoisted form computes `inv`. -/
example : run .keep .rolled whileInv .inv [0, 1] = some ([0], 2, 0) := rfl
example : run (.hoisted 0 1) .rolled whileInv .inv [0, 1] = some ([0], 3, 1) := rfl
example : run (.peelGuarded 1) .rolled whileInv .inv [0, 1] = some ([0], 2, 0) := rfl

/-- A run of `whileInv` that stops at `step 1 2` has no result in each form. -/
example : run .keep .rolled whileInv .inv [7, 1] = none := rfl
example : run (.hoisted 0 1) .rolled whileInv .inv [7, 1] = none := rfl
example : run (.peelGuarded 1) .rolled whileInv .inv [7, 1] = none := rfl

/-! ### 3. The unfolding of one loop -/

/-- The region of `while (pos x) { x := dec x }; while (pos y) { y := dec y }` with the
results `x` and `y`. -/
def twoLoops : Region sig :=
  .mk [(), ()] []
    [.op Op.pos [.arg 0] [],
     .gamma (.res 0 0) [.arg 0] []
       [whileLoop1Then (S := sig) () Op.pos Op.dec, whileLoop1Else ()],
     .op Op.pos [.arg 1] [],
     .gamma (.res 2 0) [.arg 1] []
       [whileLoop1Then (S := sig) () Op.pos Op.dec, whileLoop1Else ()]]
    [.res 1 0, .res 3 0] []

/-- The body of the outer loop of `nest`: `y := x; while (pos y) { y := dec y }`, then
`x := dec x` and the test of `x`. -/
def nestBody : Region sig :=
  .mk [()] []
    [.op Op.pos [.arg 0] [],
     .gamma (.res 0 0) [.arg 0] []
       [whileLoop1Then (S := sig) () Op.pos Op.dec, whileLoop1Else ()],
     .op Op.dec [.arg 0] [],
     .op Op.pos [.res 2 0] []]
    [.res 3 0, .res 2 0] []

/-- The region of `while (pos x) { y := x; while (pos y) { y := dec y }; x := dec x }` with
the result `x`. -/
def nest : Region sig :=
  .mk [()] []
    [.op Op.pos [.arg 0] [],
     .gamma (.res 0 0) [.arg 0] []
       [.mk [()] [] [.theta [.arg 0] [] nestBody] [.res 0 0] [], whileLoop1Else ()]]
    [.res 1 0] []

/-- The boxes from `a` to before `b`. -/
def boxes (a b : Nat) : Nat → Bool := fun i => Nat.ble a i && Nat.blt i b

/-- The diagram of a region in an unfolding: the operations of its boxes, `none` for a branch
box, and the box of each route of each box, `none` for an exit. -/
def layout (c : Unfolding) (r : Region sig) :
    Option (List (Option Op) × List (List (Option Nat))) :=
  (realize () 6 .keep c r).map fun w =>
    (w.boxes.map fun b =>
      match b.kind with
      | .op o => some o
      | .branch _ => none,
     w.afterBox.map fun rs => rs.map WiringDiagram.routeBox)

/-- A run on `xs` of the diagram of a region in an unfolding: the output numbers and the boxes
of the run. -/
def trace (c : Unfolding) (r : Region sig) (xs : List Nat) : Option (List Nat × List Nat) :=
  match realize () 6 .keep c r with
  | none => none
  | some w =>
      match w.exec opSem asBool 400 0 (xs.map mk) (fun _ => ()) with
      | none => none
      | some (_, outs, _, log) => some (outs.map (·.2), log)

/-- The diagram of `twoLoops`. The first loop has the boxes 1, 2, 3 and the second loop has
the boxes 5, 6, 7. Box 0 is the test before the first loop and box 4 is the test before the
second loop. -/
example : layout .rolled twoLoops =
    some ([some .pos, none, some .dec, some .pos, some .pos, none, some .dec, some .pos],
      [[some 1], [some 2, some 4], [some 3], [some 1],
       [some 5], [some 6, none], [some 7], [some 5]]) := rfl

/-- The header of each loop of `twoLoops` is its branch box. -/
example : (realize () 6 .keep .rolled twoLoops).map
    (fun w => (w.headers (boxes 1 4), w.headers (boxes 5 8))) = some ([1], [5]) := rfl

example : trace .rolled twoLoops [2, 3] =
    some ([0, 0], [0, 1, 2, 3, 1, 2, 3, 1, 4, 5, 6, 7, 5, 6, 7, 5, 6, 7, 5]) := rfl

/-- The first round of the first loop outside the loop: the copy has the boxes 8, 9, 10, and
the second loop has no change. -/
example : (layout (.unpeeled (boxes 1 4)) twoLoops).map (·.1.length) = some 11 := rfl

example : trace (.unpeeled (boxes 1 4)) twoLoops [2, 3] =
    some ([0, 0], [0, 1, 2, 3, 8, 9, 10, 8, 4, 5, 6, 7, 5, 6, 7, 5, 6, 7, 5]) := rfl

/-- Two rounds of the second loop for each back edge: the copy has the boxes 8, 9, 10, and
the first loop has no change. -/
example : (layout (.unrolled2 (boxes 5 8)) twoLoops).map (·.1.length) = some 11 := rfl

example : trace (.unrolled2 (boxes 5 8)) twoLoops [2, 3] =
    some ([0, 0], [0, 1, 2, 3, 1, 2, 3, 1, 4, 5, 6, 7, 8, 9, 10, 5, 6, 7, 8]) := rfl

/-- The two unfoldings together: the copy of the first loop has the boxes 8, 9, 10 and the
copy of the second loop has the boxes 11, 12, 13. -/
example : (layout (.andThen (.unpeeled (boxes 1 4)) (.unrolled2 (boxes 5 8))) twoLoops).map
    (·.1.length) = some 14 := rfl

example : trace (.andThen (.unpeeled (boxes 1 4)) (.unrolled2 (boxes 5 8))) twoLoops [2, 3] =
    some ([0, 0], [0, 1, 2, 3, 8, 9, 10, 8, 4, 5, 6, 7, 11, 12, 13, 5, 6, 7, 11]) := rfl

/-- A set of boxes with no back edge has no second copy: box 0 is the header of the boxes
0, 1, 2, 3, and no route goes to it. -/
example : layout (.unpeeled (boxes 0 4)) twoLoops = layout .rolled twoLoops := rfl

/-- The diagram of `nest`. The inner loop has the boxes 3, 4, 5, and the outer loop has each
box. -/
example : layout .rolled nest =
    some ([some .pos, none, some .pos, none, some .dec, some .pos, some .dec],
      [[some 1], [some 2, none], [some 3], [some 4, some 6], [some 5], [some 3], [some 0]]) :=
  rfl

/-- The header of the inner loop is its branch box, and the header of the outer loop is the
first test. -/
example : (realize () 6 .keep .rolled nest).map
    (fun w => (w.headers (boxes 3 6), w.headers fun _ => true)) = some ([3], [0]) := rfl

example : trace .rolled nest [2] =
    some ([0], [0, 1, 2, 3, 4, 5, 3, 4, 5, 3, 6, 0, 1, 2, 3, 4, 5, 3, 6, 0, 1]) := rfl

/-- The first round of the inner loop outside the loop, in each round of the outer loop: the
copy has the boxes 7, 8, 9. -/
example : (layout (.unpeeled (boxes 3 6)) nest).map (·.1.length) = some 10 := rfl

example : trace (.unpeeled (boxes 3 6)) nest [2] =
    some ([0], [0, 1, 2, 3, 4, 5, 7, 8, 9, 7, 6, 0, 1, 2, 3, 4, 5, 7, 6, 0, 1]) := rfl

/-- The first round of the outer loop outside the loop: the copy has the boxes 7 to 13. The
first round takes the boxes 0 to 6 with the two rounds of its inner loop, and each later round
takes the copy with the inner loop at the boxes 10, 11, 12. -/
example : (layout (.unpeeled fun _ => true) nest).map (·.1.length) = some 14 := rfl

example : trace (.unpeeled fun _ => true) nest [2] =
    some ([0], [0, 1, 2, 3, 4, 5, 3, 4, 5, 3, 6, 7, 8, 9, 10, 11, 12, 10, 13, 7, 8]) := rfl

/-- Each sequential run of `twoLoops` is a run of its diagram in each unfolding. -/
example (c : Unfolding) {w : WiringDiagram sig} (h : realize () 6 .keep c twoLoops = some w)
    {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} (hargs : args.length = 2)
    (hrun : RunSeq opSem asBool tableOrder twoLoops args s out) :
    w.rel opSem asBool args s (out.map fun res => (0, res.1, res.2)) :=
  realize_rel opSem_lawful opSem_outArity h hargs trivial hrun

/-! ### 4. Soundness of the motions with a condition -/

/-- `dec` has a result on each value. -/
theorem dec_total (av : List (Tagged Val)) (s : State Part) (h : av.length = 1) :
    ∃ y, opSem.stepGlobal Op.dec av s = some (y, s) := by
  cases av with
  | nil => cases h
  | cons a rest =>
    cases rest with
    | nil => exact ⟨_, rfl⟩
    | cons _ _ => cases h

/-- Each sequential run of `while1`, with a result or with a stop, is a run of its pipelined
diagram. -/
example {w : WiringDiagram sig} (h : realize () 4 (.pipelined 1) .rolled while1 = some w)
    {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} (hargs : args.length = 1)
    (hrun : RunSeq opSem asBool tableOrder while1 args s out) :
    w.rel opSem asBool args s (out.map fun res => (0, res.1, res.2)) :=
  realize_rel opSem_lawful opSem_outArity h hargs
    (whileLoop1_pipelined_safe hargs dec_total) hrun

/-- Each sequential run of `whileInv`, with a result or with a stop, is a run of its hoisted
diagram. -/
example {w : WiringDiagram sig} (h : realize () 4 (.hoisted 0 1) .rolled whileInv = some w)
    {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} (hargs : args.length = 2)
    (hrun : RunSeq opSem asBool tableOrder whileInv args s out) :
    w.rel opSem asBool args s (out.map fun res => (0, res.1, res.2)) :=
  realize_rel opSem_lawful opSem_outArity h hargs
    (whileLoopInv_hoisted_safe hargs fun _ _ => ⟨_, rfl⟩) hrun

/-- Each sequential run of `whileInv` is a run of its peel-guarded diagram in each unfolding,
with no condition. -/
example (c : Unfolding) {w : WiringDiagram sig}
    (h : realize () 4 (.peelGuarded 1) c whileInv = some w)
    {args : List (Tagged Val)} {s : State Part}
    {out : Outcome (List (Tagged Val) × State Part)} (hargs : args.length = 2)
    (hrun : RunSeq opSem asBool tableOrder whileInv args s out) :
    w.rel opSem asBool args s (out.map fun res => (0, res.1, res.2)) :=
  realize_rel opSem_lawful opSem_outArity h hargs trivial hrun

/-! ### 5. Axiom audit -/

/-! #### `Sonatina.Sequential` -/

/-- info: 'Sonatina.Region.Env.ofArgs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.Env.ofArgs

/-- info: 'Sonatina.Region.Env.bind' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.Env.bind

/-! #### `Sonatina.Control` -/

/-- info: 'Sonatina.Dest.shift' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Dest.shift

/-- info: 'Sonatina.WireRoute.shift' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WireRoute.shift

/-- info: 'Sonatina.WireRoute.redirect' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WireRoute.redirect

/-- info: 'Sonatina.WireRoute.mapExit' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WireRoute.mapExit

/-- info: 'Sonatina.WiringDiagram.wire' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.wire

/-- info: 'Sonatina.WiringDiagram.opBox' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.opBox

/-- info: 'Sonatina.WiringDiagram.branch' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.branch

/-- info: 'Sonatina.WiringDiagram.seqWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.seqWith

/-- info: 'Sonatina.WiringDiagram.seq' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.seq

/-- info: 'Sonatina.WiringDiagram.iterateWith' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.iterateWith

/-- info: 'Sonatina.WiringDiagram.iterate' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.iterate

/-- info: 'Sonatina.WiringDiagram.mapExits' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.mapExits

/-- info: 'Sonatina.WiringDiagram.swapExit' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.swapExit

/-- info: 'Sonatina.WiringDiagram.cond' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.cond

/-! #### `Sonatina.Lowering` -/

/-- info: 'Sonatina.Ctx.refs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.refs

/-- info: 'Sonatina.Ctx.tys' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.tys

/-- info: 'Sonatina.Ctx.port' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.port

/-- info: 'Sonatina.Ctx.ports' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.ports

/-- info: 'Sonatina.Ctx.tyOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.tyOf

/-- info: 'Sonatina.Ctx.tysOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.tysOf

/-- info: 'Sonatina.Ctx.argsFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.argsFrom

/-- info: 'Sonatina.Ctx.ofArgs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.ofArgs

/-- info: 'Sonatina.Ctx.resFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.resFrom

/-- info: 'Sonatina.Ctx.ofOuts' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.ofOuts

/-- info: 'Sonatina.Ctx.isResOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.isResOf

/-- info: 'Sonatina.Ctx.liveFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.liveFrom

/-- info: 'Sonatina.Ctx.liveAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Ctx.liveAt

/-- info: 'Sonatina.Region.neededAfter' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.neededAfter

/-- info: 'Sonatina.Region.pullWire' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.pullWire

/-- info: 'Sonatina.Region.flagLast' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.flagLast

/-- info: 'Sonatina.Region.lowerNode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerNode

/-- info: 'Sonatina.Region.lowerNodes' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerNodes

/-- info: 'Sonatina.Region.lowerRegion' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.lowerRegion

/-! #### `Sonatina.Sharing` -/

/-- info: 'Sonatina.Dest.rename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Dest.rename

/-- info: 'Sonatina.WireRoute.rename' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WireRoute.rename

/-- info: 'Sonatina.WiringDiagram.routeInRange' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeInRange

/-- info: 'Sonatina.WiringDiagram.closedCheck' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.closedCheck

/-- info: 'Sonatina.WiringDiagram.homCheck' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.homCheck

/-- info: 'Sonatina.WiringDiagram.firstSome' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.firstSome

/-- info: 'Sonatina.WiringDiagram.dropAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.dropAt

/-- info: 'Sonatina.WiringDiagram.mergeMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.mergeMap

/-- info: 'Sonatina.WiringDiagram.merge' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.merge

/-- info: 'Sonatina.WiringDiagram.sameBox' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.sameBox

/-- info: 'Sonatina.WiringDiagram.mergeStep' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.mergeStep

/-- info: 'Sonatina.WiringDiagram.share' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.share

/-- info: 'Sonatina.WiringDiagram.mapIdxFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.mapIdxFrom

/-- info: 'Sonatina.WiringDiagram.keepIdxFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.keepIdxFrom

/-- info: 'Sonatina.WiringDiagram.countBefore' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.countBefore

/-- info: 'Sonatina.WiringDiagram.routeBox' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.routeBox

/-- info: 'Sonatina.WiringDiagram.headers' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.headers

/-- info: 'Sonatina.WiringDiagram.hasBackEdge' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.hasBackEdge

/-- info: 'Sonatina.WiringDiagram.copyRoute' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.copyRoute

/-- info: 'Sonatina.WiringDiagram.unfold' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unfold

/-- info: 'Sonatina.WiringDiagram.unfoldMap' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unfoldMap

/-- info: 'Sonatina.WiringDiagram.unfoldChecked' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unfoldChecked

/-- info: 'Sonatina.WiringDiagram.unpeel' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unpeel

/-- info: 'Sonatina.WiringDiagram.unroll2' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.WiringDiagram.unroll2

/-! #### `Sonatina.Motion` -/

/-- info: 'Sonatina.EffRef.mapNode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.EffRef.mapNode

/-- info: 'Sonatina.Region.tableOrder' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.tableOrder

/-- info: 'Sonatina.Region.mapRefs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.mapRefs

/-- info: 'Sonatina.Region.shiftAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.shiftAt

/-- info: 'Sonatina.Region.shiftRef' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.shiftRef

/-- info: 'Sonatina.Region.dropRef' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.dropRef

/-- info: 'Sonatina.Region.dropFirst' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.dropFirst

/-- info: 'Sonatina.Region.addArgs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.addArgs

/-- info: 'Sonatina.Region.shiftNode' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.shiftNode

/-- info: 'Sonatina.Region.insertAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.insertAt

/-- info: 'Sonatina.Region.argIdxs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.argIdxs

/-- info: 'Sonatina.Region.op?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.op?

/-- info: 'Sonatina.Region.firstOp?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.firstOp?

/-- info: 'Sonatina.Region.theta?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.theta?

/-- info: 'Sonatina.Region.gamma2?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.gamma2?

/-- info: 'Sonatina.Region.outerOp' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.outerOp

/-- info: 'Sonatina.Region.invariantArgs' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.invariantArgs

/-- info: 'Sonatina.Region.hoistTheta' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.hoistTheta

/-- info: 'Sonatina.Region.rotBody' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.rotBody

/-- info: 'Sonatina.Region.rotateTheta' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.rotateTheta

/-- info: 'Sonatina.Region.specOp?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.specOp?

/-- info: 'Sonatina.Region.hoistGamma' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.hoistGamma

/-- info: 'Sonatina.Region.mapAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.mapAt

/-- info: 'Sonatina.Region.nodeAtBranch' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.nodeAtBranch

/-- info: 'Sonatina.Region.atBranch' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.atBranch

/-- info: 'Sonatina.Region.branch?' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.branch?

/-- info: 'Sonatina.Region.subAt' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.subAt

/-! #### `Sonatina.LoopForms` -/

/-- info: 'Sonatina.whileLoop1Body' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.whileLoop1Body

/-- info: 'Sonatina.whileLoop1Then' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.whileLoop1Then

/-- info: 'Sonatina.whileLoop1Else' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.whileLoop1Else

/-- info: 'Sonatina.whileLoop1Region' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.whileLoop1Region

/-- info: 'Sonatina.whileLoopInvBody' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.whileLoopInvBody

/-- info: 'Sonatina.whileLoopInvThen' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.whileLoopInvThen

/-- info: 'Sonatina.whileLoopInvElse' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.whileLoopInvElse

/-- info: 'Sonatina.whileLoopInvRegion' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.whileLoopInvRegion

/-- info: 'Sonatina.Region.Motion.apply' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.Motion.apply

/-- info: 'Sonatina.Region.tableCfg' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.tableCfg

/-- info: 'Sonatina.Region.Unfolding.apply' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.Unfolding.apply

/-- info: 'Sonatina.Region.realize' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Region.realize

/-- info: 'Sonatina.Checks.LoopForms.opSem' does not depend on any axioms -/
#guard_msgs in
#print axioms Sonatina.Checks.LoopForms.opSem

end Sonatina.Checks.LoopForms
