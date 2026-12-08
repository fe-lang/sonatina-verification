import Prelude
import Sonatina.Semantics

/-!
# Layer 2: Realization IR (`Int(Poly_*)` + `Para_×`)

Concrete, computable formalization of Kondyrev–Spivak (2026):
- Typed polynomial boundaries `Boundary Ty = List (List Ty)` (`Σᵢ y^(Aᵢ)`), bridged directly
  to `Prelude.Container`.
- Pointed polynomial morphisms `PolyMap` in `Poly_★` (forward on control cases, backward on
  data ports, with `none` as the undefined/halted alternative `1`).
- Exact finite-control trace on `Poly_★` (`PolyMap.trace`, with cycle detection per NOTES.md N4).
- Open control-flow wiring diagrams in `W' = Para_×(Int(Poly_★))` with explicit bypass
  polynomials `Mᵢ` (representing live context and stored continuations / branch tags),
  step-by-step trajectory execution, and target-relevant cost inspection.
-/

set_option autoImplicit false

namespace Sonatina

/-- A finite typed polynomial boundary `Σᵢ y^(Aᵢ)`: a list of control cases, each with a list
of typed value ports. -/
abbrev Boundary (Ty : Type) : Type := List (List Ty)

namespace Boundary

variable {Ty : Type}

/-- The zero polynomial (no control cases). -/
def zero : Boundary Ty := []

/-- A single-case polynomial `y^Γ`. -/
def one (Γ : List Ty) : Boundary Ty := [Γ]

/-- Coproduct of boundaries `P + Q`. -/
def sum (P Q : Boundary Ty) : Boundary Ty := P ++ Q

/-- Product of boundaries `M × P` (used for `Para_×` bypassing): case `(m, c)` carries
the bypass ports of `M[m]` followed by the box ports of `P[c]`. -/
def prod (M P : Boundary Ty) : Boundary Ty :=
  M.flatMap fun mPorts => P.map fun pPorts => mPorts ++ pPorts

/-- Flat case index of `(m, c)` inside `M.prod P`. -/
def prodCase (P : Boundary Ty) (m c : Nat) : Nat :=
  m * P.length + c

/-- Bridge to `Prelude.Container`: shapes are control cases, positions are ports in each case. -/
def toContainer (P : Boundary Ty) : Prelude.Container.{0, 0} where
  Shape := Fin P.length
  Pos c := Fin (nthD P c.val []).length

/-- Port count of case `c` (0 if out of range). -/
def portCount (P : Boundary Ty) (c : Nat) : Nat :=
  match nth? P c with
  | some ports => ports.length
  | none => 0

/-- Maximum number of live value ports across all cases of a boundary. -/
def maxPorts (P : Boundary Ty) : Nat :=
  P.foldl (fun acc ports => if ports.length > acc then ports.length else acc) 0

end Boundary

/-! ### Pointed polynomial morphisms (`Poly_★`) and exact finite-control trace -/

/-- Image of one control case under a pointed polynomial morphism `f : P → Q + 1`:
forward target case `targetCase` and backward port map `portSrc` selecting a source port for
each target port. -/
structure Route where
  targetCase : Nat
  portSrc    : List Nat
  deriving DecidableEq, Repr

/-- A pointed polynomial morphism `f : P ⇀ Q` in `Poly_★` (one `Option Route` per input case). -/
abbrev PolyMap := List (Option Route)

namespace PolyMap

/-- Pull values from `src` along a backward port map `portSrc`. -/
def pullPorts {α : Type} (portSrc : List Nat) (src : List α) : Option (List α) :=
  portSrc.mapM fun i => nth? src i

/-- Identity morphism on a boundary `P`. -/
def id {Ty : Type} (P : Boundary Ty) : PolyMap :=
  (List.range P.length).map fun c =>
    some ⟨c, List.range (P.portCount c)⟩

/-- Compose two `Route`s: forward on cases, backward on port maps. -/
def composeRoute (r₁ r₂ : Route) : Route :=
  ⟨r₂.targetCase, r₂.portSrc.map fun j => nthD r₁.portSrc j 0⟩

/-- Composition in `Poly_★` (`f` then `g`). -/
def comp (f g : PolyMap) : PolyMap :=
  f.map fun
    | none => none
    | some r₁ =>
        match nth? g r₁.targetCase with
        | none => none
        | some none => none
        | some (some r₂) => some (composeRoute r₁ r₂)

/-- Evaluate a pointed polynomial morphism on a control case and its port values. -/
def apply {α : Type} (f : PolyMap) (c : Nat) (vals : List α) : Option (Nat × List α) :=
  match nth? f c with
  | none => none
  | some none => none
  | some (some r) =>
      match pullPorts r.portSrc vals with
      | some outVals => some (r.targetCase, outVals)
      | none => none

/-- Exact resolution outcome for silent routing in `Poly_★` (NOTES.md N4). -/
inductive TraceResult where
  | exited (route : Route)
  | missing
  | cycle
  deriving DecidableEq, Repr

/-- Follow silent routing in `f : (A + U) ⇀ (B + U)` for at most `fuel` hops inside `U`.
Cases `< nB` are exits in `B`; cases `≥ nB` are internal feedback cases in `U` (mapped to
case `nA + (target - nB)` of `A + U`). -/
def traceStep (nA nB : Nat) (f : PolyMap) : Nat → Route → TraceResult
  | 0, _ => .cycle
  | fuel + 1, cur =>
      if cur.targetCase < nB then
        .exited cur
      else
        let uIdx := cur.targetCase - nB
        match nth? f (nA + uIdx) with
        | none => .missing
        | some none => .missing
        | some (some next) => traceStep nA nB f fuel (composeRoute cur next)

/-- Exact finite-control trace `Tr^U_{A,B}(f)` on `Poly_★` (Kondyrev–Spivak Cor. 2.27).
With `nU` internal feedback cases, any path without revisiting a case terminates in at most
`nU + 1` steps, so `nU + 1` is an exact pigeonhole bound with no arbitrary fuel cutoff. -/
def traceExact (nA nB nU : Nat) (f : PolyMap) : List TraceResult :=
  (List.range nA).map fun a =>
    match nth? f a with
    | none => .missing
    | some none => .missing
    | some (some r) => traceStep nA nB f (nU + 1) r

/-- Project exact trace resolution into a `PolyMap` (sending `.missing` and `.cycle` to `none`). -/
def trace (nA nB nU : Nat) (f : PolyMap) : PolyMap :=
  (traceExact nA nB nU f).map fun
    | .exited r => some r
    | .missing => none
    | .cycle => none

/-- Well-typedness of a `PolyMap` between typed boundaries `P` and `Q`. -/
def WellTyped {Ty : Type} (P Q : Boundary Ty) (f : PolyMap) : Prop :=
  f.length = P.length ∧
  ∀ (c : Nat) (r : Route), f[c]? = some (some r) →
    r.targetCase < Q.length ∧
    ∃ (srcPorts dstPorts : List Ty),
      P[c]? = some srcPorts ∧
      Q[r.targetCase]? = some dstPorts ∧
      r.portSrc.length = dstPorts.length ∧
      ∀ (j srcIdx : Nat) (dstTy : Ty),
        r.portSrc[j]? = some srcIdx →
        dstPorts[j]? = some dstTy →
        srcPorts[srcIdx]? = some dstTy

end PolyMap

/-! ### Open control-flow wiring diagrams in `W' = Para_×(Int(Poly_★))` -/

/-- Primitive filler kinds for an inner box in Layer 2. -/
inductive BoxKind {Ty Eff : Type} (S : Signature Ty Eff) where
  /-- An operation box `([S.inVals o], [S.outVals o])` threading `S.effects o`. -/
  | op (o : S.Op)
  /-- A boolean control-branch box (`[[boolTy]] → [[], []]`). -/
  | branch (boolTy : Ty)

namespace BoxKind

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- Input boundary `Pᵢ.in` of a box filler. -/
def inBoundary : BoxKind S → Boundary Ty
  | .op o => [S.inVals o]
  | .branch b => [[b]]

/-- Output boundary `Pᵢ.out` of a box filler. -/
def outBoundary : BoxKind S → Boundary Ty
  | .op o => [S.outVals o]
  | .branch _ => [[], []]

end BoxKind

/-- An inner box in `W' = Para_×(Int(Poly_★))`: a primitive box paired with its bypass
polynomial `Mᵢ`. When `Mᵢ` has one case it retains live values across the box; when `Mᵢ` has
multiple cases it retains a control tag / stored continuation across a shared box. -/
structure BoxSpec {Ty Eff : Type} (S : Signature Ty Eff) where
  kind   : BoxKind S
  bypass : Boundary Ty

/-- Destination of a control wire inside `Q.out + Σᵢ (Mᵢ × Pᵢ.in)`. -/
inductive Dest where
  | exit (outCase : Nat)
  | box (boxIdx : Nat) (bypassCase : Nat) (inCase : Nat)
  deriving DecidableEq, Repr

/-- A single routed wire in a `WiringDiagram`: destination control case plus backward port map.
When `dest = .box i m c`, the first `Mᵢ[m].length` indices supply the bypass ports and the
remaining indices supply `Pᵢ.in[c]`. -/
structure WireRoute where
  dest    : Dest
  portSrc : List Nat
  deriving DecidableEq, Repr

/-- A Layer 2 realization: an open control-flow wiring diagram in `Para_×(Int(Poly_★))`.

`entry` routes each outer input case `Q.in`; `afterBox[i]` routes each bypassed output case
`(m, c)` of box `i` (indexed by `Boundary.prodCase Pᵢ.out m c`). -/
structure WiringDiagram {Ty Eff : Type} (S : Signature Ty Eff) where
  outerIn  : Boundary Ty
  outerOut : Boundary Ty
  boxes    : List (BoxSpec S)
  entry    : List (Option WireRoute)
  afterBox : List (List (Option WireRoute))

namespace WiringDiagram

variable {Ty Eff : Type} {S : Signature Ty Eff}

/-- Static number of inner boxes (operation + branch sites). -/
def staticBoxCount (w : WiringDiagram S) : Nat :=
  w.boxes.length

/-- Static number of non-branch operation boxes (for comparison with Lawrence's tables). -/
def staticOpCount (w : WiringDiagram S) : Nat :=
  w.boxes.foldl (fun acc b => match b.kind with | .op _ => acc + 1 | .branch _ => acc) 0

/-- Peak live values across any inner box (bypass + box inputs). -/
def peakLivePorts (w : WiringDiagram S) : Nat :=
  w.boxes.foldl (fun acc b =>
    let live := (b.bypass.prod b.kind.inBoundary).maxPorts
    if live > acc then live else acc) (w.outerIn.maxPorts)

/-- Whether any box uses a multi-case bypass (stored continuation / return tag). -/
def usesBypassTag (w : WiringDiagram S) : Bool :=
  w.boxes.any fun b => b.bypass.length > 1

/-- Sequence of operations executed along a Layer 2 trajectory `log`. -/
def executedOps (w : WiringDiagram S) (log : List Nat) : List S.Op :=
  log.filterMap fun i =>
    match nth? w.boxes i with
    | none => none
    | some bspec =>
        match bspec.kind with
        | .op o => some o
        | .branch _ => none

/-- Number of dynamic executions of operation `o` along trajectory `log`. -/
def dynamicOpCount [DecidableEq S.Op] (w : WiringDiagram S) (log : List Nat) (o : S.Op) : Nat :=
  (w.executedOps log).foldl (fun acc o' => if o' = o then acc + 1 else acc) 0

/-- Number of static boxes executing operation `o`. -/
def staticCountOf [DecidableEq S.Op] (w : WiringDiagram S) (o : S.Op) : Nat :=
  w.boxes.foldl (fun acc b =>
    match b.kind with
    | .op o' => if o' = o then acc + 1 else acc
    | .branch _ => acc) 0

/-- Follow one `WireRoute` on a port-value vector. -/
def routeVals {α : Type} (r : WireRoute) (vals : List α) : Option (Dest × List α) :=
  match PolyMap.pullPorts r.portSrc vals with
  | some dstVals => some (r.dest, dstVals)
  | none => none

/-- Split a list of values at `k` into `(bypassVals, boxVals)`. -/
def splitAt {α : Type} : Nat → List α → List α × List α
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | k + 1, x :: xs =>
      let (l, r) := splitAt k xs
      (x :: l, r)

/-- Step-by-step operational trajectory execution of a Layer 2 `WiringDiagram` (Kondyrev–Spivak
§4.4), returning the exit case, exit values, final machine state, and the list of visited box
indices (trajectory log). -/
def runFromDest {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) :
    Nat → Dest → List (Tagged Val) → State Part → List Nat →
    Option (Nat × List (Tagged Val) × State Part × List Nat)
  | fuel, dest, vals, s, log =>
      match dest with
      | .exit outCase =>
          some (outCase, vals, s, log.reverse)
      | .box i m _ =>
          match fuel with
          | 0 => none
          | fuel' + 1 =>
              match nth? w.boxes i with
              | none => none
              | some bspec =>
                  match nth? w.afterBox i with
                  | none => none
                  | some routes =>
                      let bypassLen := bspec.bypass.portCount m
                      let (bypassVals, boxInVals) := splitAt bypassLen vals
                      match bspec.kind with
                      | .op o =>
                          match sem.stepGlobal o boxInVals s with
                          | none => none
                          | some (boxOutVals, s') =>
                              let outIdx := Boundary.prodCase bspec.kind.outBoundary m 0
                              match nth? routes outIdx with
                              | none => none
                              | some none => none
                              | some (some nextRoute) =>
                                  match routeVals nextRoute (bypassVals ++ boxOutVals) with
                                  | none => none
                                  | some (nextDest, nextVals) =>
                                      runFromDest sem asBool w fuel' nextDest nextVals s' (i :: log)
                      | .branch _ =>
                          match boxInVals with
                          | [] => none
                          | v :: rest =>
                              match rest with
                              | _ :: _ => none
                              | [] =>
                                  match asBool v with
                                  | none => none
                                  | some b =>
                                      let branchCase := if b then 0 else 1
                                      let outIdx := Boundary.prodCase bspec.kind.outBoundary m branchCase
                                      match nth? routes outIdx with
                                      | none => none
                                      | some none => none
                                      | some (some nextRoute) =>
                                          match routeVals nextRoute bypassVals with
                                          | none => none
                                          | some (nextDest, nextVals) =>
                                              runFromDest sem asBool w fuel' nextDest nextVals s (i :: log)

/-- Execute a `WiringDiagram` from outer input case `inCase` with values `inVals` and state `s₀`. -/
def exec {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) (fuel : Nat)
    (inCase : Nat) (inVals : List (Tagged Val)) (s₀ : State Part) :
    Option (Nat × List (Tagged Val) × State Part × List Nat) :=
  match nth? w.entry inCase with
  | none => none
  | some none => none
  | some (some r) =>
      match routeVals r inVals with
      | some (dest, vals) => runFromDest sem asBool w fuel dest vals s₀ []
      | none => none

/-- Exact inductive trajectory relation (fuel-free, Kondyrev–Spivak `thm.operational`). -/
inductive Reaches {Val : Ty → Type} {Part : Eff → Type} [DecidableEq Eff]
    (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) :
    Dest → List (Tagged Val) → State Part →
    Nat → List (Tagged Val) → State Part → List Nat → Prop where
  | exit (c : Nat) (vals : List (Tagged Val)) (s : State Part) :
      Reaches sem asBool w (.exit c) vals s c vals s []
  | stepOp {i m c : Nat} {bspec : BoxSpec S} {routes : List (Option WireRoute)}
      {o : S.Op} {vals boxOutVals nextVals finalVals : List (Tagged Val)}
      {s s' sFinal : State Part} {nextRoute : WireRoute} {nextDest : Dest}
      {outCase : Nat} {log : List Nat}
      (hbox : w.boxes[i]? = some bspec)
      (hroutes : w.afterBox[i]? = some routes)
      (hkind : bspec.kind = .op o)
      (hstep : sem.stepGlobal o (splitAt (bspec.bypass.portCount m) vals).2 s = some (boxOutVals, s'))
      (hroute : routes[Boundary.prodCase bspec.kind.outBoundary m 0]? = some (some nextRoute))
      (hnext : routeVals nextRoute ((splitAt (bspec.bypass.portCount m) vals).1 ++ boxOutVals) =
        some (nextDest, nextVals))
      (htail : Reaches sem asBool w nextDest nextVals s' outCase finalVals sFinal log) :
      Reaches sem asBool w (.box i m c) vals s outCase finalVals sFinal (i :: log)
  | stepBranch {i m c : Nat} {bspec : BoxSpec S} {routes : List (Option WireRoute)}
      {boolTy : Ty} {vals nextVals finalVals : List (Tagged Val)} {v : Tagged Val} {b : Bool}
      {s sFinal : State Part} {nextRoute : WireRoute} {nextDest : Dest}
      {outCase : Nat} {log : List Nat}
      (hbox : w.boxes[i]? = some bspec)
      (hroutes : w.afterBox[i]? = some routes)
      (hkind : bspec.kind = .branch boolTy)
      (hin : (splitAt (bspec.bypass.portCount m) vals).2 = [v])
      (hbool : asBool v = some b)
      (hroute : routes[Boundary.prodCase bspec.kind.outBoundary m (if b then 0 else 1)]? =
        some (some nextRoute))
      (hnext : routeVals nextRoute (splitAt (bspec.bypass.portCount m) vals).1 =
        some (nextDest, nextVals))
      (htail : Reaches sem asBool w nextDest nextVals s outCase finalVals sFinal log) :
      Reaches sem asBool w (.box i m c) vals s outCase finalVals sFinal (i :: log)

end WiringDiagram

end Sonatina
