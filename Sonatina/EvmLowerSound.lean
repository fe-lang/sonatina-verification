import Sonatina.ListNat
import Sonatina.BytecodePositions
import Sonatina.EvmLowerEquations
import Sonatina.EvmPositions
import Sonatina.DiagramRun
import Sonatina.LoopSimulation
import Sonatina.EvmStructuralSound

/-!
# Forward simulation of a lowered wiring diagram in its bytecode

A configuration of a wiring diagram has a place in the bytecode of the lowered diagram: the
code point after the binder of the label of the landing of its destination. `Sim` is this
relation between a configuration and an outcome of the bytecode, as data: the landing, the code
points before the binder, the heap, the identity of the outcome with the start of the code
point, and the evidence that the heap is related to the state.

`EvmLower.Ends enc Rel mem` relates the end of a diagram run to a bytecode response: a stop of
the run is the same stop of the bytecode, and an exit of the run is the end of the bytecode
with the words of the output values as the stack, the same memory, and a heap related to the
state.

`BoxesAt` gives the code of each box of the diagram as a part of the bytecode, with the code
points before the part as data (`boxesAt_of_listing`). From it:

- `BoxesAt.branch_entry`, `BoxesAt.op_single_entry`, `BoxesAt.op_shared_entry`,
  `BoxesAt.op_entry`: the parts of the code of a box, with the code points before each part;
- `BoxesAt.landing_split`, `BoxesAt.return_split`: the code points before the binder of the
  label of a landing, and before the binder of the label after a box with shared code;
- `BoxesAt.goes_return`, `EvmLower.Landing.jump_goes`, `PointsAt.goes_sharedJump`,
  `BoxesAt.transfer_sim`, `lowerDiagram_entry_sim`: the paths of returns, jumps, routes, and
  the entry route.

`StepView` decomposes one step of `WiringDiagram.step` into its four cases (`exit`, `opStop`,
`opNext`, `branchNext`) as data (`stepView`), with no catch-all arm. `BoxesAt.stepSim` is the
`StepSim` simulation from `WiringDiagram.Stepped` to `Chain.advance` of the bytecode, with
`Sim` as the state relation and `EvmLower.Ends` as the end relation. `lowerDiagram_loop` and
`lowerDiagram_run` join the entry route and `StepSim.run` by `Loop.afterSteps` into
`Bytecode.runsOfLoop`, turning any run of the diagram into a run of a closed typed form of its
lowered listing. All of these declarations are axiom-free.

At the boundary to `EvmMachine`, the `Prop` theorems (`lowerDiagram_goes`,
`lowerDiagram_goes_stop`, `lowerDiagram_runs_placed`, `lowerDiagram_stops_placed`,
`lowerDiagram_runs`, `lowerDiagram_stops`, `lowerDiagram_runs_assemble`,
`lowerDiagram_stops_assemble`) project relational trajectories (`WiringDiagram.Runs`,
`WiringDiagram.Stops`) through `runs_iff_run` / `stops_iff_run`, `lowerDiagram_run`, and
`closed_adequate`.

References: Leroy, "Formal verification of a realistic compiler", Communications of the ACM
52(7), 2009, for the forward simulation. Rouvoet, Krebbers, Visser, "Intrinsically Typed
Compilation with Nameless Labels", Proc. ACM Program. Lang. 5 (POPL), 2021, for bytecode over
interfaces of labels. Lawrence, "Optimizing compilation with the Value State Dependence Graph",
University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4, and Kondyrev, Spivak, "The
compact double category Int(Poly_★) models control flow and data transformations", 2026, for
shared code with a stored continuation. Wood, "Ethereum: A Secure Decentralised Generalised
Transaction Ledger" (the Ethereum Yellow Paper), Section 9, for the machine.
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower Prelude ListNat
open scoped Prelude

/-! ### Responses at the end of a diagram run -/

namespace EvmLower

variable {Ty Eff : Type} {Val : Ty → Type} {Part : Eff → Type}

/-- The response `y` of a bytecode is the response at the end `e` of a run of a diagram, for the
encoding `enc`, the relation `Rel` between a state and a heap, and the memory `mem`. -/
def Ends {K : Intf EvmLabel} (enc : Tagged Val → Nat) (Rel : State Part → Heap Nat Nat → Type)
    (mem : List Nat) : WiringDiagram.End Val Part → Response EvmState EvmStop K → Type
  | .inl e, y => y ≡ .inl (.inl e)
  | .inr out, y =>
    (h' : Heap Nat Nat) × (out.1 ≡ 0) ×
      (y ≡ .inr (none, ((out.2.1.map enc, mem), h'))) × Rel out.2.2 h'

end EvmLower

/-! ### Local EVM identity and list helpers -/

/-- The identity of two stack entries with an equation. -/
private def identityOfEntryEq : (a b : Entry) → a = b → a ≡ b
  | .word, .word, _ => .refl
  | .ret m, .ret n, h => Identity.cong Entry.ret (identityOfNatEq m n (by cases h; rfl))
  | .word, .ret _, h => nomatch h
  | .ret _, .word, h => nomatch h

/-- The identity of two block keys with an equation. -/
private def identityOfBlockKeyEq : (a b : BlockKey) → a = b → a ≡ b
  | .box i₁ m₁, .box i₂ m₂, h =>
    Identity.cong₂ BlockKey.box (identityOfNatEq i₁ i₂ (by cases h; rfl))
      (identityOfNatEq m₁ m₂ (by cases h; rfl))
  | .shared i₁, .shared i₂, h =>
    Identity.cong BlockKey.shared (identityOfNatEq i₁ i₂ (by cases h; rfl))
  | .after i₁ m₁, .after i₂ m₂, h =>
    Identity.cong₂ BlockKey.after (identityOfNatEq i₁ i₂ (by cases h; rfl))
      (identityOfNatEq m₁ m₂ (by cases h; rfl))
  | .taken i₁ m₁, .taken i₂ m₂, h =>
    Identity.cong₂ BlockKey.taken (identityOfNatEq i₁ i₂ (by cases h; rfl))
      (identityOfNatEq m₁ m₂ (by cases h; rfl))
  | .exit, .exit, _ => .refl
  | .inner i₁ n₁, .inner i₂ n₂, h =>
    Identity.cong₂ BlockKey.inner (identityOfNatEq i₁ i₂ (by cases h; rfl))
      (identityOfNatEq n₁ n₂ (by cases h; rfl))
  | .outer n₁, .outer n₂, h =>
    Identity.cong BlockKey.outer (identityOfNatEq n₁ n₂ (by cases h; rfl))
  | .box _ _, .shared _, h => nomatch h
  | .box _ _, .after _ _, h => nomatch h
  | .box _ _, .taken _ _, h => nomatch h
  | .box _ _, .exit, h => nomatch h
  | .box _ _, .inner _ _, h => nomatch h
  | .box _ _, .outer _, h => nomatch h
  | .shared _, .box _ _, h => nomatch h
  | .shared _, .after _ _, h => nomatch h
  | .shared _, .taken _ _, h => nomatch h
  | .shared _, .exit, h => nomatch h
  | .shared _, .inner _ _, h => nomatch h
  | .shared _, .outer _, h => nomatch h
  | .after _ _, .box _ _, h => nomatch h
  | .after _ _, .shared _, h => nomatch h
  | .after _ _, .taken _ _, h => nomatch h
  | .after _ _, .exit, h => nomatch h
  | .after _ _, .inner _ _, h => nomatch h
  | .after _ _, .outer _, h => nomatch h
  | .taken _ _, .box _ _, h => nomatch h
  | .taken _ _, .shared _, h => nomatch h
  | .taken _ _, .after _ _, h => nomatch h
  | .taken _ _, .exit, h => nomatch h
  | .taken _ _, .inner _ _, h => nomatch h
  | .taken _ _, .outer _, h => nomatch h
  | .exit, .box _ _, h => nomatch h
  | .exit, .shared _, h => nomatch h
  | .exit, .after _ _, h => nomatch h
  | .exit, .taken _ _, h => nomatch h
  | .exit, .inner _ _, h => nomatch h
  | .exit, .outer _, h => nomatch h
  | .inner _ _, .box _ _, h => nomatch h
  | .inner _ _, .shared _, h => nomatch h
  | .inner _ _, .after _ _, h => nomatch h
  | .inner _ _, .taken _ _, h => nomatch h
  | .inner _ _, .exit, h => nomatch h
  | .inner _ _, .outer _, h => nomatch h
  | .outer _, .box _ _, h => nomatch h
  | .outer _, .shared _, h => nomatch h
  | .outer _, .after _ _, h => nomatch h
  | .outer _, .taken _ _, h => nomatch h
  | .outer _, .exit, h => nomatch h
  | .outer _, .inner _ _, h => nomatch h

/-- The identity of two EVM labels with an equation. -/
private def identityOfEvmLabelEq : (a b : EvmLabel) → a = b → a ≡ b
  | (k₁, ψ₁), (k₂, ψ₂), h =>
    Identity.cong₂ Prod.mk (identityOfBlockKeyEq k₁ k₂ (by cases h; rfl))
      (identityOfListEq identityOfEntryEq ψ₁ ψ₂ (by cases h; rfl))

/-- The identity of two landings with an equation. -/
private def identityOfLandingEq : (a b : Landing) → a = b → a ≡ b
  | ⟨l₁, b₁, i₁, r₁⟩, ⟨l₂, b₂, i₂, r₂⟩, h =>
    have hl : l₁ ≡ l₂ := identityOfEvmLabelEq l₁ l₂ (by cases h; rfl)
    have hb : b₁ ≡ b₂ := identityOfNatEq b₁ b₂ (by cases h; rfl)
    have hi : i₁ ≡ i₂ := identityOfNatEq i₁ i₂ (by cases h; rfl)
    have hr : r₁ ≡ r₂ := identityOfOptionEq identityOfEvmLabelEq r₁ r₂ (by cases h; rfl)
    Identity.transport
      (fun l => (⟨l₁, b₁, i₁, r₁⟩ : Landing) ≡ ⟨l, b₂, i₂, r₂⟩) hl
      (Identity.transport
        (fun b => (⟨l₁, b₁, i₁, r₁⟩ : Landing) ≡ ⟨l₁, b, i₂, r₂⟩) hb
        (Identity.transport
          (fun i => (⟨l₁, b₁, i₁, r₁⟩ : Landing) ≡ ⟨l₁, b₁, i, r₂⟩) hi
          (Identity.transport
            (fun r => (⟨l₁, b₁, i₁, r₁⟩ : Landing) ≡ ⟨l₁, b₁, i₁, r⟩) hr .refl)))

/-- The map of a list with its first element moved to its end. -/
private theorem rotateOnce_map_eq {α β : Type} (f : α → β) : ∀ (xs : List α),
    rotateOnce (xs.map f) = (rotateOnce xs).map f
  | [] => rfl
  | x :: t => (map_append_eq f t [x]).symm

/-- The map of the two parts of a list at an index, the second part first, has the length of
the list. -/
private theorem length_map_drop_take {α β : Type} (f : α → β) (k : Nat) (xs : List α) :
    ((xs.drop k ++ xs.take k).map f).length = xs.length :=
  (length_map_eq f _).trans
    ((length_append_add _ _).trans (length_drop_add_length_take k xs))

/-- The number of the code points of a list of opcodes. -/
private def lengthPlainPoints : (c : List Opcode) → (plainPoints c).length ≡ 0 + c.length
  | [] => .refl
  | _ :: c => Identity.cong (· + 1) (lengthPlainPoints c)

/-- The length of a list of code points with the code points of a list of opcodes after it. -/
private def lengthAppendPlainPoints (c : List Opcode) :
    (before : List (Point evmTarget EvmLabel)) →
      (before ++ plainPoints c).length ≡ before.length + c.length
  | [] => lengthPlainPoints c
  | _ :: before =>
      (Identity.cong (· + 1) (lengthAppendPlainPoints c before)).trans
        (succAdd before.length c.length).symm

/-- The two parts of a split are the first `k` elements and the remaining elements, as an
identity. -/
private def splitAtEq {α : Type} : (k : Nat) → (xs : List α) →
    WiringDiagram.splitAt k xs ≡ (xs.take k, xs.drop k)
  | 0, _ => .refl
  | _ + 1, [] => .refl
  | k + 1, x :: xs =>
    Identity.cong (fun p : List α × List α => (x :: p.1, p.2)) (splitAtEq k xs)

/-! ### The `SWAP` of a jump to shared code -/

/-- The code of the `SWAP` below no word is empty. -/
private theorem swapUnder_zero {sw : List Opcode} (h : swapUnder 0 = some sw) : sw = [] := by
  cases h
  rfl

/-- The `SWAP` below `a + 1` words is `SWAP(a + 1)`, for `a` below 16. -/
private theorem swapUnder_succ {a : Nat} {sw : List Opcode} (h : swapUnder (a + 1) = some sw) :
    ∃ hlt : a < 16, sw = [.swap ⟨a, hlt⟩] := by
  have h' : (match swapOpcode a with
    | none => none
    | some d => some [d]) = some sw := h
  cases hso : swapOpcode a with
  | none =>
    rw [hso] at h'
    cases h'
  | some d =>
    rw [hso] at h'
    cases h'
    exact (swapOpcode_eq_some hso).elim fun hlt hd => ⟨hlt, congrArg (fun o => [o]) hd⟩

/-! ### The values of a route -/

/-- A route with a result has the destination of the result, and the pull of its sources gives
the values of the result. -/
private theorem routeVals_parts {α : Type} {r : WireRoute} {vals vs : List α} {d : Dest}
    (h : WiringDiagram.routeVals r vals = some (d, vs)) :
    r.dest = d ∧ PolyMap.pullPorts r.portSrc vals = some vs := by
  unfold WiringDiagram.routeVals at h
  cases hp : PolyMap.pullPorts r.portSrc vals with
  | none =>
    rw [hp] at h
    cases h
  | some ws =>
    rw [hp] at h
    cases h
    exact ⟨rfl, rfl⟩

/-! ### Routes and landings in the bytecode -/

section Routes

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}

/-- The stack at a landing with the values `vals`: the other values on top of the bypass
values, and for a box with shared code the address of the label after the box between them. -/
def landingStack (enc : Tagged Val → Nat) (addr : EvmLabel → Nat) (lg : Landing)
    (vals : List (Tagged Val)) : List Nat :=
  match lg.ret with
  | none => (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
  | some ℓ => (vals.drop lg.bypass).map enc ++ addr ℓ :: (vals.take lg.bypass).map enc

/-- The stack before the jump to a landing with the values `vals`. -/
def jumpStack (enc : Tagged Val → Nat) (lg : Landing) (vals : List (Tagged Val)) : List Nat :=
  match lg.ret with
  | none => (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
  | some _ => rotateOnce ((vals.drop lg.bypass).map enc) ++ (vals.take lg.bypass).map enc

/-- The outcome `out` of the bytecode `b` is at the configuration `cfg` of the diagram: the
start of the code point after the binder of the label of the landing of its destination, with
the stack of the landing, the memory `mem`, and a heap related to the state. -/
structure Sim (w : WiringDiagram S) (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Type) (addr : EvmLabel → Nat) {ψ₁ ψ₂ : List Entry}
    {K : Intf EvmLabel} (b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K) (mem : List Nat)
    (cfg : WiringDiagram.Config Val Part)
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) : Type where
  /-- The landing of the destination. -/
  lg : Landing
  /-- The code points before the binder of the label of the landing. -/
  before : List (Point evmTarget EvmLabel)
  /-- The heap of the outcome. -/
  heap : Heap Nat Nat
  /-- The destination has the landing `lg`. -/
  landing_eq : landing w cfg.dest = some lg
  /-- The values are the bypass values and the other values of the landing. -/
  length_eq : cfg.vals.length = lg.bypass + lg.ins
  /-- The bytecode binds the label of the landing after the code points `before`. -/
  split : ∃ after, b.listing = before ++ .label lg.label :: after
  /-- The outcome is the start of the code point after the binder, with the stack of the
  landing. -/
  out_eq : out ≡ Chain.start b (before.length + 1)
    ((landingStack enc addr lg cfg.vals, mem), heap)
  /-- The heap is related to the state. -/
  rel : Rel cfg.state heap

/-- The code of each box of a diagram is a part of the bytecode `b`, after code points that
are data, and `b` binds the label of the exit. The bytecode has no import and binds no label
two times, and the address of each of its binders is below `2 ^ 16` and is the address of no
other binder. -/
structure BoxesAt (ops : OpCode S) (w : WiringDiagram S) (addr : EvmLabel → Nat)
    {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} (b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K) :
    Type where
  /-- The bytecode has no import. -/
  closed : K.imp = []
  /-- The bytecode binds no label two times. -/
  nodup : (binders b.listing).Nodup
  /-- The address of each binder is below `2 ^ 16`. -/
  bound : ∀ ℓ ∈ binders b.listing, addr ℓ < 2 ^ 16
  /-- The address of each binder is the address of no other binder. -/
  inj : ∀ ℓ ∈ binders b.listing, ∀ ℓ' ∈ binders b.listing, addr ℓ' = addr ℓ → ℓ' = ℓ
  /-- The code of a box, and the code points of the bytecode before it. -/
  box : (i : Nat) → (bspec : BoxSpec S) → nth? w.boxes i = some bspec →
    (before : List (Point evmTarget EvmLabel)) ×' (c : List (Point evmTarget EvmLabel)) ×'
      (lowerBox ops w i bspec = some c ∧ PointsAt b.listing before c)
  /-- The code points of the bytecode before the binder of the label of the exit. -/
  exit : (before : List (Point evmTarget EvmLabel)) ×'
    (∃ after, b.listing = before ++ .label (exitLabel w) :: after)

variable {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat} {ψ₁ ψ₂ : List Entry}
  {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {mem : List Nat}

/-- The landing of a destination at a box is the landing of the bypass case of the box, and a
destination at no box has no landing. -/
theorem EvmLower.landing_box (w : WiringDiagram S) (i m c : Nat) :
    landing w (.box i m c) =
      match nth? w.boxes i with
      | none => none
      | some bspec => boxLanding i m bspec :=
  rfl

/-- The code of a bypass case of a branch box in the bytecode: the code points before the case,
the routes after the box, and the code of the route of each flag. -/
def BoxesAt.branch_entry (ctx : BoxesAt ops w addr b) {i m : Nat}
    {bspec : BoxSpec S} {boolTy : Ty} {B : List Ty} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .branch boolTy) (hB : nth? bspec.bypass m = some B) :
    (before : List (Point evmTarget EvmLabel)) ×' (routes : List (Option WireRoute)) ×'
      (tT : List (Point evmTarget EvmLabel)) ×' (tF : List (Point evmTarget EvmLabel)) ×'
      (nth? w.afterBox i = some routes ∧ B.length + 2 ≤ 1024 ∧
        transferAt w B.length 0 routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT ∧
        transferAt w B.length 0 routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF ∧
        PointsAt b.listing before
          (.label (boxLabel i m (1 + B.length)) :: .jump .iftrue (takenLabel i m B.length) ::
            (tF ++ .label (takenLabel i m B.length) :: tT))) :=
  match ctx.box i bspec hbox with
  | ⟨before, c, hc⟩ =>
    match hr : nth? w.afterBox i with
    | none => False.elim (by
        have h := hc.1
        unfold lowerBox at h
        rw [hr] at h
        cases h)
    | some routes =>
      have hcases : concatCases (branchCase w i boolTy routes) 0 bspec.bypass = some c := by
        have h := hc.1
        unfold lowerBox at h
        rw [hr, hkind] at h
        exact h
      match concatCases_nth hcases hB with
      | ⟨X, c', Y, hX⟩ =>
        match branchCase_eq_some (m := m) (Nat.zero_add m ▸ hX.2) with
        | ⟨tT, tF, hparts⟩ => ⟨before ++ X, routes, tT, tF, by
            have hP := hc.2
            rw [hX.1, hparts.2.2.2] at hP
            exact ⟨rfl, hparts.1, hparts.2.1, hparts.2.2.1, hP.middle⟩⟩

/-- The code of an operation box with one bypass case in the bytecode: the code points before
the box, the routes after the box, and the code of its route. -/
def BoxesAt.op_single_entry (ctx : BoxesAt ops w addr b) {i : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B : List Ty} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .op o) (hby : bspec.bypass = [B]) :
    (before : List (Point evmTarget EvmLabel)) ×' (routes : List (Option WireRoute)) ×'
      (tc : List (Point evmTarget EvmLabel)) ×'
      (nth? w.afterBox i = some routes ∧
        (S.inVals o).length + ops.extra o + B.length ≤ 1024 ∧
        transferAt w B.length (S.outVals o).length routes
          (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) = some tc ∧
        PointsAt b.listing before
          (.label (boxLabel i 0 ((S.inVals o).length + B.length)) ::
            (ops.code o (Entry.words B.length) (.inner i) ++ tc))) :=
  match ctx.box i bspec hbox with
  | ⟨before, c, hc⟩ =>
    match hr : nth? w.afterBox i with
    | none => False.elim (by
        have h := hc.1
        unfold lowerBox at h
        rw [hr] at h
        cases h)
    | some routes =>
      have hcode : opBoxCode ops w i o B routes = some c := by
        have h := hc.1
        unfold lowerBox at h
        rw [hr, hkind, hby] at h
        exact h
      match opBoxCode_eq_some hcode with
      | ⟨tc, hparts⟩ => ⟨before, routes, tc, by
          have hP := hc.2
          rw [hparts.2.2] at hP
          exact ⟨rfl, hparts.1, hparts.2.1, hP⟩⟩

/-- The code of an operation box with shared code in the bytecode, for the bypass case `m`: the
code points before the shared code, the code points before the code after the box for the
case, the routes after the box, the return of the shared code, and the code of the route of the
case. -/
def BoxesAt.op_shared_entry (ctx : BoxesAt ops w addr b) {i m : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B B₀ B₁ : List Ty} {Bs : List (List Ty)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hby : bspec.bypass = B₀ :: B₁ :: Bs) (hB : nth? bspec.bypass m = some B) :
    (before : List (Point evmTarget EvmLabel)) ×' (before' : List (Point evmTarget EvmLabel)) ×'
      (routes : List (Option WireRoute)) ×' (rc : List (Point evmTarget EvmLabel)) ×'
      (tc : List (Point evmTarget EvmLabel)) ×'
      (nth? w.afterBox i = some routes ∧
        (S.inVals o).length + ops.extra o + (B₀.length + 1) ≤ 1024 ∧
        returnCode (afterLabels i ((S.outVals o).length + B₀.length) 0 (B₀ :: B₁ :: Bs))
          (S.outVals o).length = some rc ∧ B.length = B₀.length ∧
        transferAt w B₀.length (S.outVals o).length routes
          (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) = some tc ∧
        PointsAt b.listing before
          (.label (sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length)
              B₀.length) ::
            (ops.code o (.ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length)
              (.inner i) ++ rc)) ∧
        PointsAt b.listing before'
          (.label (afterLabel i m ((S.outVals o).length + B₀.length)) :: tc)) :=
  match ctx.box i bspec hbox with
  | ⟨before, c, hc⟩ =>
    match hr : nth? w.afterBox i with
    | none => False.elim (by
        have h := hc.1
        unfold lowerBox at h
        rw [hr] at h
        cases h)
    | some routes =>
      have hcode : sharedBoxCode ops w i o B₀.length (B₀ :: B₁ :: Bs) routes = some c := by
        have h := hc.1
        unfold lowerBox at h
        rw [hr, hkind, hby] at h
        exact h
      match sharedBoxCode_eq_some hcode with
      | ⟨rc, ac, hshared⟩ =>
        match concatCases_nth hshared.2.2.1 (hby ▸ hB) with
        | ⟨X, c', Y, hX⟩ =>
          match afterCase_eq_some (m := m) (Nat.zero_add m ▸ hX.2) with
          | ⟨tc, hafter⟩ =>
            ⟨before,
              before ++ (.label (sharedLabel i (S.inVals o).length
                  ((S.outVals o).length + B₀.length) B₀.length) ::
                (ops.code o (.ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length)
                  (.inner i) ++ (rc ++ X))),
              routes, rc, tc, by
                have hP := hc.2
                rw [hshared.2.2.2, hX.1, hafter.2.2] at hP
                refine ⟨rfl, hshared.1, hshared.2.1, hafter.1, hafter.2.1, ?_, ?_⟩
                · refine PointsAt.left (g := X ++
                    Point.label (afterLabel i m ((S.outVals o).length + B₀.length)) :: tc ++ Y) ?_
                  rw [List.cons_append, list_append_assoc]
                  exact hP
                · refine PointsAt.middle (y := Y) ?_
                  rw [List.cons_append, List.cons_append, list_append_assoc, list_append_assoc,
                    list_append_assoc]
                  rw [list_append_assoc] at hP
                  exact hP⟩

/-- The code points of the bytecode before the binder of the label after a box with shared
code, for a landing with this label. -/
def BoxesAt.return_split (ctx : BoxesAt ops w addr b) {d : Dest} {lg : Landing} {ℓ : EvmLabel}
    (h : landing w d = some lg) (hret : lg.ret = some ℓ) :
    (a' : List (Point evmTarget EvmLabel)) ×' ∃ c, b.listing = a' ++ .label ℓ :: c :=
  match d, h with
  | .exit 0, h => False.elim (by
      cases h
      cases hret)
  | .exit (_ + 1), h => False.elim (by cases h)
  | .box i m _, h =>
    match hbx : nth? w.boxes i with
    | none => False.elim (by
        rw [landing_box, hbx] at h
        cases h)
    | some bspec =>
      have hlg : boxLanding i m bspec = some lg := by
        rw [landing_box, hbx] at h
        exact h
      match hkind : bspec.kind with
      | .branch boolTy => False.elim (by
          rw [(boxLanding_branch hkind hlg).2.2] at hret
          cases hret)
      | .op o =>
        match boxLanding_op hkind hlg with
        | ⟨_, _, .inl ⟨_, hone⟩⟩ => False.elim (by
            rw [hone.2] at hret
            cases hret)
        | ⟨_, hB, .inr ⟨_, _, _, hmore⟩⟩ =>
          match ctx.op_shared_entry hbx hkind hmore.1 hB with
          | ⟨_, before', _, _, _, hparts⟩ => ⟨before', by
              rw [hmore.2] at hret
              cases hret
              exact hparts.2.2.2.2.2.2.head⟩

/-- The code points of the bytecode before the binder of the label of a landing. The bytecode
binds the label after a box with shared code. -/
def BoxesAt.landing_split (ctx : BoxesAt ops w addr b) {d : Dest} {lg : Landing}
    (h : landing w d = some lg) :
    (a : List (Point evmTarget EvmLabel)) ×'
      ((∃ c, b.listing = a ++ .label lg.label :: c) ∧
        ∀ ℓ, lg.ret = some ℓ → ℓ ∈ binders b.listing) :=
  have hret : ∀ ℓ, lg.ret = some ℓ → ℓ ∈ binders b.listing := fun _ hℓ =>
    (ctx.return_split h hℓ).2.elim fun _ hc => mem_binders_of_split hc
  match d, h with
  | .exit 0, h => ⟨ctx.exit.1, by
      cases h
      exact ctx.exit.2, hret⟩
  | .exit (_ + 1), h => False.elim (by cases h)
  | .box i m _, h =>
    match hbx : nth? w.boxes i with
    | none => False.elim (by
        rw [landing_box, hbx] at h
        cases h)
    | some bspec =>
      have hlg : boxLanding i m bspec = some lg := by
        rw [landing_box, hbx] at h
        exact h
      match hkind : bspec.kind with
      | .branch boolTy =>
        match boxLanding_branch hkind hlg with
        | ⟨_, hB⟩ =>
          match ctx.branch_entry hbx hkind hB.1 with
          | ⟨before, _, _, _, hparts⟩ => ⟨before, by
              rw [hB.2]
              exact hparts.2.2.2.2.head, hret⟩
      | .op o =>
        match boxLanding_op hkind hlg with
        | ⟨_, _, .inl ⟨_, hone⟩⟩ =>
          match ctx.op_single_entry hbx hkind hone.1 with
          | ⟨before, _, _, hparts⟩ => ⟨before, by
              rw [hone.2]
              exact hparts.2.2.2.head, hret⟩
        | ⟨_, hB, .inr ⟨_, _, _, hmore⟩⟩ =>
          match ctx.op_shared_entry hbx hkind hmore.1 hB with
          | ⟨before, _, _, _, _, hparts⟩ => ⟨before, by
              rw [hmore.2]
              exact hparts.2.2.2.2.2.1.head, hret⟩

/-- A return point with the address of its reference `ℓ` on the stack goes to the code point
after the binder of `ℓ`. -/
def BoxesAt.goes_return (ctx : BoxesAt ops w addr b) {ℓs : List EvmLabel} {ℓ : EvmLabel}
    {before f a : List (Point evmTarget EvmLabel)} {st : List Nat} {h : Heap Nat Nat}
    (hP : PointsAt b.listing before (.ret .jump ℓs :: f))
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (hmem : ℓ ∈ ℓs) :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((addr ℓ :: st, mem), h))
      (Chain.start b (a.length + 1) ((st, mem), h)) :=
  hP.goes_return ctx.closed ctx.nodup hℓ hmem fun ℓ' hℓ' =>
    ctx.inj ℓ (hℓ.elim fun _ hc => mem_binders_of_split hc) ℓ'
      (hP.head.elim fun _ hl =>
        b.references_closed ctx.closed (mem_references_ret hℓ' hl))

/-- The words at the sources of a route, in the order of a landing, are the stack before the
jump to the landing. -/
theorem gather_order {lg : Landing} {vals : List (Tagged Val)} {Lm P : List Nat}
    (h : vals.map enc = gather Lm P) : gather Lm (lg.order P) = jumpStack enc lg vals := by
  have h' : vals.map enc = P.map (fun i => nthD Lm i 0) := h
  unfold Landing.order jumpStack
  cases lg.ret with
  | none =>
    show (P.drop lg.bypass ++ P.take lg.bypass).map (fun i => nthD Lm i 0) =
      (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
    rw [map_append_eq, map_append_eq, map_drop_eq, map_take_eq, map_drop_eq, map_take_eq, h']
  | some _ =>
    show (rotateOnce (P.drop lg.bypass) ++ P.take lg.bypass).map (fun i => nthD Lm i 0) =
      rotateOnce ((vals.drop lg.bypass).map enc) ++ (vals.take lg.bypass).map enc
    rw [map_append_eq, ← rotateOnce_map_eq, map_drop_eq, map_take_eq, map_drop_eq, map_take_eq,
      h']

/-- The words of the stack `outs ++ byp` at the stack indices of the sources of a route, in the
order of a landing, are the stack before the jump to the landing with the values of the
route. -/
theorem gather_route {lg : Landing} {byp outs vals : List (Tagged Val)} {P : List Nat}
    (hpull : PolyMap.pullPorts P (byp ++ outs) = some vals) :
    gather ((outs ++ byp).map enc) ((lg.order P).map (stackIndex byp.length outs.length)) =
      jumpStack enc lg vals := by
  have hvals := pullPorts_gather enc hpull
  have hrange : ∀ i ∈ lg.order P, i < (byp.map enc).length + (outs.map enc).length := by
    intro i hi
    have hlt := hvals.2 i (Landing.mem_order hi)
    rw [length_append_add] at hlt
    rw [length_map_eq, length_map_eq]
    exact hlt
  have hg := gather_stackIndex (byp.map enc) (outs.map enc) hrange
  rw [length_map_eq, length_map_eq, ← map_append_eq, ← map_append_eq] at hg
  exact hg.trans (gather_order hvals.1)

/-- The jump to shared code with the inputs `X` on top of the bypass words `Y`, the first
input at the end of the inputs: the push of the address of the label `ℓ`, the `SWAP` that puts
the address below the inputs, and the jump to the label of the shared code. -/
def PointsAt.goes_sharedJump {ℓ label : EvmLabel} {sw : List Opcode}
    {before a : List (Point evmTarget EvmLabel)} {X : List Nat}
    (hP : PointsAt b.listing before
      (.jump .pushLabel ℓ :: (plainPoints sw ++ [.jump .goto label])))
    (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    (hsw : swapUnder X.length = some sw) (hℓ : ∃ c, b.listing = a ++ .label label :: c)
    (ha : addr ℓ < 2 ^ 16) {Y : List Nat} (hb : (X ++ Y).length + 2 ≤ 1024)
    {h : Heap Nat Nat} :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((rotateOnce X ++ Y, mem), h))
      (Chain.start b (a.length + 1) ((X ++ addr ℓ :: Y, mem), h)) :=
  match X, hsw, hb with
  | [], hsw, hb =>
    have hP' : PointsAt b.listing before
        [Point.jump EvmJump.pushLabel ℓ, Point.jump EvmJump.goto label] := by
      rw [swapUnder_zero hsw] at hP
      exact hP
    Bytecode.Goes.trans (hP'.goes_pushLabel (st := Y) ha (Nat.le_of_succ_le hb))
      (Identity.transport
        (fun n => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b n ((addr ℓ :: Y, mem), h))
          (Chain.start b (a.length + 1) ((addr ℓ :: Y, mem), h)))
        (lengthAppendSingle (Point.jump EvmJump.pushLabel ℓ) before)
        (hP'.tail.goes_goto closed hn hℓ hb))
  | x :: t, hsw, hb =>
    have hlt : t.length < 16 := (swapUnder_succ hsw).elim fun hlt _ => hlt
    have hP' : PointsAt b.listing before
        [Point.jump EvmJump.pushLabel ℓ, Point.plain (Opcode.swap ⟨t.length, hlt⟩),
          Point.jump EvmJump.goto label] :=
      (swapUnder_succ hsw).elim fun _ hs => by
        rw [hs] at hP
        exact hP
    have hb₁ : (t ++ x :: Y).length + 1 ≤ 1024 := by
      rw [length_append_cons_eq]
      exact Nat.le_of_succ_le hb
    have hb₂ : (t ++ addr ℓ :: Y).length + 1 + 1 ≤ 1024 := by
      rw [length_append_cons_eq]
      exact hb
    Identity.transport
      (fun st => Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length ((st, mem), h))
        (Chain.start b (a.length + 1) ((x :: (t ++ addr ℓ :: Y), mem), h)))
      (appendSingleAppend x Y t).symm
      (Bytecode.Goes.trans (hP'.goes_pushLabel (st := t ++ x :: Y) ha hb₁)
        (Identity.transport
          (fun n => Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b n ((addr ℓ :: (t ++ x :: Y), mem), h))
            (Chain.start b (a.length + 1) ((x :: (t ++ addr ℓ :: Y), mem), h)))
          (lengthAppendSingle (Point.jump EvmJump.pushLabel ℓ) before)
          (Bytecode.Goes.trans
            (hP'.tail.goes_swap ⟨t.length, hlt⟩ (exchange_append (addr ℓ) t x Y)
              (Nat.le_of_succ_le hb₂))
            (Identity.transport
              (fun n => Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b n ((x :: (t ++ addr ℓ :: Y), mem), h))
                (Chain.start b (a.length + 1) ((x :: (t ++ addr ℓ :: Y), mem), h)))
              (lengthAppendSingle (Point.plain (Opcode.swap ⟨t.length, hlt⟩))
                (before ++ [Point.jump EvmJump.pushLabel ℓ]))
              (hP'.tail.tail.goes_goto closed hn hℓ hb₂)))))

/-- The jump to a landing: from the stack before the jump to the stack of the landing, at the
code point after the binder of its label. -/
def EvmLower.Landing.jump_goes (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {lg : Landing} {jc before a : List (Point evmTarget EvmLabel)}
    (hj : lg.jump = some jc) (hP : PointsAt b.listing before jc)
    (hℓ : ∃ c, b.listing = a ++ .label lg.label :: c)
    (hret : ∀ ℓ, lg.ret = some ℓ → addr ℓ < 2 ^ 16) {vals : List (Tagged Val)}
    (hlen : vals.length = lg.bypass + lg.ins) (hb : vals.length + 2 ≤ 1024)
    {h : Heap Nat Nat} :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((jumpStack enc lg vals, mem), h))
      (Chain.start b (a.length + 1) ((landingStack enc addr lg vals, mem), h)) :=
  match lg, hj, hℓ, hret, hlen with
  | ⟨label, bypass, _, none⟩, hj, hℓ, _, _ =>
    have hP' : PointsAt b.listing before [Point.jump EvmJump.goto label] := by
      cases hj
      exact hP
    hP'.goes_goto (st := (vals.drop bypass ++ vals.take bypass).map enc) closed hn hℓ (by
      rw [length_map_drop_take]
      exact Nat.le_of_succ_le hb)
  | ⟨label, bypass, ins, some ℓ⟩, hj, hℓ, hret, hlen =>
    have hj' : (match swapUnder ins with
        | none => none
        | some sw => some (Point.jump EvmJump.pushLabel ℓ ::
            (plainPoints sw ++ [Point.jump EvmJump.goto label]))) = some jc := hj
    match hsw : swapUnder ins with
    | none => False.elim (by
        rw [hsw] at hj'
        cases hj')
    | some sw =>
      have hP' : PointsAt b.listing before
          (Point.jump EvmJump.pushLabel ℓ ::
            (plainPoints sw ++ [Point.jump EvmJump.goto label])) := by
        rw [hsw] at hj'
        cases hj'
        exact hP
      hP'.goes_sharedJump (X := (vals.drop bypass).map enc) (Y := (vals.take bypass).map enc)
        closed hn
        ((congrArg swapUnder
          ((length_map_eq enc _).trans (length_drop_of_add bypass vals hlen))).trans hsw)
        hℓ (hret ℓ rfl) (by
          rw [← map_append_eq, length_map_drop_take]
          exact hb)

/-- The code of a route takes the bytecode from the stack `outs ++ bypass` to the configuration
at the end of the route: the outcome at the end, the path of steps, and the relation of the
outcome to the configuration. -/
def BoxesAt.transfer_sim (ctx : BoxesAt ops w addr b) {nb q : Nat} {r : WireRoute}
    {tc before : List (Point evmTarget EvmLabel)} (ht : transfer w nb q r = some tc)
    (hP : PointsAt b.listing before tc) {byp outs : List (Tagged Val)} (hnb : byp.length = nb)
    (hq : outs.length = q) {d : Dest} {vals : List (Tagged Val)}
    (hr : WiringDiagram.routeVals r (byp ++ outs) = some (d, vals)) {s : State Part}
    {h : Heap Nat Nat} (hrel : Rel s h) :
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (((outs ++ byp).map enc, mem), h)) out ×
      Sim w enc Rel addr b mem ⟨d, vals, s⟩ out :=
  match transfer_eq_some ht with
  | ⟨lg, sc, jc, hparts⟩ =>
    match ctx.landing_split hparts.1 with
    | ⟨a, hsplit⟩ =>
      have hroute := routeVals_parts hr
      have hvlen : vals.length = r.portSrc.length :=
        (length_map_eq enc vals).symm.trans
          ((congrArg List.length (pullPorts_gather enc hroute.2).1).trans
            (length_map_eq _ r.portSrc))
      have hlen : vals.length = lg.bypass + lg.ins := hvlen.trans hparts.2.1
      have hPs : PointsAt b.listing before (plainPoints sc ++ jc) := by
        rw [hparts.2.2.2.2.2] at hP
        exact hP
      have hstack : gather ((outs ++ byp).map enc)
          ((lg.order r.portSrc).map (stackIndex nb q)) = jumpStack enc lg vals := by
        rw [← hnb, ← hq]
        exact gather_route hroute.2
      ⟨Chain.start b (a.length + 1) ((landingStack enc addr lg vals, mem), h),
        Bytecode.Goes.trans
          (Identity.transport
            (fun st => Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b before.length ((st, mem), h))
              (Chain.start b (before.length + sc.length) ((jumpStack enc lg vals, mem), h)))
            (appendNil ((outs ++ byp).map enc))
            (Identity.transport
              (fun st => Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b before.length (((outs ++ byp).map enc ++ [], mem), h))
                (Chain.start b (before.length + sc.length) ((st, mem), h)))
              ((appendNil _).trans (Identity.ofEq hstack))
              (hPs.goes_shuffle (st := (outs ++ byp).map enc) (rest := []) hparts.2.2.2.1
                (by rw [length_map_eq, length_append_add, hq, hnb, Nat.add_comm])
                (by
                  rw [length_map_eq, Landing.length_order]
                  exact Nat.le_of_succ_le (Nat.le_of_succ_le hparts.2.2.1)))))
          (Identity.transport
            (fun n => Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b n ((jumpStack enc lg vals, mem), h))
              (Chain.start b (a.length + 1) ((landingStack enc addr lg vals, mem), h)))
            (lengthAppendPlainPoints sc before)
            (Landing.jump_goes ctx.closed ctx.nodup hparts.2.2.2.2.1 hPs.right hsplit.1
              (fun ℓ hℓ => ctx.bound ℓ (hsplit.2 ℓ hℓ)) hlen (by
                rw [hvlen]
                exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left _ _) 2)
                  hparts.2.2.1))),
        { lg := lg
          before := a
          heap := h
          landing_eq := by
            show landing w d = some lg
            rw [← hroute.1]
            exact hparts.1
          length_eq := hlen
          split := hsplit.1
          out_eq := .refl
          rel := hrel }⟩

end Routes

/-! ### The typed forms of the listing of a lowered diagram -/

section Listing

variable {Ty Eff : Type} {S : Signature Ty Eff} {Val : Ty → Type} {Part : Eff → Type}
  {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat}
  {l : List (Point evmTarget EvmLabel)} {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
  {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}

/-- The code of each box of a lowered diagram is a part of a typed form of its listing: the
code points before the code of a box are the code of the entry route and the code of the boxes
before it. -/
def boxesAt_of_listing (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    BoxesAt ops w addr b :=
  match lowerDiagram_eq_some hl with
  | ⟨ec, bc, hparts⟩ =>
    { closed := closed
      nodup := by
        rw [hb]
        exact lowerDiagram_binders_nodup hl
      bound := by
        rw [hb]
        exact hbound
      inj := by
        rw [hb]
        exact hinj
      box := fun i _ hbox =>
        match concatCases_nth hparts.2.1 hbox with
        | ⟨X, c, Y, hX⟩ => ⟨ec ++ X, c, Nat.zero_add i ▸ hX.2, Y ++ [.label (exitLabel w)], by
            rw [hb, hparts.2.2.1, hX.1, list_append_assoc, list_append_assoc, list_append_assoc,
              list_append_assoc]⟩
      exit := ⟨ec ++ bc, [], by rw [hb, hparts.2.2.1, list_append_assoc]⟩ }

/-- The code of the entry route takes the bytecode from the input values to the first
configuration of a run: the outcome, the path of steps, and the relation of the outcome to the
configuration. -/
def lowerDiagram_entry_sim (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (ctx : BoxesAt ops w addr b) {inVals : List (Tagged Val)}
    (hin : inVals.length = w.outerIn.portCount 0)
    {r : WireRoute} {d : Dest} {vals : List (Tagged Val)}
    (hentry : nth? w.entry 0 = some (some r))
    (hroute : WiringDiagram.routeVals r inVals = some (d, vals)) {s : State Part}
    {h : Heap Nat Nat} (hrel : Rel s h) {mem : List Nat} :
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b 0 ((inVals.map enc, mem), h)) out ×
      Sim w enc Rel addr b mem ⟨d, vals, s⟩ out :=
  match lowerDiagram_eq_some hl with
  | ⟨ec, bc, hparts⟩ =>
    have htr : transfer w 0 (w.outerIn.portCount 0) r = some ec := by
      have hec := hparts.1
      unfold transferAt at hec
      rw [hentry] at hec
      exact hec
    have hP : PointsAt b.listing [] ec := ⟨bc ++ [.label (exitLabel w)], by
      rw [hb, hparts.2.2.1]
      rfl⟩
    match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem) (byp := [])
        (outs := inVals) htr hP rfl hin hroute hrel with
    | ⟨out, g, sim⟩ =>
      ⟨out,
        Identity.transport
          (fun st => Bytecode.Goes addr (evmSemantics cd) b (Chain.start b 0 ((st, mem), h)) out)
          (Identity.cong (List.map enc) (appendNil inVals)) g,
        sim⟩

end Listing

/-! ### Decomposition of `WiringDiagram.step` -/

section StepView

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

open WiringDiagram (Config End BoxEnd routeConfig entryConfig follow branchStep kindStep boxStep
  step Stepped Run)

/-- A route configuration with a result comes from a route and a result of `routeVals`. -/
private def routeConfigSome {vals : List (Tagged Val)} {s : State Part}
    {o₀ : Option (Option WireRoute)} {c : Config Val Part} :
    (o : Option (Option WireRoute)) → o₀ ≡ o → routeConfig vals s o ≡ some c →
      (rt : WireRoute) × (o₀ ≡ some (some rt)) ×
        (d' : Dest) × (vals' : List (Tagged Val)) ×
        (WiringDiagram.routeVals rt vals ≡ some (d', vals')) ×
        (c ≡ ⟨d', vals', s⟩)
  | none, _, p => (Identity.noneNotSome p).elim
  | some none, _, p => (Identity.noneNotSome p).elim
  | some (some rt), ho, p =>
    let found := optionMapSome (WiringDiagram.routeVals rt vals) p
    ⟨rt, ho, found.1.1, found.1.2, found.2.1, found.2.2.symm⟩

/-- Unpacks an optional list with `[]` as default. -/
private def optList {α : Type} : Option (List α) → List α
  | some xs => xs
  | none => []

/-- Relates `nthD` with default `[]` to `optList`. -/
private def nthD_eq_optList {α : Type} (xss : List (List α)) (i : Nat) :
    nthD xss i [] ≡ optList (nth? xss i) := by
  unfold nthD optList
  cases nth? xss i with
  | none => exact .refl
  | some _ => exact .refl

/-- The step after a box at an output case comes from the box's route table, the route of that
case, and a result of `routeVals`. -/
private def followSome {routesOpt : Option (List (Option WireRoute))} {q : Nat}
    {vals : List (Tagged Val)} {s : State Part} {r : End Val Part ⊕ Config Val Part} :
    (o : Option (List (Option WireRoute))) → routesOpt ≡ o →
      follow (optList o) (some (q, vals, s)) ≡ some r →
        (routes : List (Option WireRoute)) × (routesOpt ≡ some routes) ×
          (rt : WireRoute) × (nth? routes q ≡ some (some rt)) ×
          (d' : Dest) × (vals' : List (Tagged Val)) ×
          (WiringDiagram.routeVals rt vals ≡ some (d', vals')) ×
          (r ≡ .inr ⟨d', vals', s⟩)
  | none, _, p => (Identity.noneNotSome p).elim
  | some routes, ho, p =>
    let mapped := optionMapSome (routeConfig vals s (nth? routes q)) p
    let routed := routeConfigSome (nth? routes q) .refl mapped.2.1
    ⟨routes, ho, routed.1, routed.2.1, routed.2.2.1, routed.2.2.2.1, routed.2.2.2.2.1,
      mapped.2.2.symm.trans (Identity.cong Sum.inr routed.2.2.2.2.2)⟩

/-- A `boxStep` with a result comes from a box lookup and a `kindStep` result. -/
private def boxStepSome (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool) (m : Nat)
    (vals : List (Tagged Val)) (s : State Part) {o₀ : Option (BoxSpec S)} {be : BoxEnd Val Part} :
    (o : Option (BoxSpec S)) → o₀ ≡ o → boxStep sem asBool m vals s o ≡ some be →
      (bspec : BoxSpec S) × (o₀ ≡ some bspec) ×
        (kindStep sem asBool m (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s bspec.kind ≡ some be)
  | none, _, p => (Identity.noneNotSome p).elim
  | some bspec, ho, p => ⟨bspec, ho, p⟩

/-- A `branchStep` with a result has one input value and a Boolean from `asBool`. -/
private def branchStepSome (asBool : Tagged Val → Option Bool) (idx : Nat → Nat)
    (bypass : List (Tagged Val)) (s : State Part) {ins₀ : List (Tagged Val)}
    {be : BoxEnd Val Part} :
    (ins : List (Tagged Val)) → ins₀ ≡ ins → branchStep asBool idx bypass s ins ≡ some be →
      (v : Tagged Val) × (ins₀ ≡ [v]) × (bv : Bool) × (asBool v ≡ some bv) ×
        (be ≡ some (idx (if bv then 0 else 1), bypass, s))
  | [], _, p => (Identity.noneNotSome p).elim
  | [v], hins, p =>
    let found := optionMapSome (asBool v) p
    ⟨v, hins, found.1, found.2.1, found.2.2.symm⟩
  | _ :: _ :: _, _, p => (Identity.noneNotSome p).elim

/-- The four ways `WiringDiagram.step sem asBool w c ≡ some r` can hold, carrying all lookups,
operation outcomes, and route results as data. -/
inductive StepView (sem : OpSem S Val Part) (asBool : Tagged Val → Option Bool)
    (w : WiringDiagram S) (c : Config Val Part) (r : End Val Part ⊕ Config Val Part) : Type where
  /-- An exit configuration ends the run at its exit. -/
  | exit (k : Nat) (vals : List (Tagged Val)) (s : State Part)
      (hc : c ≡ ⟨.exit k, vals, s⟩)
      (hr : r ≡ .inl (.inr (k, vals, s)))
  /-- An operation box whose operation stops ends the run with `.stop`. -/
  | opStop (i m k : Nat) (vals : List (Tagged Val)) (s : State Part)
      (bspec : BoxSpec S) (o : S.Op)
      (hc : c ≡ ⟨.box i m k, vals, s⟩)
      (hbox : nth? w.boxes i ≡ some bspec)
      (hkind : bspec.kind ≡ .op o)
      (hstop : sem.stepOutcome o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s ≡
        .stop)
      (hr : r ≡ .inl (.inl .stop))
  /-- An operation box whose operation succeeds follows the route after the box. -/
  | opNext (i m k : Nat) (vals : List (Tagged Val)) (s : State Part)
      (bspec : BoxSpec S) (routes : List (Option WireRoute)) (o : S.Op)
      (outs : List (Tagged Val)) (s' : State Part)
      (rt : WireRoute) (d' : Dest) (vals' : List (Tagged Val))
      (hc : c ≡ ⟨.box i m k, vals, s⟩)
      (hbox : nth? w.boxes i ≡ some bspec)
      (hroutes : nth? w.afterBox i ≡ some routes)
      (hkind : bspec.kind ≡ .op o)
      (hout : sem.stepOutcome o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s ≡
        .ok (outs, s'))
      (hroute : nth? routes (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) ≡
        some (some rt))
      (hnext : WiringDiagram.routeVals rt
        ((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs) ≡ some (d', vals'))
      (hr : r ≡ .inr ⟨d', vals', s'⟩)
  /-- A branch box inspects its single Boolean input and follows the route of its case. -/
  | branchNext (i m k : Nat) (vals : List (Tagged Val)) (s : State Part)
      (bspec : BoxSpec S) (routes : List (Option WireRoute)) (boolTy : Ty)
      (v : Tagged Val) (bv : Bool) (rt : WireRoute) (d' : Dest) (vals' : List (Tagged Val))
      (hc : c ≡ ⟨.box i m k, vals, s⟩)
      (hbox : nth? w.boxes i ≡ some bspec)
      (hroutes : nth? w.afterBox i ≡ some routes)
      (hkind : bspec.kind ≡ .branch boolTy)
      (hin : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 ≡ [v])
      (hbool : asBool v ≡ some bv)
      (hroute : nth? routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m (if bv then 0 else 1)) ≡
        some (some rt))
      (hnext : WiringDiagram.routeVals rt
        (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ≡ some (d', vals'))
      (hr : r ≡ .inr ⟨d', vals', s⟩)

/-- Decomposition of the outcome of an operation inside `kindStep`. -/
private def opOutcomeView {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} {i m k : Nat} {vals : List (Tagged Val)} {s : State Part}
    {bspec : BoxSpec S} {o : S.Op} {be : BoxEnd Val Part} {r : End Val Part ⊕ Config Val Part}
    (hbox : nth? w.boxes i ≡ some bspec) (hkind : bspec.kind ≡ .op o)
    (hfollow : follow (nthD w.afterBox i []) be ≡ some r) :
    (out : Outcome (List (Tagged Val) × State Part)) →
      sem.stepOutcome o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s ≡ out →
      (match out with
        | .ok res =>
          some (some (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0,
            (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ res.1, res.2))
        | .stop => some none
        | .fault => none) ≡ some be →
      StepView sem asBool w ⟨.box i m k, vals, s⟩ r
  | .ok (outs, s'), hout, hbe =>
    let hfollow₁ : follow (nthD w.afterBox i [])
        (some (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0,
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs, s')) ≡ some r :=
      Identity.transport (fun x => follow (nthD w.afterBox i []) x ≡ some r)
        (Identity.someInject hbe).symm hfollow
    let hfollow' : follow (optList (nth? w.afterBox i))
        (some (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0,
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs, s')) ≡ some r :=
      Identity.transport (fun rs => follow rs _ ≡ some r) (nthD_eq_optList w.afterBox i) hfollow₁
    let fl := followSome (nth? w.afterBox i) .refl hfollow'
    .opNext i m k vals s bspec fl.1 o outs s' fl.2.2.1 fl.2.2.2.2.1 fl.2.2.2.2.2.1
      .refl hbox fl.2.1 hkind hout fl.2.2.2.1 fl.2.2.2.2.2.2.1 fl.2.2.2.2.2.2.2
  | .stop, hstop, hbe =>
    let hfollow' : follow (nthD w.afterBox i []) none ≡ some r :=
      Identity.transport (fun x => follow (nthD w.afterBox i []) x ≡ some r)
        (Identity.someInject hbe).symm hfollow
    .opStop i m k vals s bspec o .refl hbox hkind hstop (Identity.someInject hfollow').symm
  | .fault, _, hbe => (Identity.noneNotSome hbe).elim

/-- Decomposition of `kindStep` + `follow` at a box. -/
private def kindFollowView {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {w : WiringDiagram S} {i m k : Nat} {vals : List (Tagged Val)} {s : State Part}
    {bspec : BoxSpec S} {be : BoxEnd Val Part} {r : End Val Part ⊕ Config Val Part}
    (hbox : nth? w.boxes i ≡ some bspec)
    (hfollow : follow (nthD w.afterBox i []) be ≡ some r) :
    (bk : BoxKind S) → bspec.kind ≡ bk →
      kindStep sem asBool m (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1
        (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s bk ≡ some be →
      StepView sem asBool w ⟨.box i m k, vals, s⟩ r
  | .op o, hkind, hks =>
    opOutcomeView hbox hkind hfollow
      (sem.stepOutcome o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 s) .refl hks
  | .branch boolTy, hkind, hks =>
    let br := branchStepSome asBool
      (fun c => Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m c)
      (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 s
      (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 .refl hks
    let hfollow₁ : follow (nthD w.afterBox i [])
        (some (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m
            (if br.2.2.1 then 0 else 1),
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1, s)) ≡ some r :=
      Identity.transport (fun x => follow (nthD w.afterBox i []) x ≡ some r) br.2.2.2.2 hfollow
    let hfollow' : follow (optList (nth? w.afterBox i))
        (some (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m
            (if br.2.2.1 then 0 else 1),
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1, s)) ≡ some r :=
      Identity.transport (fun rs => follow rs _ ≡ some r) (nthD_eq_optList w.afterBox i) hfollow₁
    let fl := followSome (nth? w.afterBox i) .refl hfollow'
    .branchNext i m k vals s bspec fl.1 boolTy br.1 br.2.2.1 fl.2.2.1 fl.2.2.2.2.1
      fl.2.2.2.2.2.1 .refl hbox fl.2.1 hkind br.2.1 br.2.2.2.1 fl.2.2.2.1
      fl.2.2.2.2.2.2.1 fl.2.2.2.2.2.2.2

/-- Decomposes a step `WiringDiagram.step sem asBool w c ≡ some r` into its `StepView`. -/
def stepView {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {w : WiringDiagram S}
    {r : End Val Part ⊕ Config Val Part} :
    (c : Config Val Part) → step sem asBool w c ≡ some r → StepView sem asBool w c r
  | ⟨.exit k, vals, s⟩, p => .exit k vals s .refl (Identity.someInject p).symm
  | ⟨.box i m _, vals, s⟩, p =>
    let bound := optionBindSome (boxStep sem asBool m vals s (nth? w.boxes i)) p
    let boxed := boxStepSome sem asBool m vals s (nth? w.boxes i) .refl bound.2.1
    kindFollowView boxed.2.1 bound.2.2 boxed.1.kind .refl boxed.2.2

end StepView

/-! ### Operation-box entries and the box-step simulation -/

section Simulation

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type} {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
  {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat} {ψ₁ ψ₂ : List Entry}
  {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {mem : List Nat}

/-- The data at the entry of an operation box in a bytecode: the code points before the
operation, its stack rest, its heap, the stack-depth bound, and the continuation path from the
end of the operation's code through any shared-code return and the route after the box. -/
structure OpEntry (w : WiringDiagram S) (ops : OpCode S) (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Type) (addr : EvmLabel → Nat) (cd : CallData)
    {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} (b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K)
    (mem : List Nat) (i m : Nat) (bspec : BoxSpec S) (o : S.Op)
    (vals : List (Tagged Val)) (s : State Part)
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) : Type where
  /-- Code points before the code of the operation. -/
  before : List (Point evmTarget EvmLabel)
  /-- Stack entries below the operands of the operation. -/
  ψ : List Entry
  /-- Words on the stack below the operands of the operation. -/
  rest : List Nat
  /-- Heap at the entry of the operation. -/
  heap : Heap Nat Nat
  /-- The code of the operation sits at `before` in `b.listing`. -/
  points : PointsAt b.listing before (ops.code o ψ (.inner i))
  /-- The bytecode outcome is at `before.length` with the operands on top of `rest`. -/
  out_eq : out ≡ Chain.start b before.length
    (((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.map enc ++ rest, mem), heap)
  /-- The heap is related to the state. -/
  rel : Rel s heap
  /-- Stack depth bound for the operation. -/
  depth : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.length + ops.extra o +
    rest.length ≤ 1024
  /-- Continuation after the operation produces `outs` and `s'`: the bytecode follows any
  shared-code return and the route after the box to the next simulated configuration. -/
  cont : {routes : List (Option WireRoute)} → {r : WireRoute} → {outs : List (Tagged Val)} →
    {d' : Dest} → {vals' : List (Tagged Val)} → {s' : State Part} → {h' : Heap Nat Nat} →
    nth? w.afterBox i = some routes →
    nth? routes (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) = some (some r) →
    outs.length = (S.outVals o).length →
    WiringDiagram.routeVals r
      ((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs) = some (d', vals') →
    Rel s' h' →
    (out' : Fragment.Out EvmState EvmStop K (Chain.Pos b)) ×
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (before.length + (ops.code o ψ (.inner i)).length)
          ((outs.map enc ++ rest, mem), h'))
        out' ×
      Sim w enc Rel addr b mem ⟨d', vals', s'⟩ out'

/-- Return path from the shared code of an operation box to the code point after the binder of
its bypass case's `afterLabel`, dispatching by the number of outputs `outs` (`0` or `1`). -/
private def sharedReturnGoes (ctx : BoxesAt ops w addr b)
    {ℓs : List EvmLabel} {ℓ : EvmLabel} {before rc a : List (Point evmTarget EvmLabel)}
    {Y : List Nat} {h' : Heap Nat Nat} {q : Nat}
    (hret : PointsAt b.listing before rc) (hrc : returnCode ℓs q = some rc)
    (hℓ : ∃ c, b.listing = a ++ .label ℓ :: c) (hmem : ℓ ∈ ℓs)
    (hY : Y.length + 2 ≤ 1024) :
    (outs : List (Tagged Val)) → outs.length = q →
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length ((outs.map enc ++ addr ℓ :: Y, mem), h'))
        (Chain.start b (a.length + 1) ((outs.map enc ++ Y, mem), h'))
  | [], hq =>
    have hrc' : rc = [.ret .jump ℓs] := by
      rw [← hq] at hrc
      cases hrc
      rfl
    have hret' : PointsAt b.listing before [.ret .jump ℓs] := hrc' ▸ hret
    ctx.goes_return (cd := cd) (mem := mem) (st := Y) hret' hℓ hmem
  | [v], hq =>
    have hrc' : rc = [.plain (.swap ⟨0, by decide⟩), .ret .jump ℓs] := by
      rw [← hq] at hrc
      cases hrc
      rfl
    have hret' : PointsAt b.listing before [.plain (.swap ⟨0, by decide⟩), .ret .jump ℓs] :=
      hrc' ▸ hret
    have hswap : Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length ((enc v :: addr ℓ :: Y, mem), h'))
        (Chain.start b (before.length + 1) ((addr ℓ :: enc v :: Y, mem), h')) :=
      hret'.goes_swap ⟨0, by decide⟩ rfl hY
    have hgoRet : Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (before.length + 1) ((addr ℓ :: enc v :: Y, mem), h'))
        (Chain.start b (a.length + 1) ((enc v :: Y, mem), h')) :=
      Identity.transport
        (fun n => Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b n ((addr ℓ :: enc v :: Y, mem), h'))
          (Chain.start b (a.length + 1) ((enc v :: Y, mem), h')))
        (lengthAppendSingle (Point.plain (Opcode.swap ⟨0, by decide⟩)) before)
        (ctx.goes_return (cd := cd) (mem := mem) (st := enc v :: Y) hret'.tail hℓ hmem)
    hswap.trans hgoRet
  | _ :: _ :: _, hq =>
    False.elim (by
      rw [← hq] at hrc
      cases hrc)

/-- `OpEntry` for a single-bypass operation box (`bspec.bypass = [B₀]`). -/
private def opSingleEntry (ctx : BoxesAt ops w addr b) {i c : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B B₀ : List Ty} {vals : List (Tagged Val)} {s : State Part}
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hby : bspec.bypass = [B₀]) :
    (m : Nat) → nth? bspec.bypass m = some B →
      (hsim : Sim w enc Rel addr b mem ⟨.box i m c, vals, s⟩ out) →
      hsim.lg = ⟨boxLabel i 0 ((S.inVals o).length + B₀.length), B.length, (S.inVals o).length,
        none⟩ →
      OpEntry w ops enc Rel addr cd b mem i m bspec o vals s out
  | _ + 1, hB, _, _ => False.elim (by rw [hby] at hB; cases hB)
  | 0, hB, hsim, hlgEq =>
    have hBB₀ : B = B₀ := by
      rw [hby] at hB
      cases hB
      rfl
    have hportEq : bspec.bypass.portCount 0 = B.length := by
      unfold Boundary.portCount
      rw [hB]
    let hport : bspec.bypass.portCount 0 ≡ B.length :=
      identityOfNatEq (bspec.bypass.portCount 0) B.length hportEq
    let hsplit : WiringDiagram.splitAt (bspec.bypass.portCount 0) vals ≡
        (vals.take B.length, vals.drop B.length) :=
      (Identity.cong (fun k => WiringDiagram.splitAt k vals) hport).trans (splitAtEq B.length vals)
    let hsplit₁ : (WiringDiagram.splitAt (bspec.bypass.portCount 0) vals).1 ≡ vals.take B.length :=
      Identity.cong Prod.fst hsplit
    let hsplit₂ : (WiringDiagram.splitAt (bspec.bypass.portCount 0) vals).2 ≡ vals.drop B.length :=
      Identity.cong Prod.snd hsplit
    match ctx.op_single_entry hbox hkind hby with
    | ⟨before₀, _, tc, hparts⟩ =>
      let lbl := boxLabel i 0 ((S.inVals o).length + B₀.length)
      have ha : hsim.before = before₀ :=
        hsim.split.elim fun tail hsp =>
          hparts.2.2.2.head.elim fun _ hhead => by
            have hsp' : b.listing = hsim.before ++ Point.label lbl :: tail := by
              rw [hlgEq] at hsp
              exact hsp
            exact label_split_unique (by rw [← hsp']; exact ctx.nodup) (hsp'.symm.trans hhead)
      let hpos : hsim.before.length + 1 ≡ (before₀ ++ [Point.label lbl]).length :=
        (Identity.cong (· + 1) (identityOfNatEq hsim.before.length before₀.length
          (congrArg List.length ha))).trans
          (lengthAppendSingle (Point.label lbl) before₀).symm
      let hlgId : hsim.lg ≡ ⟨lbl, B.length, (S.inVals o).length, none⟩ :=
        identityOfLandingEq _ _ hlgEq
      let hstk : landingStack enc addr hsim.lg vals ≡
          (WiringDiagram.splitAt (bspec.bypass.portCount 0) vals).2.map enc ++
            (vals.take B.length).map enc :=
        ((Identity.cong (fun lg => landingStack enc addr lg vals) hlgId).trans
          (mapAppend enc (vals.drop B.length) (vals.take B.length))).trans
          (Identity.cong (fun xs => xs.map enc ++ (vals.take B.length).map enc) hsplit₂.symm)
      have hlenB : vals.length = B.length + (S.inVals o).length := by
        have h := hsim.length_eq
        rw [hlgEq] at h
        exact h
      have hdrop : (vals.drop B.length).length = (S.inVals o).length :=
        length_drop_of_add B.length vals hlenB
      have htake : (vals.take B.length).length = B.length :=
        length_take_of_add B.length vals hlenB
      { before := before₀ ++ [Point.label lbl]
        ψ := Entry.words B₀.length
        rest := (vals.take B.length).map enc
        heap := hsim.heap
        points := hparts.2.2.2.tail.left
        out_eq := hsim.out_eq.trans
          ((Identity.cong
              (fun n => Chain.start b n ((landingStack enc addr hsim.lg vals, mem), hsim.heap))
              hpos).trans
            (Identity.cong
              (fun st => Chain.start b (before₀ ++ [Point.label lbl]).length ((st, mem), hsim.heap))
              hstk))
        rel := hsim.rel
        depth := by
          rw [hsplit₂.toEq, hdrop, length_map_eq, htake, hBB₀]
          exact hparts.2.1
        cont := @fun routes' r outs d' vals' s' h' hroutes' hroute hq hnext hrel' =>
          match transferAt_eq_some hparts.2.2.1 with
          | ⟨r', hr', htr⟩ =>
            have hrr : r' = r := by
              rw [hparts.1] at hroutes'
              cases hroutes'
              rw [hroute] at hr'
              cases hr'
              rfl
            have hnext' : WiringDiagram.routeVals r' (vals.take B.length ++ outs) =
                some (d', vals') := by
              rw [hrr, ← hsplit₁.toEq]
              exact hnext
            match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
                htr hparts.2.2.2.tail.right (htake.trans (congrArg List.length hBB₀)) hq hnext'
                hrel' with
            | ⟨out', hgo', hsim'⟩ =>
              ⟨out',
                Identity.transport
                  (fun n => Bytecode.Goes addr (evmSemantics cd) b
                    (Chain.start b n ((outs.map enc ++ (vals.take B.length).map enc, mem), h'))
                    out')
                  (lengthAppend (before₀ ++ [Point.label lbl])
                    (ops.code o (Entry.words B₀.length) (.inner i)))
                  (Identity.transport
                    (fun st => Bytecode.Goes addr (evmSemantics cd) b
                      (Chain.start b
                        ((before₀ ++ [Point.label lbl]) ++
                          ops.code o (Entry.words B₀.length) (.inner i)).length
                        ((st, mem), h'))
                      out')
                    (mapAppend enc outs (vals.take B.length))
                    hgo'),
                hsim'⟩ }

/-- The bytecode at an operation box is at the code of the operation, with the inputs on top of
its stack; after the code of the operation, the bytecode goes through any shared return and the
route of the box. -/
def BoxesAt.op_entry (ctx : BoxesAt ops w addr b) {i m c : Nat}
    {bspec : BoxSpec S} {o : S.Op} {vals : List (Tagged Val)} {s : State Part}
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hsim : Sim w enc Rel addr b mem ⟨.box i m c, vals, s⟩ out) :
    OpEntry w ops enc Rel addr cd b mem i m bspec o vals s out :=
  have hlg' : boxLanding i m bspec = some hsim.lg := by
    have h := hsim.landing_eq
    rw [landing_box, hbox] at h
    exact h
  match boxLanding_op hkind hlg' with
  | ⟨B, hB, .inl ⟨B₀, hby, hlgEq⟩⟩ =>
    opSingleEntry ctx hbox hkind hby m hB hsim hlgEq
  | ⟨B, hB, .inr ⟨B₀, B₁, Bs, hby, hlgEq⟩⟩ =>
    have hportEq : bspec.bypass.portCount m = B.length := by
      unfold Boundary.portCount
      rw [hB]
    let hport : bspec.bypass.portCount m ≡ B.length :=
      identityOfNatEq (bspec.bypass.portCount m) B.length hportEq
    let hsplit : WiringDiagram.splitAt (bspec.bypass.portCount m) vals ≡
        (vals.take B.length, vals.drop B.length) :=
      (Identity.cong (fun k => WiringDiagram.splitAt k vals) hport).trans (splitAtEq B.length vals)
    let hsplit₁ : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ≡ vals.take B.length :=
      Identity.cong Prod.fst hsplit
    let hsplit₂ : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2 ≡ vals.drop B.length :=
      Identity.cong Prod.snd hsplit
    match ctx.op_shared_entry hbox hkind hby hB with
    | ⟨before₀, before', _, _, _, hparts⟩ =>
      let lbl := sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length) B₀.length
      let albl := afterLabel i m ((S.outVals o).length + B₀.length)
      have ha : hsim.before = before₀ :=
        hsim.split.elim fun tail hsp =>
          hparts.2.2.2.2.2.1.head.elim fun _ hhead => by
            have hsp' : b.listing = hsim.before ++ Point.label lbl :: tail := by
              rw [hlgEq] at hsp
              exact hsp
            exact label_split_unique (by rw [← hsp']; exact ctx.nodup) (hsp'.symm.trans hhead)
      let hpos : hsim.before.length + 1 ≡ (before₀ ++ [Point.label lbl]).length :=
        (Identity.cong (· + 1) (identityOfNatEq hsim.before.length before₀.length
          (congrArg List.length ha))).trans
          (lengthAppendSingle (Point.label lbl) before₀).symm
      let hlgId : hsim.lg ≡ ⟨lbl, B.length, (S.inVals o).length, some albl⟩ :=
        identityOfLandingEq _ _ hlgEq
      let hstk : landingStack enc addr hsim.lg vals ≡
          (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.map enc ++
            addr albl :: (vals.take B.length).map enc :=
        (Identity.cong (fun lg => landingStack enc addr lg vals) hlgId).trans
          (Identity.cong
            (fun xs => xs.map enc ++ addr albl :: (vals.take B.length).map enc)
            hsplit₂.symm)
      have hlenB : vals.length = B.length + (S.inVals o).length := by
        have h := hsim.length_eq
        rw [hlgEq] at h
        exact h
      have hdrop : (vals.drop B.length).length = (S.inVals o).length :=
        length_drop_of_add B.length vals hlenB
      have htake : (vals.take B.length).length = B₀.length :=
        (length_take_of_add B.length vals hlenB).trans hparts.2.2.2.1
      have hℓmem : albl ∈ afterLabels i ((S.outVals o).length + B₀.length) 0 (B₀ :: B₁ :: Bs) := by
        have hm := mem_afterLabels i ((S.outVals o).length + B₀.length) 0 (hby ▸ hB)
        rw [Nat.zero_add] at hm
        exact hm
      { before := before₀ ++ [Point.label lbl]
        ψ := .ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length
        rest := addr albl :: (vals.take B.length).map enc
        heap := hsim.heap
        points := hparts.2.2.2.2.2.1.tail.left
        out_eq := hsim.out_eq.trans
          ((Identity.cong
              (fun n => Chain.start b n ((landingStack enc addr hsim.lg vals, mem), hsim.heap))
              hpos).trans
            (Identity.cong
              (fun st => Chain.start b (before₀ ++ [Point.label lbl]).length ((st, mem), hsim.heap))
              hstk))
        rel := hsim.rel
        depth := by
          rw [hsplit₂.toEq, hdrop]
          show (S.inVals o).length + ops.extra o + (((vals.take B.length).map enc).length + 1) ≤
            1024
          rw [length_map_eq, htake]
          exact hparts.2.1
        cont := @fun routes' r outs d' vals' s' h' hroutes' hroute hq hnext hrel' =>
          match transferAt_eq_some hparts.2.2.2.2.1 with
          | ⟨r', hr', htr⟩ =>
            match transfer_eq_some htr with
            | ⟨_, _, _, htrParts⟩ =>
              have hrr : r' = r := by
                rw [hparts.1] at hroutes'
                cases hroutes'
                rw [hroute] at hr'
                cases hr'
                rfl
              have hnext' : WiringDiagram.routeVals r' (vals.take B.length ++ outs) =
                  some (d', vals') := by
                rw [hrr, ← hsplit₁.toEq]
                exact hnext
              have hYbound : ((vals.take B.length).map enc).length + 2 ≤ 1024 := by
                rw [length_map_eq, htake]
                have hbd : B₀.length + (S.outVals o).length + r'.portSrc.length + 2 ≤ 1024 :=
                  htrParts.2.2.1
                exact Nat.le_trans
                  (Nat.succ_le_succ (Nat.succ_le_succ
                    (Nat.le_trans (Nat.le_add_right B₀.length (S.outVals o).length)
                      (Nat.le_add_right _ _))))
                  hbd
              let hgoRet :=
                Identity.transport
                  (fun n => Bytecode.Goes addr (evmSemantics cd) b
                    (Chain.start b n
                      ((outs.map enc ++ addr albl :: (vals.take B.length).map enc, mem), h'))
                    (Chain.start b (before'.length + 1)
                      ((outs.map enc ++ (vals.take B.length).map enc, mem), h')))
                  (lengthAppend (before₀ ++ [Point.label lbl])
                    (ops.code o (.ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length)
                      (.inner i)))
                  (sharedReturnGoes ctx (enc := enc) (cd := cd) (mem := mem)
                    (Y := (vals.take B.length).map enc) (h' := h')
                    hparts.2.2.2.2.2.1.tail.right hparts.2.2.1 hparts.2.2.2.2.2.2.head hℓmem
                    hYbound outs hq)
              match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
                  htr hparts.2.2.2.2.2.2.tail htake hq hnext' hrel' with
              | ⟨out', hgo', hsim'⟩ =>
                let hgo'' :=
                  Identity.transport
                    (fun n => Bytecode.Goes addr (evmSemantics cd) b
                      (Chain.start b n
                        ((outs.map enc ++ (vals.take B.length).map enc, mem), h'))
                      out')
                    (lengthAppendSingle (Point.label albl) before')
                    (Identity.transport
                      (fun st => Bytecode.Goes addr (evmSemantics cd) b
                        (Chain.start b (before' ++ [Point.label albl]).length ((st, mem), h'))
                        out')
                      (mapAppend enc outs (vals.take B.length))
                      hgo')
                ⟨out', hgoRet.trans hgo'', hsim'⟩ }

/-- The branch step of a bytecode, dispatching directly on the Boolean `bv`. -/
private def branchStepSim (ctx : BoxesAt ops w addr b)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true))
    {i m : Nat} {routes : List (Option WireRoute)} {boolTy : Ty}
    {vals : List (Tagged Val)} {s : State Part} {v : Tagged Val}
    {rt : WireRoute} {d' : Dest} {vals' : List (Tagged Val)}
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    {B : List Ty} {before₀ : List (Point evmTarget EvmLabel)}
    {routes' : List (Option WireRoute)} {tT tF : List (Point evmTarget EvmLabel)}
    (hroutes : nth? w.afterBox i = some routes)
    (hroutes' : nth? w.afterBox i = some routes')
    (hdepth : B.length + 2 ≤ 1024)
    (hT : transferAt w B.length 0 routes'
      (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT)
    (hF : transferAt w B.length 0 routes'
      (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF)
    (hP : PointsAt b.listing before₀
      (Point.label (boxLabel i m (1 + B.length)) ::
        Point.jump EvmJump.iftrue (takenLabel i m B.length) ::
        (tF ++ Point.label (takenLabel i m B.length) :: tT)))
    (htake : (vals.take B.length).length = B.length)
    (hnext : WiringDiagram.routeVals rt (vals.take B.length ++ []) = some (d', vals'))
    {h : Heap Nat Nat} (hrel : Rel s h)
    (hout : out ≡ Chain.start b (before₀ ++ [Point.label (boxLabel i m (1 + B.length))]).length
      ((enc v :: (vals.take B.length).map enc, mem), h)) :
    (bv : Bool) → asBool v = some bv →
      nth? routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m (if bv then 0 else 1)) =
        some (some rt) →
      (out' : Fragment.Out EvmState EvmStop K (Chain.Pos b)) ×
        Bytecode.Goes addr (evmSemantics cd) b out out' ×
        Sim w enc Rel addr b mem ⟨d', vals', s⟩ out'
  | false, hbool, hroute =>
    have hz : enc v = 0 :=
      match hv : enc v with
      | 0 => rfl
      | _ + 1 =>
        False.elim (nomatch (hasBool v false hbool).mp (fun h => nomatch hv.symm.trans h))
    match transferAt_eq_some hF with
    | ⟨r', hr', htr⟩ =>
      have hrr : r' = rt := by
        rw [hroutes'] at hroutes
        cases hroutes
        change nth? routes (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) =
          some (some rt) at hroute
        rw [hroute] at hr'
        cases hr'
        rfl
      have hYlen : ((vals.take B.length).map enc).length + 2 ≤ 1024 := by
        rw [length_map_eq, htake]
        exact hdepth
      let pLbl : Point evmTarget EvmLabel := Point.label (boxLabel i m (1 + B.length))
      let pJmp : Point evmTarget EvmLabel := Point.jump EvmJump.iftrue (takenLabel i m B.length)
      let hP₁ := hP.tail
      let hskip : Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b (before₀ ++ [pLbl]).length ((0 :: (vals.take B.length).map enc, mem), h))
          (Chain.start b ((before₀ ++ [pLbl]).length + 1)
            (((vals.take B.length).map enc, mem), h)) :=
        hP₁.goes_iftrue_skipped hYlen
      let hskip' : Bytecode.Goes addr (evmSemantics cd) b out
          (Chain.start b ((before₀ ++ [pLbl]) ++ [pJmp]).length
            (((vals.take B.length).map enc, mem), h)) :=
        Identity.transport
          (fun o => Bytecode.Goes addr (evmSemantics cd) b o
            (Chain.start b ((before₀ ++ [pLbl]) ++ [pJmp]).length
              (((vals.take B.length).map enc, mem), h)))
          hout.symm
          (Identity.transport
            (fun wd => Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b (before₀ ++ [pLbl]).length
                ((wd :: (vals.take B.length).map enc, mem), h))
              (Chain.start b ((before₀ ++ [pLbl]) ++ [pJmp]).length
                (((vals.take B.length).map enc, mem), h)))
            (identityOfNatEq (enc v) 0 hz).symm
            (Identity.transport
              (fun n => Bytecode.Goes addr (evmSemantics cd) b
                (Chain.start b (before₀ ++ [pLbl]).length
                  ((0 :: (vals.take B.length).map enc, mem), h))
                (Chain.start b n (((vals.take B.length).map enc, mem), h)))
              (lengthAppendSingle pJmp (before₀ ++ [pLbl])).symm
              hskip))
      match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
          (byp := vals.take B.length) (outs := []) htr hP₁.tail.left htake rfl
          (hrr.symm ▸ hnext) hrel with
      | ⟨out', hgo', hsim'⟩ => ⟨out', hskip'.trans hgo', hsim'⟩
  | true, hbool, hroute =>
    have hnz : enc v ≠ 0 := (hasBool v true hbool).mpr rfl
    match transferAt_eq_some hT with
    | ⟨r', hr', htr⟩ =>
      have hrr : r' = rt := by
        rw [hroutes'] at hroutes
        cases hroutes
        change nth? routes (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) =
          some (some rt) at hroute
        rw [hroute] at hr'
        cases hr'
        rfl
      have hYlen : ((vals.take B.length).map enc).length + 2 ≤ 1024 := by
        rw [length_map_eq, htake]
        exact hdepth
      let pLbl : Point evmTarget EvmLabel := Point.label (boxLabel i m (1 + B.length))
      let pJmp : Point evmTarget EvmLabel := Point.jump EvmJump.iftrue (takenLabel i m B.length)
      let pTkn : Point evmTarget EvmLabel := Point.label (takenLabel i m B.length)
      let hP₁ := hP.tail
      let htaken : Bytecode.Goes addr (evmSemantics cd) b
          (Chain.start b (before₀ ++ [pLbl]).length
            ((enc v :: (vals.take B.length).map enc, mem), h))
          (Chain.start b ((((before₀ ++ [pLbl]) ++ [pJmp]) ++ tF).length + 1)
            (((vals.take B.length).map enc, mem), h)) :=
        hP₁.goes_iftrue_taken ctx.closed ctx.nodup hP₁.tail.right.head hnz hYlen
      let htaken' : Bytecode.Goes addr (evmSemantics cd) b out
          (Chain.start b (((((before₀ ++ [pLbl]) ++ [pJmp]) ++ tF) ++ [pTkn]).length)
            (((vals.take B.length).map enc, mem), h)) :=
        Identity.transport
          (fun o => Bytecode.Goes addr (evmSemantics cd) b o
            (Chain.start b (((((before₀ ++ [pLbl]) ++ [pJmp]) ++ tF) ++ [pTkn]).length)
              (((vals.take B.length).map enc, mem), h)))
          hout.symm
          (Identity.transport
            (fun n => Bytecode.Goes addr (evmSemantics cd) b
              (Chain.start b (before₀ ++ [pLbl]).length
                ((enc v :: (vals.take B.length).map enc, mem), h))
              (Chain.start b n (((vals.take B.length).map enc, mem), h)))
            (lengthAppendSingle pTkn (((before₀ ++ [pLbl]) ++ [pJmp]) ++ tF)).symm
            htaken)
      match ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
          (byp := vals.take B.length) (outs := []) htr hP₁.tail.right.tail htake rfl
          (hrr.symm ▸ hnext) hrel with
      | ⟨out', hgo', hsim'⟩ => ⟨out', htaken'.trans hgo', hsim'⟩

/-- The forward simulation of one step of a wiring diagram by `Chain.advance` of its lowered
bytecode, as a `StepSim`. -/
def BoxesAt.stepSim (ctx : BoxesAt ops w addr b)
    (hexit : b.listing = ctx.exit.1 ++ [Point.label (exitLabel w)])
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true))
    (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o) :
    StepSim (WiringDiagram.Stepped sem asBool w)
      (Prelude.Rel.graph (Chain.advance (fun c => Code.response addr (evmSemantics cd) c) b))
      (Sim w enc Rel addr b mem) (Ends enc Rel mem) where
  exit cfg e p out hsim :=
    match stepView cfg p with
    | .exit k vals s hc hr =>
      let hsim₁ : Sim w enc Rel addr b mem ⟨.exit k, vals, s⟩ out :=
        Identity.transport (fun c => Sim w enc Rel addr b mem c out) hc hsim
      match k, hsim₁, hr with
      | _ + 1, hsim₁, _ =>
        False.elim (by
          have h := hsim₁.landing_eq
          cases h)
      | 0, hsim₁, hr =>
        have hlgEq : hsim₁.lg = ⟨exitLabel w, 0, w.outerOut.portCount 0, none⟩ :=
          (Option.some.inj hsim₁.landing_eq).symm
        have ha : hsim₁.before = ctx.exit.1 :=
          hsim₁.split.elim fun tail hsp => by
            have hsp' : b.listing = hsim₁.before ++ Point.label (exitLabel w) :: tail := by
              rw [hlgEq] at hsp
              exact hsp
            exact label_split_unique (by rw [← hsp']; exact ctx.nodup) (hsp'.symm.trans hexit)
        have hlenEq : hsim₁.before.length + 1 = b.listing.length :=
          (congrArg (fun xs => xs.length + 1) ha).trans
            ((length_append_add ctx.exit.1 [Point.label (exitLabel w)]).symm.trans
              (congrArg List.length hexit.symm))
        let hlgId : hsim₁.lg ≡ ⟨exitLabel w, 0, w.outerOut.portCount 0, none⟩ :=
          identityOfLandingEq _ _ hlgEq
        let hstk : landingStack enc addr hsim₁.lg vals ≡ vals.map enc :=
          (Identity.cong (fun lg => landingStack enc addr lg vals) hlgId).trans
            (Identity.cong (List.map enc) (appendNil vals))
        let hout : out ≡ Sum.inl (Sum.inr (none, ((vals.map enc, mem), hsim₁.heap))) :=
          ((hsim₁.out_eq.trans
            (Identity.cong
              (fun n => Chain.start b n ((landingStack enc addr hsim₁.lg vals, mem), hsim₁.heap))
              (identityOfNatEq _ _ hlenEq))).trans
            (Bytecode.start_length b _)).trans
            (Identity.cong (fun st => Sum.inl (Sum.inr (none, ((st, mem), hsim₁.heap)))) hstk)
        ⟨.inr (none, ((vals.map enc, mem), hsim₁.heap)),
          Loop.exit (Identity.cong
            (Chain.advance (fun c => Code.response addr (evmSemantics cd) c) b) hout),
          Identity.transport
            (fun e' => Ends enc Rel mem e' (.inr (none, ((vals.map enc, mem), hsim₁.heap))))
            (Identity.inlInject hr).symm
            ⟨hsim₁.heap, .refl, .refl, hsim₁.rel⟩⟩
    | .opStop i m k vals s bspec o hc hbox hkind hstop hr =>
      let hsim₁ : Sim w enc Rel addr b mem ⟨.box i m k, vals, s⟩ out :=
        Identity.transport (fun c => Sim w enc Rel addr b mem c out) hc hsim
      let ent := ctx.op_entry (cd := cd) hbox.toEq hkind.toEq hsim₁
      let hsound := hops bspec (mem_of_nth? hbox.toEq) o hkind.toEq
      let hgo := hsound.stop (addr := addr) (rest := ent.rest) (mem := mem)
        ctx.closed ctx.nodup ent.points hstop ent.rel ent.depth
      let hgo' : Bytecode.Goes addr (evmSemantics cd) b out (.inl (.inl (.inl Halt.stop))) :=
        Identity.transport
          (fun out₀ => Bytecode.Goes addr (evmSemantics cd) b out₀ (.inl (.inl (.inl Halt.stop))))
          ent.out_eq.symm hgo
      ⟨.inl (.inl Halt.stop),
        hgo'.loop,
        Identity.transport (fun e' => Ends enc Rel mem e' (.inl (.inl Halt.stop)))
          (Identity.inlInject hr).symm .refl⟩
    | .opNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      (Identity.inlNotInr hr).elim
    | .branchNext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      (Identity.inlNotInr hr).elim
  next cfg cfg' p out hsim :=
    match stepView cfg p with
    | .exit _ _ _ _ hr => (Identity.inrNotInl hr).elim
    | .opStop _ _ _ _ _ _ _ _ _ _ _ hr => (Identity.inrNotInl hr).elim
    | .opNext i m k vals s bspec routes o outs s' rt d' vals'
        hc hbox hroutes hkind hout hroute hnext hr =>
      let hsim₁ : Sim w enc Rel addr b mem ⟨.box i m k, vals, s⟩ out :=
        Identity.transport (fun c => Sim w enc Rel addr b mem c out) hc hsim
      let ent := ctx.op_entry (cd := cd) hbox.toEq hkind.toEq hsim₁
      let hsound := hops bspec (mem_of_nth? hbox.toEq) o hkind.toEq
      let res := hsound.ok (addr := addr) (rest := ent.rest) (mem := mem)
        ctx.closed ctx.nodup ent.points hout ent.rel ent.depth
      let found := OpSem.stepOutcome_ok hout
      have hq : outs.length = (S.outVals o).length :=
        harity o _ _ outs found.1 found.2.1.toEq
      let contRes := ent.cont hroutes.toEq hroute.toEq hq hnext.toEq res.2.1
      let hgo₁ : Bytecode.Goes addr (evmSemantics cd) b out
          (Chain.start b (ent.before.length + (ops.code o ent.ψ (.inner i)).length)
            ((outs.map enc ++ ent.rest, mem), res.1)) :=
        Identity.transport
          (fun out₀ => Bytecode.Goes addr (evmSemantics cd) b out₀
            (Chain.start b (ent.before.length + (ops.code o ent.ψ (.inner i)).length)
              ((outs.map enc ++ ent.rest, mem), res.1)))
          ent.out_eq.symm res.2.2
      ⟨contRes.1,
        hgo₁.trans contRes.2.1,
        Identity.transport (fun c => Sim w enc Rel addr b mem c contRes.1)
          (Identity.inrInject hr).symm contRes.2.2⟩
    | .branchNext i m k vals s bspec routes boolTy v bv rt d' vals'
        hc hbox hroutes hkind hin hbool hroute hnext hr =>
      let hsim₁ : Sim w enc Rel addr b mem ⟨.box i m k, vals, s⟩ out :=
        Identity.transport (fun c => Sim w enc Rel addr b mem c out) hc hsim
      have hlg' : boxLanding i m bspec = some hsim₁.lg := by
        have h := hsim₁.landing_eq
        rw [landing_box, hbox.toEq] at h
        exact h
      match boxLanding_branch hkind.toEq hlg' with
      | ⟨B, hB, hlgEq⟩ =>
        have hportEq : bspec.bypass.portCount m = B.length := by
          unfold Boundary.portCount
          rw [hB]
        let hport : bspec.bypass.portCount m ≡ B.length :=
          identityOfNatEq (bspec.bypass.portCount m) B.length hportEq
        let hsplit : WiringDiagram.splitAt (bspec.bypass.portCount m) vals ≡
            (vals.take B.length, vals.drop B.length) :=
          (Identity.cong (fun k => WiringDiagram.splitAt k vals) hport).trans
            (splitAtEq B.length vals)
        let hdrop : vals.drop B.length ≡ [v] := (Identity.cong Prod.snd hsplit).symm.trans hin
        match ctx.branch_entry hbox.toEq hkind.toEq hB with
        | ⟨before₀, routes', tT, tF, hparts⟩ =>
          let lbl := boxLabel i m (1 + B.length)
          let pLbl : Point evmTarget EvmLabel := Point.label lbl
          have ha : hsim₁.before = before₀ :=
            hsim₁.split.elim fun tail hsp =>
              hparts.2.2.2.2.head.elim fun _ hhead => by
                have hsp' : b.listing = hsim₁.before ++ pLbl :: tail := by
                  rw [hlgEq] at hsp
                  exact hsp
                exact label_split_unique (by rw [← hsp']; exact ctx.nodup) (hsp'.symm.trans hhead)
          let hpos : hsim₁.before.length + 1 ≡ (before₀ ++ [pLbl]).length :=
            (Identity.cong (· + 1) (identityOfNatEq hsim₁.before.length before₀.length
              (congrArg List.length ha))).trans
              (lengthAppendSingle pLbl before₀).symm
          let hlgId : hsim₁.lg ≡ ⟨lbl, B.length, 1, none⟩ :=
            identityOfLandingEq _ _ hlgEq
          let hstk : landingStack enc addr hsim₁.lg vals ≡
              enc v :: (vals.take B.length).map enc :=
            (Identity.cong (fun lg => landingStack enc addr lg vals) hlgId).trans
              (Identity.cong (fun xs => (xs ++ vals.take B.length).map enc) hdrop)
          let hout' : out ≡
              Chain.start b (before₀ ++ [pLbl]).length
                ((enc v :: (vals.take B.length).map enc, mem), hsim₁.heap) :=
            hsim₁.out_eq.trans
              ((Identity.cong
                  (fun n => Chain.start b n
                    ((landingStack enc addr hsim₁.lg vals, mem), hsim₁.heap))
                  hpos).trans
                (Identity.cong
                  (fun st => Chain.start b (before₀ ++ [pLbl]).length ((st, mem), hsim₁.heap))
                  hstk))
          have hlenB : vals.length = B.length + 1 := by
            have h := hsim₁.length_eq
            rw [hlgEq] at h
            exact h
          have htake : (vals.take B.length).length = B.length :=
            length_take_of_add B.length vals hlenB
          have hnext' : WiringDiagram.routeVals rt (vals.take B.length ++ []) = some (d', vals') := by
            have hfst : (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 =
                vals.take B.length := (Identity.cong Prod.fst hsplit).toEq
            rw [(appendNil _).toEq, ← hfst]
            exact hnext.toEq
          let res := branchStepSim ctx (boolTy := boolTy) (vals := vals)
            (s := s) (v := v) (rt := rt) (d' := d') (vals' := vals')
            hasBool hroutes.toEq hparts.1 hparts.2.1 hparts.2.2.1 hparts.2.2.2.1 hparts.2.2.2.2
            htake hnext' hsim₁.rel hout' bv hbool.toEq hroute.toEq
          ⟨res.1,
            res.2.1,
            Identity.transport (fun c => Sim w enc Rel addr b mem c res.1)
              (Identity.inrInject hr).symm res.2.2⟩

/-- A run of a lowered wiring diagram produces a loop run of `Chain.advance` on a closed typed
form of its listing, ending at a response matching `EvmLower.Ends`. -/
def lowerDiagram_loop {l : List (Point evmTarget EvmLabel)}
    (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {mem : List Nat}
    {c : WiringDiagram.Config Val Part} {e : WiringDiagram.End Val Part}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hentry : WiringDiagram.entryConfig w 0 inVals s ≡ some c)
    (hrun : WiringDiagram.Run sem asBool w c e) (hrel : Rel s h) :
    (y : Response EvmState EvmStop K) ×
      Loop (Prelude.Rel.graph (Chain.advance (fun c => Code.response addr (evmSemantics cd) c) b))
        (Chain.start b 0 ((inVals.map enc, mem), h)) y ×
      Ends enc Rel mem e y :=
  let started := routeConfigSome (nth? w.entry 0) .refl hentry
  let ctx := boxesAt_of_listing (addr := addr) hl hb closed hbound hinj
  have hexit : b.listing = ctx.exit.1 ++ [Point.label (exitLabel w)] :=
    hb.trans ((lowerDiagram_eq_some hl).2.2.2.2.1.trans (list_append_assoc _ _ _).symm)
  let ent := lowerDiagram_entry_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
    hl hb ctx hin started.2.1.toEq started.2.2.2.2.1.toEq hrel
  let sim₀ : Sim w enc Rel addr b mem c ent.1 :=
    Identity.transport (fun cfg => Sim w enc Rel addr b mem cfg ent.1)
      started.2.2.2.2.2.symm ent.2.2
  let body := (ctx.stepSim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
    hexit hasBool harity hops).run hrun ent.1 sim₀
  ⟨body.1, Loop.afterSteps ent.2.1 body.2.1, body.2.2⟩

/-- A run of a lowered wiring diagram produces a run of a closed typed form of its listing,
ending at a response matching `EvmLower.Ends`. -/
def lowerDiagram_run {l : List (Point evmTarget EvmLabel)}
    (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {mem : List Nat}
    {c : WiringDiagram.Config Val Part} {e : WiringDiagram.End Val Part}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hentry : WiringDiagram.entryConfig w 0 inVals s ≡ some c)
    (hrun : WiringDiagram.Run sem asBool w c e) (hrel : Rel s h) :
    (y : Response EvmState EvmStop K) ×
      Bytecode.runs addr (evmSemantics cd) b (none, ((inVals.map enc, mem), h)) y ×
      Ends enc Rel mem e y :=
  let res := lowerDiagram_loop (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
    hl hb closed hbound hinj hasBool harity hops hin hentry hrun hrel
  ⟨res.1, Bytecode.runsOfLoop res.2.1, res.2.2⟩

end Simulation

/-! ### Relational projections to `Bytecode.Goes` and `EvmMachine` -/

/-- Two binders of a listing after the same number of opcodes are the same binder. -/
theorem label_of_pcAfter_eq (addr : EvmLabel → Nat) {ℓ ℓ' : EvmLabel} :
    ∀ {a a' c c' : List (Point evmTarget EvmLabel)},
      a ++ .label ℓ :: c = a' ++ .label ℓ' :: c' → pcAfter addr a = pcAfter addr a' → ℓ = ℓ'
  | [], [], _, _, h, _ => by
      cases h
      rfl
  | [], p :: a', c, c', h, hpc => by
      have hp : Point.label ℓ = p := (List.cons.inj h).1
      subst hp
      have e : pcAfter addr (Point.label ℓ :: a') = 1 + pcAfter addr a' :=
        pcAfter_append addr [.label ℓ] a'
      rw [e] at hpc
      have h0 : (0 : Nat) = 1 + pcAfter addr a' := hpc
      omega
  | p :: a, [], c, c', h, hpc => by
      have hp : p = Point.label ℓ' := (List.cons.inj h).1
      subst hp
      have e : pcAfter addr (Point.label ℓ' :: a) = 1 + pcAfter addr a :=
        pcAfter_append addr [.label ℓ'] a
      rw [e] at hpc
      have h0 : 1 + pcAfter addr a = (0 : Nat) := hpc
      omega
  | p :: a, p' :: a', c, c', h, hpc => by
      obtain ⟨hp, ht⟩ := List.cons.inj h
      subst hp
      have e : pcAfter addr (p :: a) = pcAfter addr [p] + pcAfter addr a :=
        pcAfter_append addr [p] a
      have e' : pcAfter addr (p :: a') = pcAfter addr [p] + pcAfter addr a' :=
        pcAfter_append addr [p] a'
      rw [e, e'] at hpc
      exact label_of_pcAfter_eq addr ht (Nat.add_left_cancel hpc)

/-- Two binders of a placed listing with the same address are the same binder. -/
theorem Placed.addr_injective {addr : EvmLabel → Nat} {code : List Opcode}
    {pre l : List (Point evmTarget EvmLabel)} (hP : Placed addr code pre l) {ℓ ℓ' : EvmLabel}
    (hℓ : ℓ ∈ binders l) (hℓ' : ℓ' ∈ binders l) (h : addr ℓ' = addr ℓ) : ℓ' = ℓ := by
  obtain ⟨a, c, rfl⟩ := exists_binder hℓ
  obtain ⟨a', c', hs⟩ := exists_binder hℓ'
  have h₁ := (hP.label a ℓ c rfl).2
  have h₂ := (hP.label a' ℓ' c' hs).2
  rw [h, h₁] at h₂
  have hpc : pcAfter addr (pre ++ a) = pcAfter addr (pre ++ a') := Option.some.inj h₂
  rw [pcAfter_append, pcAfter_append] at hpc
  exact (label_of_pcAfter_eq addr hs (Nat.add_left_cancel hpc)).symm

section Theorems

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type} {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
  {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {l pre : List (Point evmTarget EvmLabel)}
  {addr : EvmLabel → Nat} {code : List Opcode} {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
  {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}

/-- A run of a diagram is a path of a typed form of its listing with no import: from the first
code point with the input values as the stack to the end of the bytecode with the output values
as the stack, the same memory, and a heap related to the final state. -/
theorem lowerDiagram_goes (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {h : Heap Nat Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hrel : Rel s h) :
    ∃ h', Nonempty (Rel s' h') ∧ Nonempty (Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b 0 ((inVals.map enc, mem), h))
      (.inl (.inr (none, ((outVals.map enc, mem), h'))))) := by
  obtain ⟨c, hc, ⟨hrun⟩⟩ := WiringDiagram.runs_iff_run.mp hruns
  let res := lowerDiagram_loop (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
    hl hb closed hbound hinj hasBool harity hops hin (Identity.ofEq hc) hrun hrel
  rcases res with ⟨y, hloop, h', _, hy, hrel'⟩
  rw [hy.toEq] at hloop
  exact ⟨h', ⟨hrel'⟩, ⟨Bytecode.Goes.ofLoop hloop⟩⟩

/-- A run of a diagram to an operation that stops is a path of a typed form of its listing with
no import, from the first code point with the input values as the stack to a revert. -/
theorem lowerDiagram_goes_stop (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hrel : Rel s h) :
    Nonempty (Bytecode.Goes addr (evmSemantics cd) b (Chain.start b 0 ((inVals.map enc, mem), h))
      (.inl (.inl (.inl Halt.stop)))) := by
  obtain ⟨c, hc, ⟨hrun⟩⟩ := WiringDiagram.stops_iff_run.mp hstops
  let res := lowerDiagram_loop (enc := enc) (Rel := Rel) (cd := cd) (mem := mem)
    hl hb closed hbound hinj hasBool harity hops hin (Identity.ofEq hc) hrun hrel
  rcases res with ⟨y, hloop, hy⟩
  rw [hy.toEq] at hloop
  exact ⟨Bytecode.Goes.ofLoop hloop⟩

omit [DecidableEq Eff] in
/-- The input values of a lowered diagram are at most 1024 words. -/
theorem lowerDiagram_inputs_le (hl : lowerDiagram ops w = some l) :
    w.outerIn.portCount 0 ≤ 1024 := by
  obtain ⟨ec, _, hec, _, _, _⟩ := lowerDiagram_eq_some hl
  obtain ⟨r, _, htr⟩ := transferAt_eq_some hec
  obtain ⟨_, _, _, _, _, hdepth, _, _, _⟩ := transfer_eq_some htr
  have h1 : w.outerIn.portCount 0 ≤ 0 + w.outerIn.portCount 0 :=
    Nat.le_of_eq (Nat.zero_add _).symm
  have h2 : 0 + w.outerIn.portCount 0 ≤ 0 + w.outerIn.portCount 0 + r.portSrc.length :=
    Nat.le_add_right _ _
  have h3 : 0 + w.outerIn.portCount 0 + r.portSrc.length ≤
      0 + w.outerIn.portCount 0 + r.portSrc.length + 2 :=
    Nat.le_add_right _ _
  exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 hdepth))

/-- A run of a diagram is a run of the machine through the placed listing of the diagram:
from the first opcode of the listing with the input values as the stack to the first opcode
after the listing with the output values as the stack. The storage at the start is the storage
of a heap related to the state, and the storage at the end is the storage of a heap related to
the final state. -/
theorem lowerDiagram_runs_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {h : Heap Nat Nat}
    {σ : Nat → Nat} {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hT : Heap.Total h σ)
    (hrel : Rel s h) :
    ∃ h' σ', Heap.Total h' σ' ∧ Nonempty (Rel s' h') ∧
      Machine.Goes cd code ⟨pcAfter addr pre, inVals.map enc, mem, σ⟩
        ⟨pcAfter addr (pre ++ l), outVals.map enc, mem, σ'⟩ := by
  obtain ⟨K, b, hof, closed⟩ := lowerDiagram_typedForm hl
  have hb : b.listing = l := Bytecode.listing_ofListing hof
  obtain ⟨c, hc, ⟨hrun⟩⟩ := WiringDiagram.runs_iff_run.mp hruns
  let res := lowerDiagram_run (enc := enc) (Rel := Rel) (cd := cd) (b := b) (addr := addr)
    (mem := mem) hl hb closed (fun ℓ hℓ => (hP.binder_target hℓ).1)
    (fun ℓ hℓ ℓ' hℓ' e => hP.addr_injective hℓ hℓ' e) hasBool harity hops hin (Identity.ofEq hc)
    hrun hrel
  rcases res with ⟨y, brun, h', _, hy, hrel'⟩
  rw [hy.toEq] at brun
  have hP' : Placed addr code pre b.listing := by
    rw [hb]
    exact hP
  have hpost := closed_adequate (cd := cd) b closed pre hP' ((inVals.map enc, mem), h) hT
    (by
      show (inVals.map enc).length ≤ 1024
      rw [length_map_eq, hin]
      exact lowerDiagram_inputs_le hl) _ brun
  obtain ⟨σ', hT', hgoM, _⟩ := hpost
  rw [hb] at hgoM
  exact ⟨h', σ', hT', ⟨hrel'⟩, hgoM⟩

/-- A run of a diagram to an operation that stops is a run of the machine, from the first
opcode of the placed listing of the diagram, that ends with a revert. -/
theorem lowerDiagram_stops_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {σ : Nat → Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hT : Heap.Total h σ) (hrel : Rel s h) :
    ∃ g, Machine.Ends cd code ⟨pcAfter addr pre, inVals.map enc, mem, σ⟩ g none := by
  obtain ⟨K, b, hof, closed⟩ := lowerDiagram_typedForm hl
  have hb : b.listing = l := Bytecode.listing_ofListing hof
  obtain ⟨c, hc, ⟨hrun⟩⟩ := WiringDiagram.stops_iff_run.mp hstops
  let res := lowerDiagram_run (enc := enc) (Rel := Rel) (cd := cd) (b := b) (addr := addr)
    (mem := mem) hl hb closed (fun ℓ hℓ => (hP.binder_target hℓ).1)
    (fun ℓ hℓ ℓ' hℓ' e => hP.addr_injective hℓ hℓ' e) hasBool harity hops hin (Identity.ofEq hc)
    hrun hrel
  rcases res with ⟨y, brun, hy⟩
  rw [hy.toEq] at brun
  have hP' : Placed addr code pre b.listing := by
    rw [hb]
    exact hP
  exact closed_adequate (cd := cd) b closed pre hP' ((inVals.map enc, mem), h) hT
    (by
      show (inVals.map enc).length ≤ 1024
      rw [length_map_eq, hin]
      exact lowerDiagram_inputs_le hl) _ brun

variable {post : List (Point evmTarget EvmLabel)}

/-- Semantic preservation of the lowering, for a run to the exit. The listing `l` of the
diagram is a part of a listing `pre ++ l ++ post`, with each label of `l` at its address and at
most `2 ^ 16` bytes before the end of `l`. A run of the diagram from the input case `0` to the
exit `0` is a run of the machine from the first opcode of `l`, with the input values as the
stack, to the first opcode of `post`, with the output values as the stack, the same memory, and
the storage of a heap related to the final state. -/
theorem lowerDiagram_runs (hl : lowerDiagram ops w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {h : Heap Nat Nat}
    {σ : Nat → Nat} {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hT : Heap.Total h σ)
    (hrel : Rel s h) :
    ∃ h' σ', Heap.Total h' σ' ∧ Nonempty (Rel s' h') ∧
      Machine.Goes cd (assembleAt addr (pre ++ l ++ post))
        ⟨(assembleAt addr pre).length, inVals.map enc, mem, σ⟩
        ⟨(assembleAt addr (pre ++ l)).length, outVals.map enc, mem, σ'⟩ :=
  lowerDiagram_runs_placed hl (placed_of_labelsAt post hlabels hsize) hasBool harity hops hin
    hruns hT hrel

/-- Semantic preservation of the lowering, for a run that stops. In a listing
`pre ++ l ++ post` as in `lowerDiagram_runs`, a run of the diagram from the input case `0` to
an operation that stops is a run of the machine, from the first opcode of `l` with the input
values as the stack, that ends with a revert. -/
theorem lowerDiagram_stops (hl : lowerDiagram ops w = some l) (hlabels : LabelsAt addr pre l)
    (hsize : listingSize (pre ++ l) ≤ 2 ^ 16)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {σ : Nat → Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hT : Heap.Total h σ) (hrel : Rel s h) :
    ∃ g, Machine.Ends cd (assembleAt addr (pre ++ l ++ post))
      ⟨(assembleAt addr pre).length, inVals.map enc, mem, σ⟩ g none :=
  lowerDiagram_stops_placed hl (placed_of_labelsAt post hlabels hsize) hasBool harity hops hin
    hstops hT hrel

omit [DecidableEq Eff] in
/-- The listing of a lowered diagram is placed in its machine code. -/
theorem placed_assemble (hl : lowerDiagram ops w = some l) :
    Placed (fun ℓ => labelOffset ℓ 0 l) (assemble l) [] l :=
  placed_listing l (lowerDiagram_binders_nodup hl) (Nat.le_of_lt (lowerDiagram_size hl))

/-- Semantic preservation of the lowering for the program `assemble l`, for a run to the
exit: the machine goes from the first opcode with the input values as the stack to the end of
the program with the output values as the stack. -/
theorem lowerDiagram_runs_assemble (hl : lowerDiagram ops w = some l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {h : Heap Nat Nat}
    {σ : Nat → Nat} {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hT : Heap.Total h σ)
    (hrel : Rel s h) :
    ∃ h' σ', Heap.Total h' σ' ∧ Nonempty (Rel s' h') ∧
      Machine.Goes cd (assemble l) ⟨0, inVals.map enc, mem, σ⟩
        ⟨(assemble l).length, outVals.map enc, mem, σ'⟩ :=
  lowerDiagram_runs_placed hl (placed_assemble hl) hasBool harity hops hin hruns hT hrel

/-- Semantic preservation of the lowering for the program `assemble l`, for a run that stops:
the run of the machine from the first opcode ends with a revert. -/
theorem lowerDiagram_stops_assemble (hl : lowerDiagram ops w = some l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : (bspec : BoxSpec S) → bspec ∈ w.boxes → (o : S.Op) → bspec.kind = .op o →
      ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {σ : Nat → Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hT : Heap.Total h σ) (hrel : Rel s h) :
    ∃ g, Machine.Ends cd (assemble l) ⟨0, inVals.map enc, mem, σ⟩ g none :=
  lowerDiagram_stops_placed hl (placed_assemble hl) hasBool harity hops hin hstops hT hrel

end Theorems

end Sonatina
