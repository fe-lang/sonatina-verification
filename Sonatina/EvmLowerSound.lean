import Sonatina.EvmLowerEquations
import Sonatina.Trajectory
import Sonatina.EvmStructuralSound
import Sonatina.EvmPositions

/-!
# The lowering of a wiring diagram to EVM code preserves its runs

The listing of a lowered diagram has a typed form with no import (`lowerDiagram_typedForm`), a
bytecode. `OpCode.Sound` is the condition on the code of an operation, as a part of a bytecode:
where the operation has a result, the bytecode goes (`Bytecode.Goes`) from the first code point
of the code to the code point after it, from the operands to the results, with a heap in the
relation `Rel` to the state; where the operation stops the run, the bytecode goes to a revert.

The theorems are generic in the signature, the semantics of its operations, the encoding `enc`
of a value as a word, and the relation `Rel` between a Layer 2 state and a heap of the storage.
For a diagram `w` with `lowerDiagram ops w = some l`:

- `lowerDiagram_goes`: a run of `w` from the input case `0` to the exit `0` is a run of each
  typed form of `l` with no import, by the structural semantics `evmSemantics`, from its first
  code point with the input values as the stack to its end with the output values as the stack,
  the same memory, and a heap related to the final state;
- `lowerDiagram_goes_stop`: a run of `w` to an operation that stops is a run of the typed form
  to a revert.

The theorems for the machine are these two with the adequacy of the structural semantics
(`closed_adequate`). For a listing placed in a program (`Placed`), `lowerDiagram_runs_placed`
and `lowerDiagram_stops_placed` give the run of the machine from the first opcode of `l` to the
first opcode after `l`, or to a revert, from the storage of a heap related to the state
(`Heap.Total`). `lowerDiagram_runs` and `lowerDiagram_stops` are the theorems in a program
`assembleAt addr (pre ++ l ++ post)` with each label of `l` at its address (`LabelsAt`), and
`lowerDiagram_runs_assemble` and `lowerDiagram_stops_assemble` are the theorems for the program
`assemble l`.

The conditions of the theorems: the code of the operation of each box of `w` is sound, the
semantics gives the number of outputs of the signature (`OpSem.OutArity`), a value is true
exactly when its word is not `0`, and the input values have the number of the ports of the
input case `0`. In the theorems with `LabelsAt`, the listing `pre ++ l` has at most `2 ^ 16`
bytes. The labels of `l` are at their addresses for the addresses of `labelOffset` in a listing
that binds no label two times (`labelsAt_labelOffset`), and `lowerDiagram_nodup_around` gives
this for code around `l` that binds keys `BlockKey.outer` only.

The proof is a forward simulation (Leroy, "Formal verification of a realistic compiler",
Communications of the ACM 52(7), 2009): `Sim` relates a configuration of the diagram to the
bytecode at the code point after the binder of the label of its destination, and one step of
the diagram is a run of the bytecode between two such points (`BoxesAt.step_sim`). The points
of a run are positions of the bytecode, and a jump goes to the binder of its label (Rouvoet,
Krebbers, Visser, "Intrinsically Typed Compilation with Nameless Labels", Proc. ACM Program.
Lang. 5 (POPL), 2021, for bytecode over interfaces of labels). A box with more than one bypass
case has one copy of its code, with the address of the code after the box on the stack (the
`Para_×` form of Lawrence, "Optimizing compilation with the Value State Dependence Graph",
University of Cambridge technical report UCAM-CL-TR-705, 2007, §5.4). The return point of the
shared code goes to the binder whose address is on the stack, and no two binders of a placed
listing have the same address (`Placed.addr_injective`).

Reference for the machine: Wood, "Ethereum: A Secure Decentralised Generalised Transaction
Ledger" (the Ethereum Yellow Paper), Section 9.
-/

set_option autoImplicit false

namespace Sonatina

open EvmLower Prelude
open scoped Prelude

/-! ### Labels after shared code -/

/-- The label after the shared code of a box for a bypass case is one of the labels after the
shared code. -/
theorem mem_afterLabels {α : Type} (i n : Nat) : ∀ (m₀ : Nat) {cases : List α} {m : Nat} {B : α},
    nth? cases m = some B → afterLabel i (m₀ + m) n ∈ afterLabels i n m₀ cases
  | _, [], _, _, h => by cases h
  | _, _ :: _, 0, _, _ => List.mem_cons_self
  | m₀, _ :: cases, m + 1, B, h => by
      have ih := mem_afterLabels i n (m₀ + 1) (cases := cases) (m := m) (B := B) h
      rw [Nat.add_assoc, Nat.add_comm 1 m] at ih
      exact List.mem_cons_of_mem _ ih

/-! ### The addresses of the binders of a placed listing -/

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

/-! ### The soundness of the code of an operation -/

section Simulation

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

/-- The code of the operation `o` is sound for the semantics `sem`, the encoding `enc` of a
value as a word, and the relation `Rel` between a state and a heap. The code is a part of a
bytecode with no import that binds no label two times, with the operands on top of the words
`rest`. Where the operation has a result, the bytecode goes from the first code point of the
code to the code point after it, with the results on top of `rest`, the same memory, and a heap
related to the new state. Where the operation stops the run, the bytecode goes to a revert. -/
structure OpCode.Sound (ops : OpCode S) (sem : OpSem S Val Part) (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Prop) (cd : CallData) (o : S.Op) : Prop where
  ok : ∀ {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}
      {addr : EvmLabel → Nat} {before : List (Point evmTarget EvmLabel)} {ψ : List Entry}
      {key : Nat → BlockKey} {args outs : List (Tagged Val)} {s s' : State Part}
      {h : Heap Nat Nat} {rest mem : List Nat},
      K.imp = [] → (binders b.listing).Nodup →
      PointsAt b.listing before (ops.code o ψ key) →
      sem.stepOutcome o args s = .ok (outs, s') → Rel s h →
      args.length + ops.extra o + rest.length ≤ 1024 →
      ∃ h', Rel s' h' ∧ Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length ((args.map enc ++ rest, mem), h))
        (Chain.start b (before ++ ops.code o ψ key).length ((outs.map enc ++ rest, mem), h'))
  stop : ∀ {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}
      {addr : EvmLabel → Nat} {before : List (Point evmTarget EvmLabel)} {ψ : List Entry}
      {key : Nat → BlockKey} {args : List (Tagged Val)} {s : State Part}
      {h : Heap Nat Nat} {rest mem : List Nat},
      K.imp = [] → (binders b.listing).Nodup →
      PointsAt b.listing before (ops.code o ψ key) →
      sem.stepOutcome o args s = .stop → Rel s h →
      args.length + ops.extra o + rest.length ≤ 1024 →
      Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length ((args.map enc ++ rest, mem), h))
        (.inl (.inl (.inl Halt.stop)))

/-! ### The bytecode at a configuration of a diagram -/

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
def Sim (w : WiringDiagram S) (enc : Tagged Val → Nat) (Rel : State Part → Heap Nat Nat → Prop)
    (addr : EvmLabel → Nat) {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
    (b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K) (mem : List Nat)
    (cfg : WiringDiagram.Config Val Part)
    (out : Fragment.Out EvmState EvmStop K (Chain.Pos b)) : Prop :=
  ∃ (lg : Landing) (before after : List (Point evmTarget EvmLabel)) (h : Heap Nat Nat),
    landing w cfg.dest = some lg ∧ cfg.vals.length = lg.bypass + lg.ins ∧
    b.listing = before ++ .label lg.label :: after ∧
    out = Chain.start b (before ++ [Point.label lg.label]).length
      ((landingStack enc addr lg cfg.vals, mem), h) ∧
    Rel cfg.state h

/-- The code of each box of a diagram is a part of the bytecode `b`, and `b` binds the label of
the exit. The bytecode has no import and binds no label two times, and the address of each of
its binders is below `2 ^ 16` and is the address of no other binder. -/
structure BoxesAt (ops : OpCode S) (w : WiringDiagram S) (addr : EvmLabel → Nat)
    {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel} (b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K) :
    Prop where
  closed : K.imp = []
  nodup : (binders b.listing).Nodup
  bound : ∀ ℓ ∈ binders b.listing, addr ℓ < 2 ^ 16
  inj : ∀ ℓ ∈ binders b.listing, ∀ ℓ' ∈ binders b.listing, addr ℓ' = addr ℓ → ℓ' = ℓ
  box : ∀ i bspec, nth? w.boxes i = some bspec →
    ∃ before c, lowerBox ops w i bspec = some c ∧ PointsAt b.listing before c
  exit : ∃ before after, b.listing = before ++ .label (exitLabel w) :: after

variable {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool} {enc : Tagged Val → Nat}
  {Rel : State Part → Heap Nat Nat → Prop} {cd : CallData} {ops : OpCode S}
  {w : WiringDiagram S} {addr : EvmLabel → Nat} {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
  {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K} {mem : List Nat}

omit [DecidableEq Eff] in
/-- The code of a bypass case of a branch box in the bytecode. -/
theorem BoxesAt.branch_entry (ctx : BoxesAt ops w addr b) {i m : Nat}
    {bspec : BoxSpec S} {boolTy : Ty} {B : List Ty} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .branch boolTy) (hB : nth? bspec.bypass m = some B) :
    ∃ before routes tT tF, nth? w.afterBox i = some routes ∧ B.length + 2 ≤ 1024 ∧
      transferAt w B.length 0 routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) = some tT ∧
      transferAt w B.length 0 routes
        (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) = some tF ∧
      PointsAt b.listing before
        (.label (boxLabel i m (1 + B.length)) :: .jump .iftrue (takenLabel i m B.length) ::
          (tF ++ .label (takenLabel i m B.length) :: tT)) := by
  obtain ⟨before, c, hc, hP⟩ := ctx.box i bspec hbox
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  unfold lowerBox at hc
  cases hr : nth? w.afterBox i with
  | none => simp only [hr] at hc; cases hc
  | some routes =>
    simp only [hr] at hc
    obtain ⟨X, c', Y, rfl, hf⟩ := concatCases_nth hc hB
    rw [Nat.zero_add] at hf
    obtain ⟨tT, tF, hd, hT, hF, rfl⟩ := branchCase_eq_some hf
    exact ⟨before ++ X, routes, tT, tF, rfl, hd, hT, hF, hP.middle⟩

omit [DecidableEq Eff] in
/-- The code of an operation box with one bypass case in the bytecode. -/
theorem BoxesAt.op_single_entry (ctx : BoxesAt ops w addr b) {i : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B : List Ty} (hbox : nth? w.boxes i = some bspec)
    (hkind : bspec.kind = .op o) (hby : bspec.bypass = [B]) :
    ∃ before routes tc, nth? w.afterBox i = some routes ∧
      (S.inVals o).length + ops.extra o + B.length ≤ 1024 ∧
      transferAt w B.length (S.outVals o).length routes
        (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary 0 0) = some tc ∧
      PointsAt b.listing before
        (.label (boxLabel i 0 ((S.inVals o).length + B.length)) ::
          (ops.code o (Entry.words B.length) (.inner i) ++ tc)) := by
  obtain ⟨before, c, hc, hP⟩ := ctx.box i bspec hbox
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  cases hby
  unfold lowerBox at hc
  cases hr : nth? w.afterBox i with
  | none => simp only [hr] at hc; cases hc
  | some routes =>
    simp only [hr] at hc
    obtain ⟨tc, hd, htc, rfl⟩ := opBoxCode_eq_some hc
    exact ⟨before, routes, tc, rfl, hd, htc, hP⟩

omit [DecidableEq Eff] in
/-- The code of an operation box with shared code in the bytecode, for the bypass case `m`: the
shared code with its return, and the code after the box for the case. -/
theorem BoxesAt.op_shared_entry (ctx : BoxesAt ops w addr b) {i m : Nat}
    {bspec : BoxSpec S} {o : S.Op} {B B₀ B₁ : List Ty} {Bs : List (List Ty)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hby : bspec.bypass = B₀ :: B₁ :: Bs) (hB : nth? bspec.bypass m = some B) :
    ∃ before before' routes rc tc, nth? w.afterBox i = some routes ∧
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
        (.label (afterLabel i m ((S.outVals o).length + B₀.length)) :: tc) := by
  obtain ⟨before, c, hc, hP⟩ := ctx.box i bspec hbox
  obtain ⟨kind, bypass⟩ := bspec
  cases hkind
  cases hby
  unfold lowerBox at hc
  cases hr : nth? w.afterBox i with
  | none => simp only [hr] at hc; cases hc
  | some routes =>
    simp only [hr] at hc
    obtain ⟨rc, ac, hd, hrc, hac, rfl⟩ := sharedBoxCode_eq_some hc
    obtain ⟨X, c', Y, rfl, hf⟩ := concatCases_nth hac hB
    rw [Nat.zero_add] at hf
    obtain ⟨hlen, tc, htc, rfl⟩ := afterCase_eq_some hf
    have h₁ : PointsAt b.listing before
        ((Point.label (sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length)
            B₀.length) ::
          (ops.code o (.ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length)
            (.inner i) ++ rc)) ++
          (X ++ Point.label (afterLabel i m ((S.outVals o).length + B₀.length)) :: tc ++ Y)) := by
      simpa only [List.cons_append, List.append_assoc] using hP
    have h₂ : PointsAt b.listing before
        ((Point.label (sharedLabel i (S.inVals o).length ((S.outVals o).length + B₀.length)
            B₀.length) ::
          (ops.code o (.ret ((S.outVals o).length + B₀.length) :: Entry.words B₀.length)
            (.inner i) ++ (rc ++ X))) ++
          (Point.label (afterLabel i m ((S.outVals o).length + B₀.length)) :: tc) ++ Y) := by
      simpa only [List.cons_append, List.append_assoc] using hP
    exact ⟨before, _, routes, rc, tc, rfl, hd, hrc, hlen, htc, h₁.left, h₂.middle⟩

omit [DecidableEq Eff] in
/-- The bytecode binds the label of a landing, and the label after a box with shared code. -/
theorem BoxesAt.landing_split (ctx : BoxesAt ops w addr b) {d : Dest} {lg : Landing}
    (h : landing w d = some lg) :
    (∃ a c, b.listing = a ++ .label lg.label :: c) ∧
      ∀ ℓ, lg.ret = some ℓ → ℓ ∈ binders b.listing := by
  cases d with
  | exit c =>
    cases c with
    | zero =>
      cases h
      exact ⟨ctx.exit, fun ℓ hℓ => by cases hℓ⟩
    | succ c => cases h
  | box i m c =>
    unfold landing at h
    cases hbx : nth? w.boxes i with
    | none => simp only [hbx] at h; cases h
    | some bspec =>
      simp only [hbx] at h
      cases hkind : bspec.kind with
      | branch boolTy =>
        obtain ⟨B, hB, rfl⟩ := boxLanding_branch hkind h
        obtain ⟨before, routes, tT, tF, _, _, _, _, hP⟩ := ctx.branch_entry hbx hkind hB
        obtain ⟨after, hs⟩ := hP.head
        exact ⟨⟨before, after, hs⟩, fun ℓ hℓ => by cases hℓ⟩
      | op o =>
        obtain ⟨B, hB, hcase⟩ := boxLanding_op hkind h
        rcases hcase with ⟨B₀, hby, rfl⟩ | ⟨B₀, B₁, Bs, hby, rfl⟩
        · obtain ⟨before, routes, tc, _, _, _, hP⟩ := ctx.op_single_entry hbx hkind hby
          obtain ⟨after, hs⟩ := hP.head
          exact ⟨⟨before, after, hs⟩, fun ℓ hℓ => by cases hℓ⟩
        · obtain ⟨before, before', routes, rc, tc, _, _, _, _, _, hPs, hPa⟩ :=
            ctx.op_shared_entry hbx hkind hby hB
          obtain ⟨after, hs⟩ := hPs.head
          obtain ⟨after', hs'⟩ := hPa.head
          refine ⟨⟨before, after, hs⟩, fun ℓ hℓ => ?_⟩
          cases hℓ
          exact mem_binders_of_split hs'

omit [DecidableEq Eff] in
/-- A return point with the address of its reference `ℓ` on the stack goes to the code point
after the binder of `ℓ`. -/
theorem BoxesAt.goes_return (ctx : BoxesAt ops w addr b) {ℓs : List EvmLabel} {ℓ : EvmLabel}
    {before f a c : List (Point evmTarget EvmLabel)} {st : List Nat} {h : Heap Nat Nat}
    (hP : PointsAt b.listing before (.ret .jump ℓs :: f)) (hℓ : b.listing = a ++ .label ℓ :: c)
    (hmem : ℓ ∈ ℓs) :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((addr ℓ :: st, mem), h))
      (Chain.start b (a ++ [Point.label ℓ]).length ((st, mem), h)) := by
  obtain ⟨after, hl⟩ := hP.head
  exact hP.goes_return ctx.closed ctx.nodup hℓ hmem fun ℓ' hℓ' =>
    ctx.inj ℓ (mem_binders_of_split hℓ) ℓ'
      (b.references_closed ctx.closed (mem_references_ret hℓ' hl))

/-! ### Routes -/

omit [DecidableEq Eff] in
/-- The words at the sources of a route, in the order of a landing, are the stack before the
jump to the landing. -/
theorem gather_order {lg : Landing} {vals : List (Tagged Val)} {Lm P : List Nat}
    (h : vals.map enc = gather Lm P) : gather Lm (lg.order P) = jumpStack enc lg vals := by
  unfold Landing.order jumpStack
  cases lg.ret with
  | none =>
    show gather Lm (P.drop lg.bypass ++ P.take lg.bypass) =
      (vals.drop lg.bypass ++ vals.take lg.bypass).map enc
    rw [gather_append, List.map_append, List.map_drop, List.map_take, h]
    unfold gather
    rw [List.map_drop, List.map_take]
  | some _ =>
    show gather Lm (rotateOnce (P.drop lg.bypass) ++ P.take lg.bypass) =
      rotateOnce ((vals.drop lg.bypass).map enc) ++ (vals.take lg.bypass).map enc
    rw [gather_append, List.map_drop, List.map_take, h]
    unfold gather
    rw [← rotateOnce_map, List.map_drop, List.map_take]

omit [DecidableEq Eff] in
/-- The jump to a landing: from the stack before the jump to the stack of the landing, at the
code point after the binder of its label. -/
theorem EvmLower.Landing.jump_goes (closed : K.imp = []) (hn : (binders b.listing).Nodup)
    {lg : Landing} {jc before a c : List (Point evmTarget EvmLabel)}
    (hj : lg.jump = some jc) (hP : PointsAt b.listing before jc)
    (hℓ : b.listing = a ++ .label lg.label :: c)
    (hret : ∀ ℓ, lg.ret = some ℓ → addr ℓ < 2 ^ 16) {vals : List (Tagged Val)}
    (hlen : vals.length = lg.bypass + lg.ins) (hb : vals.length + 2 ≤ 1024)
    {h : Heap Nat Nat} :
    Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b before.length ((jumpStack enc lg vals, mem), h))
      (Chain.start b (a ++ [Point.label lg.label]).length
        ((landingStack enc addr lg vals, mem), h)) := by
  obtain ⟨label, bypass, ins, ret⟩ := lg
  simp only at hlen hℓ hret
  have hdrop : (vals.drop bypass).length = ins := by
    rw [List.length_drop]
    omega
  have htake : (vals.take bypass).length = bypass := by
    rw [List.length_take]
    omega
  cases ret with
  | none =>
    cases hj
    refine hP.goes_goto closed hn hℓ ?_
    show ((vals.drop bypass ++ vals.take bypass).map enc).length + 1 ≤ 1024
    rw [List.length_map, List.length_append, hdrop, htake]
    omega
  | some ℓ =>
    have haℓ := hret ℓ rfl
    simp only [Landing.jump] at hj
    cases hsw : swapUnder ins with
    | none => rw [hsw] at hj; cases hj
    | some sw =>
      rw [hsw] at hj
      cases hj
      show Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length
          ((rotateOnce ((vals.drop bypass).map enc) ++ (vals.take bypass).map enc, mem), h))
        (Chain.start b (a ++ [Point.label label]).length
          (((vals.drop bypass).map enc ++ addr ℓ :: (vals.take bypass).map enc, mem), h))
      have hX : ((vals.drop bypass).map enc).length = ins := by rw [List.length_map, hdrop]
      have hY : ((vals.take bypass).map enc).length = bypass := by rw [List.length_map, htake]
      generalize (vals.drop bypass).map enc = X at hX ⊢
      generalize (vals.take bypass).map enc = Y at hY ⊢
      subst hX
      have hpush := hP.goes_pushLabel (addr := addr) (cd := cd) (st := rotateOnce X ++ Y)
        (mem := mem) (h := h) haℓ (by rw [List.length_append, length_rotateOnce]; omega)
      refine hpush.trans ?_
      cases X with
      | nil =>
        cases hsw
        exact hP.tail.goes_goto closed hn hℓ (by
          show (addr ℓ :: Y).length + 1 ≤ 1024
          rw [List.length_cons]
          omega)
      | cons x t =>
        simp only [swapUnder, List.length_cons] at hsw
        cases hso : swapOpcode t.length with
        | none => rw [hso] at hsw; cases hsw
        | some sw' =>
          rw [hso] at hsw
          cases hsw
          obtain ⟨hlt, rfl⟩ := swapOpcode_eq_some hso
          have hP' : PointsAt b.listing (before ++ [Point.jump EvmJump.pushLabel ℓ])
              (Point.plain (Opcode.swap ⟨t.length, hlt⟩) :: [Point.jump EvmJump.goto label]) :=
            hP.tail
          have hrot : rotateOnce (x :: t) ++ Y = t ++ x :: Y := List.append_assoc t [x] Y
          rw [hrot]
          rw [List.length_cons] at hlen
          have hswap := hP'.goes_swap (addr := addr) (cd := cd) (mem := mem) (h := h)
            ⟨t.length, hlt⟩ (exchange_append (addr ℓ) t x Y) (by
              simp only [List.length_cons, List.length_append]
              omega)
          refine hswap.trans (hP'.tail.goes_goto closed hn hℓ ?_)
          simp only [List.length_cons, List.length_append]
          omega

omit [DecidableEq Eff] in
/-- The code of a route takes the bytecode from the stack `outs ++ bypass` to the configuration
at the end of the route. -/
theorem BoxesAt.transfer_sim (ctx : BoxesAt ops w addr b) {nb q : Nat} {r : WireRoute}
    {tc before : List (Point evmTarget EvmLabel)} (ht : transfer w nb q r = some tc)
    (hP : PointsAt b.listing before tc) {byp outs : List (Tagged Val)} (hnb : byp.length = nb)
    (hq : outs.length = q) {d : Dest} {vals : List (Tagged Val)}
    (hr : WiringDiagram.routeVals r (byp ++ outs) = some (d, vals)) {s : State Part}
    {h : Heap Nat Nat} (hrel : Rel s h) :
    ∃ out, Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b before.length (((outs ++ byp).map enc, mem), h)) out ∧
      Sim w enc Rel addr b mem ⟨d, vals, s⟩ out := by
  obtain ⟨lg, sc, jc, hlg, hlen, hdepth, hsh, hjump, rfl⟩ := transfer_eq_some ht
  obtain ⟨hd, hpull⟩ := WiringDiagram.routeVals_eq_some.mp hr
  subst hd
  obtain ⟨hvals, hrange⟩ := pullPorts_gather enc hpull
  have hvlen : vals.length = r.portSrc.length := by
    have hl := congrArg List.length hvals
    rwa [List.length_map, length_gather] at hl
  obtain ⟨⟨a, c, hsplit⟩, hret⟩ := ctx.landing_split hlg
  subst hnb hq
  have hshuffle := hP.goes_shuffle (addr := addr) (cd := cd) (mem := mem) (h := h)
    (st := (outs ++ byp).map enc) (rest := []) hsh
    (by rw [List.length_map, List.length_append, Nat.add_comm])
    (by
      rw [List.length_map, lg.length_order]
      exact Nat.le_of_succ_le (Nat.le_of_succ_le hdepth))
  have hstack : gather ((outs ++ byp).map enc)
      ((lg.order r.portSrc).map (stackIndex byp.length outs.length)) = jumpStack enc lg vals := by
    have hg := gather_stackIndex (byp.map enc) (outs.map enc) (P := lg.order r.portSrc) (by
      intro i hi
      have hlt := hrange i (Landing.mem_order hi)
      rw [List.length_append] at hlt
      rwa [List.length_map, List.length_map])
    rw [List.length_map, List.length_map] at hg
    rw [List.map_append, hg, ← List.map_append]
    exact gather_order hvals
  rw [List.append_nil, List.append_nil, hstack] at hshuffle
  have hjmp := Landing.jump_goes (addr := addr) (cd := cd) (enc := enc) (mem := mem) (h := h)
    ctx.closed ctx.nodup hjump hP.right hsplit (fun ℓ hℓ => ctx.bound ℓ (hret ℓ hℓ))
    (hvlen.trans hlen) (by omega)
  exact ⟨_, hshuffle.trans hjmp, lg, a, c, h, hlg, hvlen.trans hlen, hsplit, rfl, hrel⟩

/-! ### Boxes -/

omit [DecidableEq Eff] in
/-- The bytecode at an operation box is at the code of the operation, with the inputs on top of
its stack; after the code of the operation, the bytecode goes through the route of the box. -/
theorem BoxesAt.op_entry (ctx : BoxesAt ops w addr b) {i m c : Nat}
    {bspec : BoxSpec S} {o : S.Op} {vals : List (Tagged Val)} {s : State Part}
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    (hbox : nth? w.boxes i = some bspec) (hkind : bspec.kind = .op o)
    (hsim : Sim w enc Rel addr b mem ⟨.box i m c, vals, s⟩ out) :
    ∃ (before : List (Point evmTarget EvmLabel)) (ψ : List Entry) (rest : List Nat)
        (h : Heap Nat Nat),
      PointsAt b.listing before (ops.code o ψ (.inner i)) ∧
      out = Chain.start b before.length
        (((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.map enc ++ rest, mem), h) ∧
      Rel s h ∧
      (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2.length + ops.extra o +
        rest.length ≤ 1024 ∧
      ∀ (routes : List (Option WireRoute)) (r : WireRoute) (outs : List (Tagged Val))
        (d' : Dest) (vals' : List (Tagged Val)) (s' : State Part) (h' : Heap Nat Nat),
        nth? w.afterBox i = some routes →
        nth? routes (Boundary.prodCase (BoxKind.op o : BoxKind S).outBoundary m 0) =
          some (some r) →
        outs.length = (S.outVals o).length →
        WiringDiagram.routeVals r
          ((WiringDiagram.splitAt (bspec.bypass.portCount m) vals).1 ++ outs) =
            some (d', vals') →
        Rel s' h' →
        ∃ out', Bytecode.Goes addr (evmSemantics cd) b
            (Chain.start b (before ++ ops.code o ψ (.inner i)).length
              ((outs.map enc ++ rest, mem), h')) out' ∧
          Sim w enc Rel addr b mem ⟨d', vals', s'⟩ out' := by
  obtain ⟨lg, a, c', h, hlg, hlen, hsplit, rfl, hrel⟩ := hsim
  simp only at hlen hrel
  have hlg' : boxLanding i m bspec = some lg := by
    simpa only [landing, hbox] using hlg
  obtain ⟨B, hB, hcase⟩ := boxLanding_op hkind hlg'
  have hport : bspec.bypass.portCount m = B.length := by
    unfold Boundary.portCount
    rw [hB]
  rw [hport, splitAt_eq]
  rcases hcase with ⟨B₀, hby, rfl⟩ | ⟨B₀, B₁, Bs, hby, rfl⟩
  · rw [hby] at hB
    cases m with
    | succ m' => cases hB
    | zero =>
      cases hB
      obtain ⟨before, routes, tc, hroutes, hdepth, htc, hP⟩ :=
        ctx.op_single_entry hbox hkind hby
      obtain ⟨after, hhead⟩ := hP.head
      have ha : a = before :=
        label_split_unique (by rw [← hsplit]; exact ctx.nodup) (hsplit.symm.trans hhead)
      subst ha
      simp only at hlen
      have hdrop : (vals.drop B.length).length = (S.inVals o).length := by
        rw [List.length_drop]
        omega
      have htake : (vals.take B.length).length = B.length := by
        rw [List.length_take]
        omega
      refine ⟨a ++ [.label _], Entry.words B.length, (vals.take B.length).map enc, h,
        hP.tail.left, ?_, hrel, ?_, ?_⟩
      · show Chain.start b _ (((vals.drop B.length ++ vals.take B.length).map enc, mem), h) = _
        rw [List.map_append]
      · show (vals.drop B.length).length + ops.extra o + ((vals.take B.length).map enc).length ≤
          1024
        rw [hdrop, List.length_map, htake]
        exact hdepth
      · intro routes' r outs d' vals' s' h' hroutes' hroute hq hnext hrel'
        rw [hroutes] at hroutes'
        cases hroutes'
        obtain ⟨r', hr', htr⟩ := transferAt_eq_some htc
        rw [hroute] at hr'
        cases hr'
        have hsim' := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem) htr
          hP.tail.right htake hq hnext hrel'
        rwa [List.map_append] at hsim'
  · obtain ⟨before, before', routes, rc, tc, hroutes, hdepth, hrc, hBlen, htc, hPs, hPa⟩ :=
      ctx.op_shared_entry hbox hkind hby hB
    obtain ⟨after, hhead⟩ := hPs.head
    have ha : a = before :=
      label_split_unique (by rw [← hsplit]; exact ctx.nodup) (hsplit.symm.trans hhead)
    subst ha
    obtain ⟨after', hhead'⟩ := hPa.head
    simp only at hlen
    have hdrop : (vals.drop B.length).length = (S.inVals o).length := by
      rw [List.length_drop]
      omega
    have htake : (vals.take B.length).length = B₀.length := by
      rw [List.length_take]
      omega
    obtain ⟨r₀, hr₀, htr⟩ := transferAt_eq_some htc
    obtain ⟨_, _, _, _, _, hdepth', _, _, _⟩ := transfer_eq_some htr
    have hℓmem : afterLabel i m ((S.outVals o).length + B₀.length) ∈
        afterLabels i ((S.outVals o).length + B₀.length) 0 (B₀ :: B₁ :: Bs) := by
      have hm := mem_afterLabels i ((S.outVals o).length + B₀.length) 0 (hby ▸ hB)
      rwa [Nat.zero_add] at hm
    refine ⟨a ++ [.label _], _,
      addr (afterLabel i m ((S.outVals o).length + B₀.length)) :: (vals.take B.length).map enc,
      h, hPs.tail.left, rfl, hrel, ?_, ?_⟩
    · show (vals.drop B.length).length + ops.extra o +
        (addr (afterLabel i m ((S.outVals o).length + B₀.length)) ::
          (vals.take B.length).map enc).length ≤ 1024
      rw [hdrop, List.length_cons, List.length_map, htake]
      exact hdepth
    · intro routes' r outs d' vals' s' h' hroutes' hroute hq hnext hrel'
      rw [hroutes] at hroutes'
      cases hroutes'
      rw [hroute] at hr₀
      cases hr₀
      have hret := hPs.tail.right
      obtain ⟨out', hgo', hsimM⟩ := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd)
        (mem := mem) htr hPa.tail htake hq hnext hrel'
      rw [List.map_append] at hgo'
      refine ⟨out', Bytecode.Goes.trans ?_ hgo', hsimM⟩
      generalize afterLabels i ((S.outVals o).length + B₀.length) 0 (B₀ :: B₁ :: Bs) = ℓs
        at hrc hℓmem
      rw [← hq] at hrc hdepth'
      cases outs with
      | nil =>
        cases hrc
        exact ctx.goes_return (st := (vals.take B.length).map enc) hret hhead' hℓmem
      | cons v outs' =>
        cases outs' with
        | nil =>
          cases hrc
          exact (hret.goes_swap (st' := addr (afterLabel i m ((S.outVals o).length +
              B₀.length)) :: enc v :: (vals.take B.length).map enc) ⟨0, by decide⟩ rfl
              (by simp only [List.length_cons, List.length_map, htake]; omega)).trans
            (ctx.goes_return (st := enc v :: (vals.take B.length).map enc) hret.tail hhead'
              hℓmem)
        | cons _ _ => cases hrc

/-! ### The simulation of the steps of a diagram -/

/-- One step of the diagram is a run of the bytecode. -/
theorem BoxesAt.step_sim (ctx : BoxesAt ops w addr b)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {cfg cfg' : WiringDiagram.Config Val Part}
    (hstep : WiringDiagram.Step sem asBool w cfg cfg')
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    (hsim : Sim w enc Rel addr b mem cfg out) :
    ∃ out', Bytecode.Goes addr (evmSemantics cd) b out out' ∧
      Sim w enc Rel addr b mem cfg' out' := by
  cases hstep with
  | @op i m c bspec routes o vals outs vals' s s' r d' hbox hroutes hkind hstep hroute hnext =>
    have hbox' : nth? w.boxes i = some bspec := by rw [nth?_eq_getElem?]; exact hbox
    obtain ⟨before, ψ, rest, h, hP, rfl, hrel, hdepth, hcont⟩ :=
      ctx.op_entry (cd := cd) hbox' hkind hsim
    have hsound := hops bspec (List.mem_of_getElem? hbox) o hkind
    have hout := (sem.stepGlobal_eq_some_iff o _ s (outs, s')).mp hstep
    obtain ⟨h', hrel', hgo⟩ := hsound.ok (addr := addr) (rest := rest) (mem := mem) ctx.closed
      ctx.nodup hP hout hrel hdepth
    have hq : outs.length = (S.outVals o).length := by
      unfold OpSem.stepGlobal at hstep
      cases he : sem.eval o (WiringDiagram.splitAt (bspec.bypass.portCount m) vals).2
          (readFootprint s (S.effects o)) with
      | none => rw [he] at hstep; cases hstep
      | some res =>
        rw [he] at hstep
        cases hstep
        exact harity _ _ _ _ _ he
    obtain ⟨out', hgo', hsim'⟩ := hcont routes r outs d' vals' s' h'
      (by rw [nth?_eq_getElem?]; exact hroutes) (by rw [nth?_eq_getElem?]; exact hroute) hq
      hnext hrel'
    exact ⟨out', hgo.trans hgo', hsim'⟩
  | @branch i m c bspec routes boolTy vals vals' v bv s r d' hbox hroutes hkind hin hbool hroute
      hnext =>
    have hbox' : nth? w.boxes i = some bspec := by rw [nth?_eq_getElem?]; exact hbox
    obtain ⟨lg, a, c', h, hlg, hlen, hsplit, rfl, hrel⟩ := hsim
    simp only at hlen hrel
    have hlg' : boxLanding i m bspec = some lg := by
      simpa only [landing, hbox'] using hlg
    obtain ⟨B, hB, rfl⟩ := boxLanding_branch hkind hlg'
    have hport : bspec.bypass.portCount m = B.length := by
      unfold Boundary.portCount
      rw [hB]
    rw [hport, splitAt_eq] at hin hnext
    simp only at hin hnext hlen
    obtain ⟨before, routes', tT, tF, hroutes', hdepth, hT, hF, hP⟩ :=
      ctx.branch_entry hbox' hkind hB
    have hroutes'' : nth? w.afterBox i = some routes := by
      rw [nth?_eq_getElem?]
      exact hroutes
    rw [hroutes'] at hroutes''
    cases hroutes''
    obtain ⟨after, hhead⟩ := hP.head
    have ha : a = before :=
      label_split_unique (by rw [← hsplit]; exact ctx.nodup) (hsplit.symm.trans hhead)
    subst ha
    have hstk : landingStack enc addr ⟨boxLabel i m (1 + B.length), B.length, 1, none⟩ vals =
        enc v :: (vals.take B.length).map enc := by
      show (vals.drop B.length ++ vals.take B.length).map enc = _
      rw [hin]
      rfl
    show ∃ out', Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b (a ++ [Point.label (boxLabel i m (1 + B.length))]).length
          ((landingStack enc addr ⟨boxLabel i m (1 + B.length), B.length, 1, none⟩ vals, mem),
            h)) out' ∧ _
    rw [hstk]
    have htake : (vals.take B.length).length = B.length := by
      rw [List.length_take]
      omega
    have hP₁ := hP.tail
    obtain ⟨afterT, hsplitT⟩ := hP₁.tail.right.head
    have hYlen : ((vals.take B.length).map enc).length + 2 ≤ 1024 := by
      rw [List.length_map, htake]
      exact hdepth
    cases bv with
    | false =>
      have hz : enc v = 0 := by
        have hiff := hasBool v false hbool
        cases hv : enc v with
        | zero => rfl
        | succ n => exact Bool.noConfusion (hiff.mp (by rw [hv]; exact Nat.succ_ne_zero n))
      rw [hz]
      obtain ⟨r', hr', htr⟩ := transferAt_eq_some hF
      have hroute' : nth? routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 1) =
            some (some r) := by
        rw [nth?_eq_getElem?]
        exact hroute
      rw [hroute'] at hr'
      cases hr'
      have hskip := hP₁.goes_iftrue_skipped (addr := addr) (cd := cd)
        (st := (vals.take B.length).map enc) (mem := mem) (h := h) hYlen
      obtain ⟨out', hgo', hsimM⟩ := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd)
        (mem := mem) (outs := []) htr hP₁.tail.left htake rfl
        (by rw [List.append_nil]; exact hnext) hrel
      exact ⟨out', hskip.trans hgo', hsimM⟩
    | true =>
      have hnz : enc v ≠ 0 := (hasBool v true hbool).mpr rfl
      obtain ⟨r', hr', htr⟩ := transferAt_eq_some hT
      have hroute' : nth? routes
          (Boundary.prodCase (BoxKind.branch (S := S) boolTy).outBoundary m 0) =
            some (some r) := by
        rw [nth?_eq_getElem?]
        exact hroute
      rw [hroute'] at hr'
      cases hr'
      have htaken := hP₁.goes_iftrue_taken (addr := addr) (cd := cd)
        (st := (vals.take B.length).map enc) (mem := mem) (h := h) ctx.closed ctx.nodup hsplitT
        hnz hYlen
      obtain ⟨out', hgo', hsimM⟩ := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd)
        (mem := mem) (outs := []) htr hP₁.tail.right.tail htake rfl
        (by rw [List.append_nil]; exact hnext) hrel
      exact ⟨out', htaken.trans hgo', hsimM⟩

/-- A sequence of steps of the diagram is a run of the bytecode. -/
theorem BoxesAt.steps_sim (ctx : BoxesAt ops w addr b)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {cfg cfg' : WiringDiagram.Config Val Part}
    (hsteps : WiringDiagram.Steps sem asBool w cfg cfg') :
    ∀ {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)},
      Sim w enc Rel addr b mem cfg out →
      ∃ out', Bytecode.Goes addr (evmSemantics cd) b out out' ∧
        Sim w enc Rel addr b mem cfg' out' := by
  induction hsteps with
  | refl c => exact fun {out} h => ⟨out, Bytecode.Goes.refl (b := b) out, h⟩
  | head hstep _ ih =>
    intro out h
    obtain ⟨o₁, hg₁, h₁⟩ := ctx.step_sim hasBool harity hops hstep h
    obtain ⟨o₂, hg₂, h₂⟩ := ih h₁
    exact ⟨o₂, hg₁.trans hg₂, h₂⟩

/-- At an operation that stops the run of the diagram, the bytecode goes to a revert. -/
theorem BoxesAt.stop_sim (ctx : BoxesAt ops w addr b)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {cfg : WiringDiagram.Config Val Part} (hstop : WiringDiagram.StopsAt sem w cfg)
    {out : Fragment.Out EvmState EvmStop K (Chain.Pos b)}
    (hsim : Sim w enc Rel addr b mem cfg out) :
    Bytecode.Goes addr (evmSemantics cd) b out (.inl (.inl (.inl Halt.stop))) := by
  obtain ⟨i, m, c, bspec, o, hd, hbox, hkind, hstop⟩ := hstop
  obtain ⟨d, vals, s⟩ := cfg
  simp only at hd hstop
  subst hd
  have hbox' : nth? w.boxes i = some bspec := by rw [nth?_eq_getElem?]; exact hbox
  obtain ⟨before, ψ, rest, h, hP, rfl, hrel, hdepth, _⟩ :=
    ctx.op_entry (cd := cd) hbox' hkind hsim
  exact (hops bspec (List.mem_of_getElem? hbox) o hkind).stop ctx.closed ctx.nodup hP hstop hrel
    hdepth

end Simulation

/-! ### The theorems -/

section Theorems

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type} {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
  {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Prop} {cd : CallData}
  {ops : OpCode S} {w : WiringDiagram S} {addr : EvmLabel → Nat} {code : List Opcode}
  {l pre : List (Point evmTarget EvmLabel)} {ψ₁ ψ₂ : List Entry} {K : Intf EvmLabel}
  {b : Bytecode evmTarget Prod.snd ψ₁ ψ₂ K}

omit [DecidableEq Eff] in
/-- The code of each box of a lowered diagram is a part of a typed form of its listing. -/
theorem boxesAt_of_listing (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ) :
    BoxesAt ops w addr b := by
  have hn := lowerDiagram_binders_nodup hl
  obtain ⟨ec, bc, hec, hbc, rfl, _⟩ := lowerDiagram_eq_some hl
  refine ⟨closed, by rw [hb]; exact hn, by rw [hb]; exact hbound, by rw [hb]; exact hinj,
    fun i bspec hbox => ?_, ?_⟩
  · obtain ⟨X, c, Y, rfl, hc⟩ := concatCases_nth hbc hbox
    rw [Nat.zero_add] at hc
    exact ⟨ec ++ X, c, hc, Y ++ [.label (exitLabel w)], by
      rw [hb]
      simp only [List.append_assoc]⟩
  · exact ⟨ec ++ bc, [], by
      rw [hb]
      simp only [List.append_assoc]⟩

omit [DecidableEq Eff] in
/-- The code of the entry route takes the bytecode from the input values to the first
configuration of a run. -/
theorem lowerDiagram_entry_sim (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (ctx : BoxesAt ops w addr b) {inVals : List (Tagged Val)}
    (hin : inVals.length = w.outerIn.portCount 0)
    {r : WireRoute} {d : Dest} {vals : List (Tagged Val)}
    (hentry : w.entry[0]? = some (some r))
    (hroute : WiringDiagram.routeVals r inVals = some (d, vals)) {s : State Part}
    {h : Heap Nat Nat} (hrel : Rel s h) {mem : List Nat} :
    ∃ out, Bytecode.Goes addr (evmSemantics cd) b
        (Chain.start b 0 ((inVals.map enc, mem), h)) out ∧
      Sim w enc Rel addr b mem ⟨d, vals, s⟩ out := by
  obtain ⟨ec, bc, hec, hbc, rfl, _⟩ := lowerDiagram_eq_some hl
  obtain ⟨r', hr', htr⟩ := transferAt_eq_some hec
  have hentry' : nth? w.entry 0 = some (some r) := by
    rw [nth?_eq_getElem?]
    exact hentry
  rw [hentry'] at hr'
  cases hr'
  have hP : PointsAt b.listing [] ec := ⟨bc ++ [.label (exitLabel w)], by
    rw [hb]
    rfl⟩
  have hs := ctx.transfer_sim (enc := enc) (Rel := Rel) (cd := cd) (mem := mem) (byp := [])
    (outs := inVals) htr hP rfl hin hroute hrel
  rwa [List.append_nil] at hs

/-- A run of a diagram is a run of a typed form of its listing with no import: from the first
code point with the input values as the stack to the end of the bytecode with the output values
as the stack, the same memory, and a heap related to the final state. -/
theorem lowerDiagram_goes (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {h : Heap Nat Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hrel : Rel s h) :
    ∃ h', Rel s' h' ∧ Bytecode.Goes addr (evmSemantics cd) b
      (Chain.start b 0 ((inVals.map enc, mem), h))
      (.inl (.inr (none, ((outVals.map enc, mem), h')))) := by
  obtain ⟨r, d, vals, hentry, hroute, hsteps⟩ := hruns
  have ctx := boxesAt_of_listing (addr := addr) hl hb closed hbound hinj
  obtain ⟨out, hgo, hsim⟩ := lowerDiagram_entry_sim (enc := enc) (Rel := Rel) (cd := cd)
    (mem := mem) hl hb ctx hin hentry hroute hrel
  obtain ⟨out', hgo', hsim'⟩ := ctx.steps_sim hasBool harity hops hsteps hsim
  obtain ⟨lg, a, c, h', hlg, hlen, hsplit, rfl, hrel'⟩ := hsim'
  simp only at hrel'
  cases hlg
  obtain ⟨ec, bc, _, _, hl', _⟩ := lowerDiagram_eq_some hl
  have hend : b.listing = (ec ++ bc) ++ Point.label (exitLabel w) :: [] := by
    rw [hb, hl']
    simp only [List.append_assoc]
  have ha : a = ec ++ bc :=
    label_split_unique (by rw [← hsplit]; exact ctx.nodup) (hsplit.symm.trans hend)
  subst ha
  have hgo'' : Bytecode.Goes addr (evmSemantics cd) b out
      (Chain.start b ((ec ++ bc) ++ [Point.label (exitLabel w)]).length
        (((outVals.drop 0 ++ outVals.take 0).map enc, mem), h')) := hgo'
  have hlen' : ((ec ++ bc) ++ [Point.label (exitLabel w)]).length =
      (Bytecode.listing b).length := by
    rw [hend]
  rw [hlen', List.drop_zero, List.take_zero, List.append_nil] at hgo''
  have hfin : Chain.start (E := EvmStop) b (Bytecode.listing b).length
      ((outVals.map enc, mem), h') = .inl (.inr (none, ((outVals.map enc, mem), h'))) :=
    Bytecode.start_length b _
  exact ⟨h', hrel', hgo.trans
    (Eq.mp (congrArg (fun x => Bytecode.Goes addr (evmSemantics cd) b out x) hfin) hgo'')⟩

/-- A run of a diagram to an operation that stops is a run of a typed form of its listing with
no import, from the first code point with the input values as the stack to a revert. -/
theorem lowerDiagram_goes_stop (hl : lowerDiagram ops w = some l) (hb : b.listing = l)
    (closed : K.imp = []) (hbound : ∀ ℓ ∈ binders l, addr ℓ < 2 ^ 16)
    (hinj : ∀ ℓ ∈ binders l, ∀ ℓ' ∈ binders l, addr ℓ' = addr ℓ → ℓ' = ℓ)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {mem : List Nat}
    (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hrel : Rel s h) :
    Bytecode.Goes addr (evmSemantics cd) b (Chain.start b 0 ((inVals.map enc, mem), h))
      (.inl (.inl (.inl Halt.stop))) := by
  obtain ⟨r, d, vals, cfg, hentry, hroute, hsteps, hstop⟩ := hstops
  have ctx := boxesAt_of_listing (addr := addr) hl hb closed hbound hinj
  obtain ⟨out, hgo, hsim⟩ := lowerDiagram_entry_sim (enc := enc) (Rel := Rel) (cd := cd)
    (mem := mem) hl hb ctx hin hentry hroute hrel
  obtain ⟨out', hgo', hsim'⟩ := ctx.steps_sim hasBool harity hops hsteps hsim
  exact (hgo.trans hgo').trans (ctx.stop_sim hops hstop hsim')

omit [DecidableEq Eff] in
/-- The input values of a lowered diagram are at most 1024 words. -/
theorem lowerDiagram_inputs_le (hl : lowerDiagram ops w = some l) :
    w.outerIn.portCount 0 ≤ 1024 := by
  obtain ⟨ec, bc, hec, _, _, _⟩ := lowerDiagram_eq_some hl
  obtain ⟨r, _, htr⟩ := transferAt_eq_some hec
  obtain ⟨_, _, _, _, _, hdepth, _, _, _⟩ := transfer_eq_some htr
  omega

/-- A run of a diagram is a run of the machine through the placed listing of the diagram:
from the first opcode of the listing with the input values as the stack to the first opcode
after the listing with the output values as the stack. The storage at the start is the storage
of a heap related to the state, and the storage at the end is the storage of a heap related to
the final state. -/
theorem lowerDiagram_runs_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {h : Heap Nat Nat}
    {σ : Nat → Nat} {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hT : Heap.Total h σ)
    (hrel : Rel s h) :
    ∃ h' σ', Heap.Total h' σ' ∧ Rel s' h' ∧
      Machine.Goes cd code ⟨pcAfter addr pre, inVals.map enc, mem, σ⟩
        ⟨pcAfter addr (pre ++ l), outVals.map enc, mem, σ'⟩ := by
  obtain ⟨K, b, hof, closed⟩ := lowerDiagram_typedForm hl
  have hb : b.listing = l := Bytecode.listing_ofListing hof
  obtain ⟨h', hrel', hgo⟩ := lowerDiagram_goes (addr := addr) (cd := cd) (mem := mem) hl hb
    closed (fun ℓ hℓ => (hP.binder_target hℓ).1)
    (fun ℓ hℓ ℓ' hℓ' e => hP.addr_injective hℓ hℓ' e) hasBool harity hops hin hruns hrel
  obtain ⟨run⟩ := hgo.runs
  have hP' : Placed addr code pre b.listing := by
    rw [hb]
    exact hP
  have hpost := closed_adequate (cd := cd) b closed pre hP' ((inVals.map enc, mem), h) hT
    (by
      show (inVals.map enc).length ≤ 1024
      rw [List.length_map, hin]
      exact lowerDiagram_inputs_le hl) _ run
  obtain ⟨σ', hT', hgoM, _⟩ := hpost
  rw [hb] at hgoM
  exact ⟨h', σ', hT', hrel', hgoM⟩

/-- A run of a diagram to an operation that stops is a run of the machine, from the first
opcode of the placed listing of the diagram, that ends with a revert. -/
theorem lowerDiagram_stops_placed (hl : lowerDiagram ops w = some l)
    (hP : Placed addr code pre l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {σ : Nat → Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hT : Heap.Total h σ) (hrel : Rel s h) :
    ∃ g, Machine.Ends cd code ⟨pcAfter addr pre, inVals.map enc, mem, σ⟩ g none := by
  obtain ⟨K, b, hof, closed⟩ := lowerDiagram_typedForm hl
  have hb : b.listing = l := Bytecode.listing_ofListing hof
  have hgo := lowerDiagram_goes_stop (addr := addr) (cd := cd) (mem := mem) hl hb
    closed (fun ℓ hℓ => (hP.binder_target hℓ).1)
    (fun ℓ hℓ ℓ' hℓ' e => hP.addr_injective hℓ hℓ' e) hasBool harity hops hin hstops hrel
  obtain ⟨run⟩ := hgo.runs
  have hP' : Placed addr code pre b.listing := by
    rw [hb]
    exact hP
  exact closed_adequate (cd := cd) b closed pre hP' ((inVals.map enc, mem), h) hT
    (by
      show (inVals.map enc).length ≤ 1024
      rw [List.length_map, hin]
      exact lowerDiagram_inputs_le hl) _ run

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
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {h : Heap Nat Nat}
    {σ : Nat → Nat} {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hT : Heap.Total h σ)
    (hrel : Rel s h) :
    ∃ h' σ', Heap.Total h' σ' ∧ Rel s' h' ∧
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
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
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
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals outVals : List (Tagged Val)} {s s' : State Part} {h : Heap Nat Nat}
    {σ : Nat → Nat} {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hruns : w.Runs sem asBool 0 inVals s 0 outVals s') (hT : Heap.Total h σ)
    (hrel : Rel s h) :
    ∃ h' σ', Heap.Total h' σ' ∧ Rel s' h' ∧
      Machine.Goes cd (assemble l) ⟨0, inVals.map enc, mem, σ⟩
        ⟨(assemble l).length, outVals.map enc, mem, σ'⟩ :=
  lowerDiagram_runs_placed hl (placed_assemble hl) hasBool harity hops hin hruns hT hrel

/-- Semantic preservation of the lowering for the program `assemble l`, for a run that stops:
the run of the machine from the first opcode ends with a revert. -/
theorem lowerDiagram_stops_assemble (hl : lowerDiagram ops w = some l)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true)) (harity : sem.OutArity)
    (hops : ∀ bspec ∈ w.boxes, ∀ o, bspec.kind = .op o → ops.Sound sem enc Rel cd o)
    {inVals : List (Tagged Val)} {s : State Part} {h : Heap Nat Nat} {σ : Nat → Nat}
    {mem : List Nat} (hin : inVals.length = w.outerIn.portCount 0)
    (hstops : w.Stops sem asBool 0 inVals s) (hT : Heap.Total h σ) (hrel : Rel s h) :
    ∃ g, Machine.Ends cd (assemble l) ⟨0, inVals.map enc, mem, σ⟩ g none :=
  lowerDiagram_stops_placed hl (placed_assemble hl) hasBool harity hops hin hstops hT hrel

end Theorems

end Sonatina
