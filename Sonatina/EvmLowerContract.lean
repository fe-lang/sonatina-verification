import Sonatina.DiagramContract
import Sonatina.BytecodeContract
import Sonatina.EvmLowerSound

/-!
# The lowering of a wiring diagram as a verified implementation

Packages the Layer 2 → Layer 3 lowering into a `VerifiedImpl` from the diagram run contract
(`WiringDiagram.runSpec`) to the bytecode run contract (`Bytecode.runSpec`), and composes it
with Layer 2 tail sharing via `VerifiedImpl.trans`:

- `EvmLower.decode`, `EvmLower.matchesOfEnds`: decodes a bytecode response into a diagram call
  response and transfers `EvmLower.Ends` into `WiringDiagram.Matches`;
- `EvmLower.lowerImpl`: lowers the diagram, computes the typed form of its listing, and makes
  one call of `Bytecode.RunInterface`;
- `EvmLower.TypedForm`: certifying typed-form data for a lowered diagram;
- `EvmLower.lowerVerified`: general verified implementation given a call condition `Q`, a
  `TypedForm` extractor, and a run map;
- `EvmLower.LowerCond`, `EvmLower.lowerDiagramVerified`: concrete call condition and
  instantiation via `lowerDiagram_run`;
- `EvmLower.shareThenLower`, `EvmLower.shareThenLowerImpl`: tail sharing followed by lowering,
  composed with `VerifiedImpl.trans`.

Every declaration in this module is axiom-free.

References: Aberlé, "Compositional Program Verification with Polynomial Functors in Dependent
Type Theory", arXiv:2604.01303, 2026, for `VerifiedImpl` and `VerifiedImpl.trans`.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container ListNat
open scoped Prelude
open WiringDiagram (RunCall RunInterface RunPre runSpec Matches End Run entryConfig Config
  shareVerified share)

namespace EvmLower

section Contract

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

private def contractTakeOfGe {α : Type} : (xs : List α) → (k : Nat) → xs.length ≤ k → xs.take k ≡ xs
  | [], 0, _ => .refl
  | [], _ + 1, _ => .refl
  | _ :: _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | x :: xs, k + 1, h => Identity.cong (x :: ·) (contractTakeOfGe xs k (Nat.le_of_succ_le_succ h))

private def contractDropOfGe {α : Type} : (xs : List α) → (k : Nat) → xs.length ≤ k → xs.drop k ≡ []
  | [], 0, _ => .refl
  | [], _ + 1, _ => .refl
  | _ :: _, 0, h => False.elim (Nat.not_succ_le_zero _ h)
  | _ :: xs, k + 1, h => contractDropOfGe xs k (Nat.le_of_succ_le_succ h)

private def contractTakeAppendDrop {α : Type} : (k : Nat) → (xs : List α) →
    xs.take k ++ xs.drop k ≡ xs
  | 0, _ => .refl
  | _ + 1, [] => .refl
  | k + 1, x :: xs => Identity.cong (x :: ·) (contractTakeAppendDrop k xs)

private theorem contract_length_drop {α : Type} : ∀ (k : Nat) (xs : List α),
    (xs.drop k).length = xs.length - k
  | 0, _ => rfl
  | k + 1, [] => (Nat.zero_sub (k + 1)).symm
  | k + 1, _ :: xs => (contract_length_drop k xs).trans (Nat.succ_sub_succ xs.length k).symm

private theorem contract_sub_self : ∀ a : Nat, a - a = 0
  | 0 => rfl
  | a + 1 => (Nat.succ_sub_succ a a).trans (contract_sub_self a)

/-- The interface of the runs of EVM bytecode from its start. -/
abbrev EvmRuns : Container.{0, 0} :=
  Bytecode.RunInterface (L := EvmLabel) evmTarget Prod.snd EvmState EvmStop

/-- The response of a call of a diagram from the response of its bytecode: a stop of the machine
is the stop of the call, the end of the bytecode is the exit `0` with the stack-resident outputs
concatenated with any spilled outputs read from slots `[0, nOut - outerStk K nOut)` and the
storage heap, and each other response is a fault. -/
def decode (K nOut : Nat) {I : Intf EvmLabel} :
    Response EvmState EvmStop I → Halt ⊕ (Nat × List Nat × Heap Nat Nat)
  | .inl (.inl e) => .inl e
  | .inl (.inr _) => .inl .fault
  | .inr (none, s) =>
      if K = 0 then .inr (0, s.1, s.2.2)
      else
        match EvmState.memReadSlice s.2.1 0 (nOut - outerStk K nOut) with
        | some spilled => .inr (0, s.1 ++ spilled, s.2.2)
        | none => .inl .fault
  | .inr (some _, _) => .inl .fault

/-- Initial EVM state for entering `w`: for `K = 0`, all encoded arguments sit on the stack with
memory `mh₀`; for `K > 0`, the first `outerStk K nIn` sit on the stack and the remaining arguments
are written into spill slots `[0, nIn - outerStk K nIn)` of `mh₀`. -/
def initState (w : WiringDiagram S) (enc : Tagged Val → Nat) (mh₀ : Heap Nat Nat)
    (args : List (Tagged Val)) (sh : Heap Nat Nat) : EvmState :=
  let K := diagramSpillSlots w
  let nStk := outerStk K (w.outerIn.portCount 0)
  let ws := args.map enc
  if K = 0 then (ws, (mh₀, sh))
  else (ws.take nStk, (MemCells.writeFrom mh₀ 0 (ws.drop nStk), sh))

/-- The response at the end of a run of a diagram agrees with the end, after `decode`. -/
def matchesOfEnds (w : WiringDiagram S) {I : Intf EvmLabel} {enc : Tagged Val → Nat}
    {Rel : State Part → Heap Nat Nat → Type} {MemF : Heap Nat Nat → Type} :
    (e : End Val Part) → (y : Response EvmState EvmStop I) → Ends w enc Rel MemF e y →
      Matches enc Rel e (decode (diagramSpillSlots w) (w.outerOut.portCount 0) y)
  | .inl _, _, p => Identity.cong (decode (diagramSpillSlots w) (w.outerOut.portCount 0)) p
  | .inr out, y, ⟨mh', sh', spill', exit, houtLen, py, hspLen, hspTake, hMem, rel⟩ =>
    let Ksp := diagramSpillSlots w
    let nOut := w.outerOut.portCount 0
    let nStk := outerStk Ksp nOut
    let hdec : decode Ksp nOut y ≡ Sum.inr (0, out.2.1.map enc, sh') :=
      match (inferInstance : Decidable (Ksp = 0)) with
      | isTrue h0 =>
          have hstkEq : nStk = nOut := by
            change outerStk Ksp nOut = nOut
            unfold outerStk
            rw [if_pos h0]
          have hlenLe : (out.2.1.map enc).length ≤ nStk := by
            rw [length_map_eq, houtLen, hstkEq]
            exact Nat.le_refl nOut
          let h1 : decode Ksp nOut y ≡
              decode Ksp nOut (Sum.inr (none, ((out.2.1.map enc).take nStk, (mh', sh')))) :=
            Identity.cong (decode Ksp nOut) py
          let h2 : decode Ksp nOut (Sum.inr (none, ((out.2.1.map enc).take nStk, (mh', sh')))) ≡
              (Sum.inr (0, (out.2.1.map enc).take nStk, sh') : Halt ⊕ (Nat × List Nat × Heap Nat Nat)) :=
            iteTrue _ h0
          let h3 : (Sum.inr (0, (out.2.1.map enc).take nStk, sh') : Halt ⊕ (Nat × List Nat × Heap Nat Nat)) ≡
              Sum.inr (0, out.2.1.map enc, sh') :=
            Identity.cong (fun st => Sum.inr (0, st, sh')) (contractTakeOfGe (out.2.1.map enc) nStk hlenLe)
          (h1.trans h2).trans h3
      | isFalse hne =>
          have hle : nOut - nStk ≤ spill'.length := hspLen.symm ▸ outerOutSpill_le_spillSlots w
          let hread : EvmState.memReadSlice mh' 0 (nOut - nStk) ≡ some (spill'.take (nOut - nStk)) :=
            MemCells.readPrefix hMem (nOut - nStk) hle
          let hspEq : spill'.take (nOut - nStk) ≡ (out.2.1.map enc).drop nStk :=
            (Identity.cong (fun k => spill'.take (k - nStk))
              (identityOfNatEq nOut out.2.1.length houtLen.symm)).trans hspTake
          let hjoin : (out.2.1.map enc).take nStk ++ spill'.take (nOut - nStk) ≡ out.2.1.map enc :=
            (Identity.cong ((out.2.1.map enc).take nStk ++ ·) hspEq).trans
              (contractTakeAppendDrop nStk (out.2.1.map enc))
          let h1 : decode Ksp nOut y ≡
              decode Ksp nOut (Sum.inr (none, ((out.2.1.map enc).take nStk, (mh', sh')))) :=
            Identity.cong (decode Ksp nOut) py
          let h2 : decode Ksp nOut (Sum.inr (none, ((out.2.1.map enc).take nStk, (mh', sh')))) ≡
              (match EvmState.memReadSlice mh' 0 (nOut - nStk) with
                | some spilled => Sum.inr (0, (out.2.1.map enc).take nStk ++ spilled, sh')
                | none => Sum.inl .fault) := iteFalse _ hne
          let h3 : (match EvmState.memReadSlice mh' 0 (nOut - nStk) with
                | some spilled => Sum.inr (0, (out.2.1.map enc).take nStk ++ spilled, sh')
                | none => Sum.inl .fault) ≡
              (Sum.inr (0, (out.2.1.map enc).take nStk ++ spill'.take (nOut - nStk), sh') :
                Halt ⊕ (Nat × List Nat × Heap Nat Nat)) :=
            Identity.cong
              (fun o => match o with
                | some spilled => (Sum.inr (0, (out.2.1.map enc).take nStk ++ spilled, sh') :
                    Halt ⊕ (Nat × List Nat × Heap Nat Nat))
                | none => Sum.inl .fault)
              hread
          let h4 : (Sum.inr (0, (out.2.1.map enc).take nStk ++ spill'.take (nOut - nStk), sh') :
                Halt ⊕ (Nat × List Nat × Heap Nat Nat)) ≡ Sum.inr (0, out.2.1.map enc, sh') :=
            Identity.cong (fun st => Sum.inr (0, st, sh')) hjoin
          ((h1.trans h2).trans h3).trans h4
    ⟨sh', Identity.transport
      (fun k => decode Ksp nOut y ≡ Sum.inr (k, out.2.1.map enc, sh')) exit.symm hdec, rel⟩

/-- The call of a typed form of a listing from the state `s`. A listing with no typed form is a
fault. -/
def callTyped (K nOut : Nat) (ψ₁ ψ₂ : List Entry) (s : EvmState) :
    Option ((I : Intf EvmLabel) × Bytecode evmTarget Prod.snd ψ₁ ψ₂ I) →
      Free EvmRuns (Halt ⊕ (Nat × List Nat × Heap Nat Nat))
  | none => .pure (.inl .fault)
  | some t => .request ⟨ψ₁, ψ₂, t.1, t.2, s⟩ (fun y => .pure (decode K nOut y))

/-- The call of the listing of the diagram `w` from the state `s`. A diagram with no listing is
a fault. -/
def callListing (w : WiringDiagram S) (s : EvmState) :
    Option (List (Point evmTarget EvmLabel)) →
      Free EvmRuns (Halt ⊕ (Nat × List Nat × Heap Nat Nat))
  | none => .pure (.inl .fault)
  | some l =>
    let K := diagramSpillSlots w
    callTyped K (w.outerOut.portCount 0)
      (Entry.words (outerStk K (w.outerIn.portCount 0)))
      (Entry.words (outerStk K (w.outerOut.portCount 0))) s
      (Bytecode.ofListing Prod.snd _ _ l)

/-- The lowering as an implementation: a call of a diagram is one call of the typed form of its
listing, from `initState`. -/
def lowerImpl (ops : OpCode S) (enc : Tagged Val → Nat) (mh₀ : Heap Nat Nat) :
    Impl (RunInterface S Val Part Nat (Heap Nat Nat)) EvmRuns :=
  fun a => callListing a.diagram (initState a.diagram enc mh₀ a.args a.concrete)
    (lowerDiagram ops a.diagram)

/-- The typed form of the listing of a diagram, as data. -/
structure TypedForm (ops : OpCode S) (w : WiringDiagram S) : Type where
  /-- The listing of the diagram. -/
  listing : List (Point evmTarget EvmLabel)
  /-- The lowering of the diagram gives the listing. -/
  lowers : lowerDiagram ops w ≡ some listing
  /-- The interface of the typed form. -/
  intf : Intf EvmLabel
  /-- The typed form. -/
  code : Bytecode evmTarget Prod.snd
    (Entry.words (outerStk (diagramSpillSlots w) (w.outerIn.portCount 0)))
    (Entry.words (outerStk (diagramSpillSlots w) (w.outerOut.portCount 0))) intf
  /-- The listing has the typed form. -/
  typed : Bytecode.ofListing Prod.snd _ _ listing ≡ some ⟨intf, code⟩

/-- Trivial empty-spill framing for any initial memory heap `mh₀`. -/
def emptySpillStar (mh₀ : Heap Nat Nat) : PRSA.Star (MemCells 0 []) (fun h => h ≡ mh₀) mh₀ :=
  { left := PRSA.unit
    right := mh₀
    px := PRSA.eqvRefl _
    sep := PRSA.idLeft mh₀
    qx := .refl }

/-- The lowering is a verified implementation, for a condition `Q` of a call that gives the
typed form of the listing of its diagram and, from a run of the diagram, a run of the typed form
to a response at the end of the run. -/
def lowerVerified {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type}
    {Q : RunCall S Val Part (Heap Nat Nat) → Type} (ops : OpCode S)
    (MemF : Heap Nat Nat → Type) (mh₀ : Heap Nat Nat)
    (addr : EvmLabel → Nat) (cd : CallData)
    (form : (a : RunCall S Val Part (Heap Nat Nat)) → Q a → TypedForm ops a.diagram)
    (runMap : (a : RunCall S Val Part (Heap Nat Nat)) → (q : Q a) → {c : Config Val Part} →
      {e : End Val Part} → entryConfig a.diagram a.inCase a.args a.state ≡ some c →
      Run sem asBool a.diagram c e → Rel a.state a.concrete →
      (y : Response EvmState EvmStop (form a q).intf) ×
        Bytecode.runs addr (evmSemantics cd) (form a q).code
          (none, initState a.diagram enc mh₀ a.args a.concrete) y ×
        Ends a.diagram enc Rel MemF e y) :
    VerifiedImpl (runSpec sem asBool enc Rel Q)
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  ⟨lowerImpl ops enc mh₀, fun a pre =>
    let t := form a pre.condition
    let r := runMap a pre.condition pre.start pre.run pre.related
    let Ksp := diagramSpillSlots a.diagram
    let nOut := a.diagram.outerOut.portCount 0
    let s₀ := initState a.diagram enc mh₀ a.args a.concrete
    Identity.transport
      (fun ol => FreeDep (Bytecode.runSpec addr (evmSemantics cd)) (Matches enc Rel pre.final)
        (callListing a.diagram s₀ ol))
      t.lowers.symm
      (Identity.transport
        (fun ot => FreeDep (Bytecode.runSpec addr (evmSemantics cd)) (Matches enc Rel pre.final)
          (callTyped Ksp nOut _ _ s₀ ot))
        t.typed.symm
        (FreeDep.request (r := Bytecode.runSpec addr (evmSemantics cd))
          (shape := ⟨_, _, t.intf, t.code, s₀⟩)
          (next := fun y => Free.pure (decode Ksp nOut y)) ⟨r.1, r.2.1⟩
          (fun y same =>
            .pure (matchesOfEnds a.diagram pre.final y
              (Identity.transport (fun z => Ends a.diagram enc Rel MemF pre.final z)
                same.symm r.2.2)))))⟩

/-- The call condition for lowering a diagram call to EVM bytecode: a closed typed form of the
lowered listing as data, label-address bounds and injectivity on binders, per-box operation
soundness, entry at input case `0`, matching argument count, and ownership of the diagram's
spill region inside `mh₀` framed by `MemF`. -/
structure LowerCond (ops : OpCode S) (sem : OpSem S Val Part) (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Type) (MemF : Heap Nat Nat → Type) (mh₀ : Heap Nat Nat)
    (addr : EvmLabel → Nat) (cd : CallData) (a : RunCall S Val Part (Heap Nat Nat)) : Type where
  /-- The lowered listing and its typed form as data. -/
  form : TypedForm ops a.diagram
  /-- The typed form has no import. -/
  closed : form.intf.imp = []
  /-- Each binder address is below `2 ^ 16`. -/
  bound : ∀ ℓ ∈ binders form.listing, addr ℓ < 2 ^ 16
  /-- Binder addresses are injective. -/
  inj : ∀ ℓ ∈ binders form.listing, ∀ ℓ' ∈ binders form.listing, addr ℓ' = addr ℓ → ℓ' = ℓ
  /-- Every operation box in the diagram has sound code. -/
  opsSound : (bspec : BoxSpec S) → bspec ∈ a.diagram.boxes → (o : S.Op) →
    bspec.kind = .op o → ops.Sound sem enc Rel cd o
  /-- The call enters at outer input case `0`. -/
  inCaseZero : a.inCase ≡ 0
  /-- The number of arguments matches outer input case `0`. -/
  argCount : a.args.length = a.diagram.outerIn.portCount 0
  /-- Initial words in the spill slots of `mh₀`. -/
  initSpill : List Nat
  /-- The initial spill list has `diagramSpillSlots a.diagram` words. -/
  initSpillLen : initSpill.length = diagramSpillSlots a.diagram
  /-- `mh₀` splits into `MemCells 0 initSpill` and `MemF`. -/
  memPre : PRSA.Star (MemCells 0 initSpill) MemF mh₀

/-- The lowering of a wiring diagram as a verified implementation from `WiringDiagram.runSpec`
(with call condition `LowerCond`) to `Bytecode.runSpec`. -/
def lowerDiagramVerified {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type}
    (ops : OpCode S) (MemF : Heap Nat Nat → Type) (mh₀ : Heap Nat Nat)
    (addr : EvmLabel → Nat) (cd : CallData)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true))
    (harity : sem.OutArity) :
    VerifiedImpl (runSpec sem asBool enc Rel (LowerCond ops sem enc Rel MemF mh₀ addr cd))
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  lowerVerified ops MemF mh₀ addr cd (fun _ q => q.form)
    (@fun a q _ _ hentry hrun hrel =>
      let Ksp := diagramSpillSlots a.diagram
      let nIn := a.diagram.outerIn.portCount 0
      let nStk := outerStk Ksp nIn
      let ws := a.args.map enc
      let hentry' := Identity.transport
        (fun k => entryConfig a.diagram k a.args a.state ≡ some _) q.inCaseZero hentry
      match (inferInstance : Decidable (Ksp = 0)) with
      | isTrue h0 =>
          have hstkEq : nStk = nIn := by
            change outerStk Ksp nIn = nIn
            unfold outerStk
            rw [if_pos h0]
          have hlenLe : ws.length ≤ nStk := by
            rw [length_map_eq, q.argCount, hstkEq]
            exact Nat.le_refl nIn
          have hsub0 : nIn - nStk = 0 := by
            rw [hstkEq, contract_sub_self]
          let hspTake : q.initSpill.take (nIn - nStk) ≡ ws.drop nStk :=
            (Identity.cong (fun k => q.initSpill.take k) (identityOfNatEq _ _ hsub0)).trans
              (contractDropOfGe ws nStk hlenLe).symm
          let res := lowerDiagram_run (ops := ops) (w := a.diagram) (b := q.form.code)
            (addr := addr) (cd := cd) (enc := enc) (Rel := Rel) (MemF := MemF)
            q.form.lowers.toEq (Bytecode.listing_ofListing q.form.typed.toEq) q.closed q.bound q.inj
            hasBool harity q.opsSound q.argCount q.initSpillLen hspTake q.memPre hentry' hrun hrel
          let hsEq : (ws.take nStk, (mh₀, a.concrete)) ≡
              initState a.diagram enc mh₀ a.args a.concrete :=
            (Identity.cong (fun st => (st, (mh₀, a.concrete)))
              (contractTakeOfGe ws nStk hlenLe)).trans (iteTrue _ h0).symm
          ⟨res.1,
            Identity.transport
              (fun s => Bytecode.runs addr (evmSemantics cd) q.form.code (none, s) res.1)
              hsEq res.2.1,
            res.2.2⟩
      | isFalse hne =>
          have hdropLen : (ws.drop nStk).length = nIn - nStk := by
            rw [contract_length_drop, length_map_eq, q.argCount]
          have hle : (ws.drop nStk).length ≤ q.initSpill.length := by
            rw [hdropLen, q.initSpillLen]
            exact outerInSpill_le_spillSlots a.diagram
          let spill₀ := MemCells.setFrom q.initSpill 0 (ws.drop nStk)
          have hspLen₀ : spill₀.length = Ksp :=
            (MemCells.length_setFrom q.initSpill 0 (ws.drop nStk)).trans q.initSpillLen
          let hspTake₀ : spill₀.take (nIn - nStk) ≡ ws.drop nStk :=
            (Identity.cong (fun k => spill₀.take k) (identityOfNatEq _ _ hdropLen.symm)).trans
              (MemCells.setFrom_take_zero (ws.drop nStk) q.initSpill hle)
          let hMem₀ : PRSA.Star (MemCells 0 spill₀) MemF
              (MemCells.writeFrom mh₀ 0 (ws.drop nStk)) :=
            MemCells.writePrefix (ws.drop nStk) 0 (by rw [Nat.zero_add]; exact hle) q.memPre
          let res := lowerDiagram_run (ops := ops) (w := a.diagram) (b := q.form.code)
            (addr := addr) (cd := cd) (enc := enc) (Rel := Rel) (MemF := MemF)
            q.form.lowers.toEq (Bytecode.listing_ofListing q.form.typed.toEq) q.closed q.bound q.inj
            hasBool harity q.opsSound q.argCount hspLen₀ hspTake₀ hMem₀ hentry' hrun hrel
          let hsEq : (ws.take nStk, (MemCells.writeFrom mh₀ 0 (ws.drop nStk), a.concrete)) ≡
              initState a.diagram enc mh₀ a.args a.concrete :=
            (iteFalse _ hne).symm
          ⟨res.1,
            Identity.transport
              (fun s => Bytecode.runs addr (evmSemantics cd) q.form.code (none, s) res.1)
              hsEq res.2.1,
            res.2.2⟩)

end Contract

section Compose

variable {Ty Eff : Type} [DecidableEq Eff] [DecidableEq Ty] {S : Signature Ty Eff}
  [DecidableEq S.Op] {Val : Ty → Type} {Part : Eff → Type}

/-- The tail sharing with at most `fuel` merges and then the lowering, as a verified
implementation. The condition of a call is the condition of the lowering on the call of the
shared diagram. -/
def shareThenLower {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type}
    {Q : RunCall S Val Part (Heap Nat Nat) → Type} (fuel : Nat) (ops : OpCode S)
    (MemF : Heap Nat Nat → Type) (mh₀ : Heap Nat Nat) (addr : EvmLabel → Nat) (cd : CallData)
    (form : (a : RunCall S Val Part (Heap Nat Nat)) → Q a → TypedForm ops a.diagram)
    (runMap : (a : RunCall S Val Part (Heap Nat Nat)) → (q : Q a) → {c : Config Val Part} →
      {e : End Val Part} → entryConfig a.diagram a.inCase a.args a.state ≡ some c →
      Run sem asBool a.diagram c e → Rel a.state a.concrete →
      (y : Response EvmState EvmStop (form a q).intf) ×
        Bytecode.runs addr (evmSemantics cd) (form a q).code
          (none, initState a.diagram enc mh₀ a.args a.concrete) y ×
        Ends a.diagram enc Rel MemF e y) :
    VerifiedImpl (runSpec sem asBool enc Rel (fun a => Q (a.mapDiagram (share fuel))))
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  (shareVerified (Q := Q) fuel).trans (lowerVerified ops MemF mh₀ addr cd form runMap)

/-- The implementation of the two passes at a call agrees with the implementation of the
lowering at the call of the shared diagram. -/
def shareThenLowerImpl {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type}
    {Q : RunCall S Val Part (Heap Nat Nat) → Type} (fuel : Nat) (ops : OpCode S)
    (MemF : Heap Nat Nat → Type) (mh₀ : Heap Nat Nat) (addr : EvmLabel → Nat) (cd : CallData)
    (form : (a : RunCall S Val Part (Heap Nat Nat)) → Q a → TypedForm ops a.diagram)
    (runMap : (a : RunCall S Val Part (Heap Nat Nat)) → (q : Q a) → {c : Config Val Part} →
      {e : End Val Part} → entryConfig a.diagram a.inCase a.args a.state ≡ some c →
      Run sem asBool a.diagram c e → Rel a.state a.concrete →
      (y : Response EvmState EvmStop (form a q).intf) ×
        Bytecode.runs addr (evmSemantics cd) (form a q).code
          (none, initState a.diagram enc mh₀ a.args a.concrete) y ×
        Ends a.diagram enc Rel MemF e y)
    (a : RunCall S Val Part (Heap Nat Nat)) :
    Free.Agreement
      ((shareThenLower (sem := sem) (asBool := asBool) (Rel := Rel) fuel ops MemF mh₀ addr cd form
        runMap).impl a)
      (lowerImpl ops enc mh₀ (a.mapDiagram (share fuel))) :=
  Free.bindPure _

end Compose

end EvmLower

end Sonatina
