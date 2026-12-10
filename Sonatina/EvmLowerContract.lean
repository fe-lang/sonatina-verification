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

open Prelude Prelude.Container
open scoped Prelude
open WiringDiagram (RunCall RunInterface RunPre runSpec Matches End Run entryConfig Config
  shareVerified share)

namespace EvmLower

section Contract

variable {Ty Eff : Type} [DecidableEq Eff] {S : Signature Ty Eff} {Val : Ty → Type}
  {Part : Eff → Type}

/-- The interface of the runs of EVM bytecode from its start. -/
abbrev EvmRuns : Container.{0, 0} :=
  Bytecode.RunInterface (L := EvmLabel) evmTarget Prod.snd EvmState EvmStop

/-- The response of a call of a diagram from the response of its bytecode: a stop of the machine
is the stop of the call, the end of the bytecode is the exit `0` with the stack and the heap, and
each other response is a fault. -/
def decode {K : Intf EvmLabel} :
    Response EvmState EvmStop K → Halt ⊕ (Nat × List Nat × Heap Nat Nat)
  | .inl (.inl e) => .inl e
  | .inl (.inr _) => .inl .fault
  | .inr (none, s) => .inr (0, s.1.1, s.2)
  | .inr (some _, _) => .inl .fault

/-- The response at the end of a run of a diagram agrees with the end, after `decode`. -/
def matchesOfEnds {K : Intf EvmLabel} {enc : Tagged Val → Nat}
    {Rel : State Part → Heap Nat Nat → Type} {mem : List Nat} :
    (e : End Val Part) → (y : Response EvmState EvmStop K) → Ends enc Rel mem e y →
      Matches enc Rel e (decode y)
  | .inl _, _, p => Identity.cong decode p
  | .inr out, y, ⟨h', exit, p, rel⟩ =>
    ⟨h', Identity.transport
      (fun k => decode y ≡ .inr (k, out.2.1.map enc, h')) exit.symm (Identity.cong decode p), rel⟩

/-- The call of a typed form of a listing from the state `s`. A listing with no typed form is a
fault. -/
def callTyped (ψ₁ ψ₂ : List Entry) (s : EvmState) :
    Option ((K : Intf EvmLabel) × Bytecode evmTarget Prod.snd ψ₁ ψ₂ K) →
      Free EvmRuns (Halt ⊕ (Nat × List Nat × Heap Nat Nat))
  | none => .pure (.inl .fault)
  | some t => .request ⟨ψ₁, ψ₂, t.1, t.2, s⟩ (fun y => .pure (decode y))

/-- The call of the listing of the diagram `w` from the state `s`. A diagram with no listing is
a fault. -/
def callListing (w : WiringDiagram S) (s : EvmState) :
    Option (List (Point evmTarget EvmLabel)) →
      Free EvmRuns (Halt ⊕ (Nat × List Nat × Heap Nat Nat))
  | none => .pure (.inl .fault)
  | some l =>
    callTyped (Entry.words (w.outerIn.portCount 0)) (Entry.words (w.outerOut.portCount 0)) s
      (Bytecode.ofListing Prod.snd _ _ l)

/-- The lowering as an implementation: a call of a diagram is one call of the typed form of its
listing, with the words of the arguments as the stack, the memory `mem`, and the heap of the
call. -/
def lowerImpl (ops : OpCode S) (enc : Tagged Val → Nat) (mem : List Nat) :
    Impl (RunInterface S Val Part Nat (Heap Nat Nat)) EvmRuns :=
  fun a => callListing a.diagram ((a.args.map enc, mem), a.concrete) (lowerDiagram ops a.diagram)

/-- The typed form of the listing of a diagram, as data. -/
structure TypedForm (ops : OpCode S) (w : WiringDiagram S) : Type where
  /-- The listing of the diagram. -/
  listing : List (Point evmTarget EvmLabel)
  /-- The lowering of the diagram gives the listing. -/
  lowers : lowerDiagram ops w ≡ some listing
  /-- The interface of the typed form. -/
  intf : Intf EvmLabel
  /-- The typed form. -/
  code : Bytecode evmTarget Prod.snd (Entry.words (w.outerIn.portCount 0))
    (Entry.words (w.outerOut.portCount 0)) intf
  /-- The listing has the typed form. -/
  typed : Bytecode.ofListing Prod.snd _ _ listing ≡ some ⟨intf, code⟩

/-- The lowering is a verified implementation, for a condition `Q` of a call that gives the
typed form of the listing of its diagram and, from a run of the diagram, a run of the typed form
to a response at the end of the run. -/
def lowerVerified {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type}
    {Q : RunCall S Val Part (Heap Nat Nat) → Type} (ops : OpCode S) (mem : List Nat)
    (addr : EvmLabel → Nat) (cd : CallData)
    (form : (a : RunCall S Val Part (Heap Nat Nat)) → Q a → TypedForm ops a.diagram)
    (runMap : (a : RunCall S Val Part (Heap Nat Nat)) → (q : Q a) → {c : Config Val Part} →
      {e : End Val Part} → entryConfig a.diagram a.inCase a.args a.state ≡ some c →
      Run sem asBool a.diagram c e → Rel a.state a.concrete →
      (y : Response EvmState EvmStop (form a q).intf) ×
        Bytecode.runs addr (evmSemantics cd) (form a q).code
          (none, ((a.args.map enc, mem), a.concrete)) y ×
        Ends enc Rel mem e y) :
    VerifiedImpl (runSpec sem asBool enc Rel Q)
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  ⟨lowerImpl ops enc mem, fun a pre =>
    let t := form a pre.condition
    let r := runMap a pre.condition pre.start pre.run pre.related
    Identity.transport
      (fun ol => FreeDep (Bytecode.runSpec addr (evmSemantics cd)) (Matches enc Rel pre.final)
        (callListing a.diagram ((a.args.map enc, mem), a.concrete) ol))
      t.lowers.symm
      (Identity.transport
        (fun ot => FreeDep (Bytecode.runSpec addr (evmSemantics cd)) (Matches enc Rel pre.final)
          (callTyped _ _ ((a.args.map enc, mem), a.concrete) ot))
        t.typed.symm
        (FreeDep.request (r := Bytecode.runSpec addr (evmSemantics cd))
          (shape := ⟨_, _, t.intf, t.code, ((a.args.map enc, mem), a.concrete)⟩)
          (next := fun y => Free.pure (decode y)) ⟨r.1, r.2.1⟩
          (fun y same =>
            .pure (matchesOfEnds pre.final y
              (Identity.transport (fun z => Ends enc Rel mem pre.final z) same.symm r.2.2)))))⟩

/-- The call condition for lowering a diagram call to EVM bytecode: a closed typed form of the
lowered listing as data, label-address bounds and injectivity on binders, per-box operation
soundness, entry at input case `0`, and matching argument count. -/
structure LowerCond (ops : OpCode S) (sem : OpSem S Val Part) (enc : Tagged Val → Nat)
    (Rel : State Part → Heap Nat Nat → Type) (addr : EvmLabel → Nat) (cd : CallData)
    (a : RunCall S Val Part (Heap Nat Nat)) : Type where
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

/-- The lowering of a wiring diagram as a verified implementation from `WiringDiagram.runSpec`
(with call condition `LowerCond`) to `Bytecode.runSpec`. -/
def lowerDiagramVerified {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type}
    (ops : OpCode S) (mem : List Nat) (addr : EvmLabel → Nat) (cd : CallData)
    (hasBool : ∀ v bv, asBool v = some bv → (enc v ≠ 0 ↔ bv = true))
    (harity : sem.OutArity) :
    VerifiedImpl (runSpec sem asBool enc Rel (LowerCond ops sem enc Rel addr cd))
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  lowerVerified ops mem addr cd (fun _ q => q.form)
    (@fun a q _ _ hentry hrun hrel =>
      lowerDiagram_run (ops := ops) (w := a.diagram) (b := q.form.code) (addr := addr) (cd := cd)
        (enc := enc) (Rel := Rel) (mem := mem)
        q.form.lowers.toEq (Bytecode.listing_ofListing q.form.typed.toEq) q.closed q.bound q.inj
        hasBool harity q.opsSound q.argCount
        (Identity.transport (fun k => entryConfig a.diagram k a.args a.state ≡ some _)
          q.inCaseZero hentry)
        hrun hrel)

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
    (mem : List Nat) (addr : EvmLabel → Nat) (cd : CallData)
    (form : (a : RunCall S Val Part (Heap Nat Nat)) → Q a → TypedForm ops a.diagram)
    (runMap : (a : RunCall S Val Part (Heap Nat Nat)) → (q : Q a) → {c : Config Val Part} →
      {e : End Val Part} → entryConfig a.diagram a.inCase a.args a.state ≡ some c →
      Run sem asBool a.diagram c e → Rel a.state a.concrete →
      (y : Response EvmState EvmStop (form a q).intf) ×
        Bytecode.runs addr (evmSemantics cd) (form a q).code
          (none, ((a.args.map enc, mem), a.concrete)) y ×
        Ends enc Rel mem e y) :
    VerifiedImpl (runSpec sem asBool enc Rel (fun a => Q (a.mapDiagram (share fuel))))
      (Bytecode.runSpec (L := EvmLabel) (T := evmTarget) (stackOf := Prod.snd) addr
        (evmSemantics cd)) :=
  (shareVerified (Q := Q) fuel).trans (lowerVerified ops mem addr cd form runMap)

/-- The implementation of the two passes at a call agrees with the implementation of the
lowering at the call of the shared diagram. -/
def shareThenLowerImpl {sem : OpSem S Val Part} {asBool : Tagged Val → Option Bool}
    {enc : Tagged Val → Nat} {Rel : State Part → Heap Nat Nat → Type}
    {Q : RunCall S Val Part (Heap Nat Nat) → Type} (fuel : Nat) (ops : OpCode S)
    (mem : List Nat) (addr : EvmLabel → Nat) (cd : CallData)
    (form : (a : RunCall S Val Part (Heap Nat Nat)) → Q a → TypedForm ops a.diagram)
    (runMap : (a : RunCall S Val Part (Heap Nat Nat)) → (q : Q a) → {c : Config Val Part} →
      {e : End Val Part} → entryConfig a.diagram a.inCase a.args a.state ≡ some c →
      Run sem asBool a.diagram c e → Rel a.state a.concrete →
      (y : Response EvmState EvmStop (form a q).intf) ×
        Bytecode.runs addr (evmSemantics cd) (form a q).code
          (none, ((a.args.map enc, mem), a.concrete)) y ×
        Ends enc Rel mem e y)
    (a : RunCall S Val Part (Heap Nat Nat)) :
    Free.Agreement
      ((shareThenLower (sem := sem) (asBool := asBool) (Rel := Rel) fuel ops mem addr cd form
        runMap).impl a)
      (lowerImpl ops enc mem (a.mapDiagram (share fuel))) :=
  Free.bindPure _

end Compose

end EvmLower

end Sonatina
