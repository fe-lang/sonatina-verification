import Sonatina.FragmentLink

/-!
# Verified bytecode

The steps of the instructions of a target on a state (`Target.Semantics`) give each typed code
point a response at each entry (`Code.response`), with a global address of each label:

* an instruction with no label continues, or it leaves to an address. A return point leaves to
  the first of its references at this address, and an instruction with no reference has no
  step to an address;
* an instruction with a reference has the address of its label, and it continues or it jumps to
  the label;
* a binder goes to its end, from the code point before it and from each jump to its label.

The runs of a bytecode are the link of the runs of its code points at each composition of the
interfaces (`Bytecode.runs`).

A verified code point is a pair: a typed code point, and the condition of its response from
each entry with its condition (`VerifiedPoint`). Verified bytecode is the chain of verified
code points over the same compositions (`VerifiedBytecode`), between two pairs of a stack shape
and a condition. Its code points are a bytecode (`VerifiedBytecode.plain`), and its runs have
the conditions of its two ends (`VerifiedBytecode.sound`): the rule of the link at each
composition.

A sequence of points with no composition of the interfaces (`Unlinked`) is a chain at the
compositions that the decision of each composition finds on the list of its interfaces
(`Links.find`, `Unlinked.chain`).

## References

A. Rouvoet, R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels",
Proc. ACM Program. Lang. 5 (POPL), 2021, for typed bytecode over interfaces. C. B. Aberlé,
"Compositional Program Verification with Polynomial Functors in Dependent Type Theory",
arXiv:2604.01303, 2026, for the pair of a plain part and its verification. G. Tan,
A. W. Appel, "A Compositional Logic for Control Flow", VMCAI 2006, for the conditions of the
labels of a fragment.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude
open scoped Prelude

/-- The steps of the instructions of a target on the states `St`, with the stops `E`. -/
structure Target.Semantics (T : Target) (St E : Type) where
  /-- The step of an instruction with no label in its machine code: a stop, or a next state.
  The run continues at the next code point (`none`), or it leaves to an address. -/
  plain : T.Plain → St → E ⊕ (Option Nat × St)
  /-- The step of an instruction with a reference, at the address of its label: a stop, or a
  next state. The run jumps to the label (`true`), or it continues at the next code point. -/
  jump : T.Jump → Nat → St → E ⊕ (Bool × St)
  /-- The stop of a state with no step. -/
  stuck : E

/-! ### The response of a code point -/

section Response

variable {L St E : Type} {T : Target} {stackOf : L → List T.Entry}
variable (addr : L → Nat)

/-- The first label of a list at the address `a`, with its position. -/
def firstAt (a : Nat) : (ℓs : List L) → Option (LabelIn ℓs)
  | [] => none
  | ℓ :: ℓs =>
    match Nat.decEq (addr ℓ) a with
    | isTrue _ => some ⟨ℓ, .here⟩
    | isFalse _ =>
      match firstAt a ℓs with
      | none => none
      | some x => some ⟨x.1, .there x.2⟩

variable {addr} in
/-- The first label of a list at an address has this address, and it is a label of the list. -/
theorem firstAt_spec {a : Nat} : ∀ (ℓs : List L) (x : LabelIn ℓs),
    firstAt addr a ℓs = some x → addr x.1 = a ∧ x.1 ∈ ℓs
  | [], _, h => by cases h
  | ℓ :: ℓs, x, h => by
    unfold firstAt at h
    cases hdec : Nat.decEq (addr ℓ) a with
    | isTrue heq =>
      rw [hdec] at h
      cases h
      exact ⟨heq, List.mem_cons_self ..⟩
    | isFalse hne =>
      rw [hdec] at h
      cases hf : firstAt addr a ℓs with
      | none => rw [hf] at h; cases h
      | some y =>
        rw [hf] at h
        cases h
        exact ⟨(firstAt_spec ℓs y hf).1, List.mem_cons_of_mem _ (firstAt_spec ℓs y hf).2⟩

variable (sem : T.Semantics St E)

/-- The response of a step to an address, from the reference at this address: with no such
reference, the state has no step. -/
def leaveTo {K : Intf L} (ℓs : List L) (own : K.imp ≡ ℓs) (s : St) :
    Option (LabelIn ℓs) → Response St E K
  | none => .inl sem.stuck
  | some x => .inr (some ⟨x.1, Identity.transport (Elem x.1) own.symm x.2⟩, s)

/-- The response of an instruction with no label in its machine code and with the references
`ℓs`, from its step. -/
def plainResponse {K : Intf L} (ℓs : List L) (own : K.imp ≡ ℓs) :
    E ⊕ (Option Nat × St) → Response St E K
  | .inl stop => .inl stop
  | .inr (none, s) => .inr (none, s)
  | .inr (some a, s) => leaveTo sem ℓs own s (firstAt addr a ℓs)

/-- The response of an instruction with a reference at the position `p`, from its step. -/
def jumpResponse {K : Intf L} {ℓ : L} (p : Elem ℓ K.imp) : E ⊕ (Bool × St) → Response St E K
  | .inl stop => .inl stop
  | .inr (true, s) => .inr (some ⟨ℓ, p⟩, s)
  | .inr (false, s) => .inr (none, s)

/-- The response of an instruction. -/
def Instr.response {ψ₁ ψ₂ : List T.Entry} {K : Intf L} :
    Instr T stackOf ψ₁ ψ₂ K.imp → St → Response St E K
  | .plain p _ own, s => plainResponse addr sem [] own (sem.plain p s)
  | .jump j ℓ _ own, s =>
    jumpResponse (Identity.transport (Elem ℓ) own.symm .here) (sem.jump j (addr ℓ) s)
  | .ret p ℓs _ own, s => plainResponse addr sem ℓs own (sem.plain p s)

/-- The response of a code point at an entry: a binder goes to its end. -/
def Code.response {ψ₁ ψ₂ : List T.Entry} {K : Intf L} :
    Code T stackOf ψ₁ ψ₂ K → K.Entry × St → Response St E K
  | .instr i, a => i.px.response addr sem a.2
  | .label _ _ _ _, a => .inr (none, a.2)

/-- The runs of a code point: the graph of its response. -/
abbrev Code.runs {ψ₁ ψ₂ : List T.Entry} {K : Intf L} (c : Code T stackOf ψ₁ ψ₂ K) :
    Fragment St E K :=
  Rel.graph (c.response addr sem)

/-- The runs of a bytecode: the link of the runs of its code points, at each composition. -/
abbrev Bytecode.runs {ψ₁ ψ₂ : List T.Entry} {K : Intf L} (b : Bytecode T stackOf ψ₁ ψ₂ K) :
    Fragment St E K :=
  Fragment.chain (fun c => Code.runs addr sem c) b

/-- The search for a run of a bytecode with at most `n` rounds of each link. -/
def Bytecode.runner (n : Nat) {ψ₁ ψ₂ : List T.Entry} {K : Intf L}
    (b : Bytecode T stackOf ψ₁ ψ₂ K) : Runner (Bytecode.runs addr sem b) :=
  Runner.chain (pd := fun c => Code.runs addr sem c)
    (fun c => Runner.graph (c.response addr sem)) n b

end Response

/-! ### Verified code points and verified bytecode -/

section Verified

variable {L St E A : Type} {T : Target} {stackOf : L → List T.Entry}
variable (addr : L → Nat) (sem : T.Semantics St E)
variable (holds : A → St → Type) (specOf : L → A) (Stop : E → Type)

variable (stackOf) in
/-- A verified code point between two pairs of a stack shape and a condition: a typed code
point, and the condition of its response from each entry with its condition. -/
structure VerifiedPoint (i j : List T.Entry × A) (K : Intf L) : Type where
  /-- The typed code point. -/
  code : Code T stackOf i.1 j.1 K
  /-- The condition of the response. -/
  ok : (a : K.Entry × St) → Fragment.Pre holds specOf i.2 a →
    Fragment.Post holds specOf Stop j.2 (code.response addr sem a)

variable (stackOf) in
/-- Verified bytecode: a chain of verified code points, as a predicate on interfaces. -/
abbrev VerifiedBytecode : List T.Entry × A → List T.Entry × A → Intf L → Type :=
  IStar (VerifiedPoint stackOf addr sem holds specOf Stop)

variable {addr sem holds specOf Stop}

namespace VerifiedPoint

/-- The runs of a verified code point. -/
abbrev runs {i j : List T.Entry × A} {K : Intf L}
    (x : VerifiedPoint stackOf addr sem holds specOf Stop i j K) : Fragment St E K :=
  Code.runs addr sem x.code

/-- The runs of a verified code point have its conditions. -/
def sound {i j : List T.Entry × A} {K : Intf L}
    (x : VerifiedPoint stackOf addr sem holds specOf Stop i j K) :
    Fragment.Sound holds specOf Stop i.2 j.2 x.runs :=
  fun a _ pre run => Identity.transport (Fragment.Post holds specOf Stop j.2) run (x.ok a pre)

end VerifiedPoint

namespace VerifiedBytecode

variable {i k : List T.Entry × A} {K : Intf L}

/-- The runs of verified bytecode: the link of the runs of its code points. -/
abbrev runs (b : VerifiedBytecode stackOf addr sem holds specOf Stop i k K) : Fragment St E K :=
  Fragment.chain (fun x => VerifiedPoint.runs x) b

/-- The runs of verified bytecode have the conditions of its two ends. -/
def sound (b : VerifiedBytecode stackOf addr sem holds specOf Stop i k K) :
    Fragment.Sound holds specOf Stop i.2 k.2 (runs b) :=
  Fragment.Sound.chain (holds := holds) (specOf := specOf) (Stop := Stop) Prod.snd
    (pd := fun x => VerifiedPoint.runs x) (fun x => x.sound) b

/-- The search for a run of verified bytecode with at most `n` rounds of each link. -/
def runner (n : Nat) (b : VerifiedBytecode stackOf addr sem holds specOf Stop i k K) :
    Runner (runs b) :=
  Runner.chain (pd := fun x => VerifiedPoint.runs x)
    (fun x => Runner.graph (x.code.response addr sem)) n b

/-- The code points of verified bytecode: a bytecode between the two stack shapes. -/
def plain (b : VerifiedBytecode stackOf addr sem holds specOf Stop i k K) :
    Bytecode T stackOf i.1 k.1 K :=
  IStar.map (S := Code T stackOf) Prod.fst (fun x => x.code) b

/-- The runs of the code points of verified bytecode are its runs. -/
def runsPlain (b : VerifiedBytecode stackOf addr sem holds specOf Stop i k K) :
    Bytecode.runs addr sem (plain b) ≡ runs b :=
  Fragment.chainMap (R := VerifiedPoint stackOf addr sem holds specOf Stop)
    (S := Code T stackOf) Prod.fst (fun x => x.code) (fun c => Code.runs addr sem c) b

end VerifiedBytecode

/-! ### The verified point of each code point -/

namespace VerifiedPoint

variable {ψ₁ ψ₂ : List T.Entry} {P Q : A}

variable (holds Stop) in
/-- The condition at the step of an instruction with no reference: `Q` when the run continues.
A step to an address is a state with no step. -/
def PlainPost (stuck : E) (Q : A) : E ⊕ (Option Nat × St) → Type
  | .inl stop => Stop stop
  | .inr (none, s) => holds Q s
  | .inr (some _, _) => Stop stuck

variable (holds specOf Stop) in
/-- The condition at the step of an instruction with a reference to the label `ℓ`: the
condition of the label at a jump, and `Q` when the run continues. -/
def JumpPost (Q : A) (ℓ : L) : E ⊕ (Bool × St) → Type
  | .inl stop => Stop stop
  | .inr (true, s) => holds (specOf ℓ) s
  | .inr (false, s) => holds Q s

/-- The condition of the response of an instruction with no reference, from the condition at
its step. -/
def plainOk {K : Intf L} (own : K.imp ≡ []) (Q : A) : (x : E ⊕ (Option Nat × St)) →
    PlainPost holds Stop sem.stuck Q x →
      Fragment.Post holds specOf Stop Q (plainResponse addr sem [] own x)
  | .inl _, h => h
  | .inr (none, _), h => h
  | .inr (some _, _), h => h

/-- The condition of the response of an instruction with a reference, from the condition at
its step. -/
def jumpOk {K : Intf L} {ℓ : L} (p : Elem ℓ K.imp) (Q : A) : (x : E ⊕ (Bool × St)) →
    JumpPost holds specOf Stop Q ℓ x →
      Fragment.Post holds specOf Stop Q (jumpResponse (E := E) p x)
  | .inl _, h => h
  | .inr (true, _), h => h
  | .inr (false, _), h => h

/-- The verified point of an instruction: the condition of its response from each state with
the condition `P`. -/
def instr {K : Intf L} (i : Import (Instr T stackOf ψ₁ ψ₂) K)
    (v : (s : St) → holds P s →
      Fragment.Post holds specOf Stop Q (i.px.response addr sem s)) :
    VerifiedPoint stackOf addr sem holds specOf Stop (ψ₁, P) (ψ₂, Q) K where
  code := .instr i
  ok
    | (none, s), pre => v s pre
    | (some ⟨ℓ, q⟩, _), _ => (Identity.transport (Elem ℓ) i.noExp q).ofNil

/-- The verified point of an instruction with no label. -/
def plain (p : T.Plain) (h : T.PlainTyped p ψ₁ ψ₂)
    (v : (s : St) → holds P s → PlainPost holds Stop sem.stuck Q (sem.plain p s)) :
    VerifiedPoint stackOf addr sem holds specOf Stop (ψ₁, P) (ψ₂, Q) ⟨[], []⟩ :=
  instr (Import.imports (.plain p h .refl)) fun s pre =>
    plainOk (addr := addr) .refl Q _ (v s pre)

/-- The verified point of an instruction with a reference to the label `ℓ`. -/
def jump (j : T.Jump) (ℓ : L) (h : T.JumpTyped j (stackOf ℓ) ψ₁ ψ₂) {K : Intf L}
    (r : Import (Own [ℓ]) K)
    (v : (s : St) → holds P s → JumpPost holds specOf Stop Q ℓ (sem.jump j (addr ℓ) s)) :
    VerifiedPoint stackOf addr sem holds specOf Stop (ψ₁, P) (ψ₂, Q) K :=
  instr (r.map (Instr.jump j ℓ h)) fun s pre => jumpOk _ Q _ (v s pre)

/-- The verified point of a return with the references `ℓs`: the condition of the label of the
reference at the address of each step to an address. -/
def ret (p : T.Plain) (ℓs : List L) (h : T.RetTyped p (ℓs.map stackOf) ψ₁ ψ₂) {K : Intf L}
    (r : Import (Own ℓs) K)
    (v : (s : St) → holds P s →
      Fragment.Post holds specOf Stop Q (K := K)
        (plainResponse addr sem ℓs r.px (sem.plain p s))) :
    VerifiedPoint stackOf addr sem holds specOf Stop (ψ₁, P) (ψ₂, Q) K :=
  instr (r.map (Instr.ret p ℓs h)) v

/-- The verified point of the binder of the label `ℓ`: the condition before the binder and the
condition of the label give the condition after it. -/
def label (ℓ : L) {K : Intf L} (e : Export (Own [ℓ]) K)
    (fall : (s : St) → holds P s → holds Q s)
    (enter : (s : St) → holds (specOf ℓ) s → holds Q s) :
    VerifiedPoint stackOf addr sem holds specOf Stop (stackOf ℓ, P) (stackOf ℓ, Q) K where
  code := .label ℓ rfl rfl e
  ok
    | (none, s), pre => fall s pre
    | (some ⟨ℓ', q⟩, s), pre =>
      enter s (Identity.transport (fun t => holds (specOf t) s)
        (singleElem (Identity.transport (Elem ℓ') e.px q)) pre)

end VerifiedPoint

end Verified

/-! ### Sequences of points, and the decision of their compositions -/

/-- A sequence of points with no composition of their interfaces. -/
inductive Unlinked {L I : Type} (R : I → I → Intf L → Type) : I → I → Type where
  /-- The sequence with no point. -/
  | nil {i : I} : Unlinked R i i
  /-- A point, and then a sequence. -/
  | cons {i j k : I} {K : Intf L} : R i j K → Unlinked R j k → Unlinked R i k

section Links

variable {L I : Type} {R : I → I → Intf L → Type}

/-- The interfaces of the points of a sequence. -/
def Unlinked.intfs : {i k : I} → Unlinked R i k → List (Intf L)
  | _, _, .nil => []
  | _, _, .cons (K := K) _ p => K :: p.intfs

/-- `Links Ks K`: the compositions of the interfaces `Ks` of a sequence of points into the
interface `K`, from the last point to the first. -/
def Links : List (Intf L) → Intf L → Type
  | [], K => PRSA.Emp K
  | K₁ :: Ks, K => (K₂ : Intf L) × Comp K₁ K₂ K × Links Ks K₂

/-- The compositions of a list of interfaces after code points with the references `seen`,
with `Comp.link` at each interface: an export stays when a label of `seen` is its name, and it
is hidden when the composition binds an import to it and no earlier reference has its name. -/
def Links.find [DecidableEq L] : (seen : List L) → (Ks : List (Intf L)) →
    Option ((K : Intf L) × Links Ks K)
  | _, [] => some ⟨⟨[], []⟩, PRSA.eqvRefl (PRSA.unit : Intf L)⟩
  | seen, K₁ :: Ks =>
    (Links.find (K₁.imp ++ seen) Ks).bind fun b =>
      (Comp.link (fun ℓ => seen.contains ℓ) K₁ b.1).map fun σ => ⟨σ.1, b.1, σ.2, b.2⟩

/-- The chain of a sequence of points at the compositions of its interfaces. -/
def Unlinked.chain : {i k : I} → (p : Unlinked R i k) → {K : Intf L} → Links p.intfs K →
    IStar R i k K
  | _, _, .nil, _, e => .nil e
  | _, _, .cons x p, _, ls => .cons x ls.2.1 (Unlinked.chain p ls.2.2)

end Links

end Sonatina
