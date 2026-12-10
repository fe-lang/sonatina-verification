import Sonatina.VerifiedBytecode

/-!
# The frame rule of verified bytecode

The state of a run is a pair `X × R` of a part with no resource and a resource of a
proof-relevant separation algebra. A stop has no resource, or it has a value with the resource
of the end of the run: the stops are `E₀ ⊕ (H × R)`.

* `framedHolds holds s₂` and `framedStop Stop s₂` are the conditions with the frame `s₂`: the
  condition at a part of the resource that composes with `s₂`.
* The steps of the instructions are local at a frame (`Target.Semantics.Local`) when the step
  on a part of the resource gives the step on each composition of the part with the frame
  (`Prelude.Container.LocalAt`). The response of each code point of local steps is local
  (`Code.responseLocal`).
* The frame rule of a verified code point (`VerifiedPoint.frame`) is `Framed.ofLocal` at its
  response, and the frame rule of verified bytecode is the rule of each code point
  (`VerifiedBytecode.frame`): the same code points over the same compositions, with the frame
  at each condition.
* `starHolds holds F` and `starStop Stop F` are the conditions with a frame of the predicate
  `F`: the separating conjunction of the condition and `F`. Verified bytecode of steps that are
  local at each frame is verified bytecode with these conditions (`VerifiedBytecode.star`),
  with the same listing (`VerifiedBytecode.listing_star`).

A step with no use of the resource is local (`keepResourceLocal`), and a step from the response
of a call of a local machine on the resource is local (`afterCallLocal`). A condition of the
response of the call gives the condition of the step (`afterCallOk`).

## References

P. O'Hearn, J. Reynolds, H. Yang, "Local Reasoning about Programs that Alter Data Structures",
CSL 2001, for the frame rule. C. Calcagno, P. O'Hearn, H. Yang, "Local Action and Abstract
Separation Logic", LICS 2007, for local actions on a separation algebra. A. Rouvoet,
R. Krebbers, E. Visser, "Intrinsically Typed Compilation with Nameless Labels", Proc. ACM
Program. Lang. 5 (POPL), 2021, §4, for the proof-relevant algebra and its conjunction.
-/

set_option autoImplicit false

namespace Sonatina

open Prelude Prelude.Container
open scoped Prelude

/-! ### Responses in the form of the frame rule -/

section Split

variable {X R E₀ H : Type}

/-- A response in the form of the frame rule: a stop with no resource, or a value with the
resource. The value is the value of a stop with a resource, or an exit with the part of the
state with no resource. -/
def splitResource {B : Type} : (E₀ ⊕ (H × R)) ⊕ (B × (X × R)) → E₀ ⊕ ((H ⊕ (B × X)) × R)
  | .inl (.inl e) => .inl e
  | .inl (.inr z) => .inr (.inl z.1, z.2)
  | .inr z => .inr (.inr (z.1, z.2.1), z.2.2)

/-- The response of a form of the frame rule. -/
def joinResource {B : Type} : E₀ ⊕ ((H ⊕ (B × X)) × R) → (E₀ ⊕ (H × R)) ⊕ (B × (X × R))
  | .inl e => .inl (.inl e)
  | .inr z =>
    match z.1 with
    | .inl h => .inl (.inr (h, z.2))
    | .inr y => .inr (y.1, (y.2, z.2))

/-- The response of the form of a response is the response. -/
def joinSplit {B : Type} : (y : (E₀ ⊕ (H × R)) ⊕ (B × (X × R))) →
    joinResource (splitResource y) ≡ y
  | .inl (.inl _) => .refl
  | .inl (.inr _) => .refl
  | .inr _ => .refl

/-- A response from an identity of its form. -/
def ofSplit {B : Type} {y : (E₀ ⊕ (H × R)) ⊕ (B × (X × R))} {t : E₀ ⊕ ((H ⊕ (B × X)) × R)}
    (same : splitResource y ≡ t) : y ≡ joinResource t :=
  (joinSplit y).symm.trans (Identity.cong joinResource same)

/-- A step with no use of the resource: the resource of the state at a stop with a resource and
at a next state. -/
def keepResource {B : Type} (r : R) : E₀ ⊕ (H ⊕ (B × X)) → (E₀ ⊕ (H × R)) ⊕ (B × (X × R))
  | .inl e => .inl (.inl e)
  | .inr (.inl h) => .inl (.inr (h, r))
  | .inr (.inr y) => .inr (y.1, (y.2, r))

/-- A step from the response of a call of a machine on the resource: a stop of the call is a
stop with no resource, and a value of the call gives a step with no use of the next
resource. -/
def afterCall {B β E' : Type} (stop : E' → E₀) (next : β → E₀ ⊕ (H ⊕ (B × X))) :
    E' ⊕ (β × R) → (E₀ ⊕ (H × R)) ⊕ (B × (X × R))
  | .inl stopped => .inl (.inl (stop stopped))
  | .inr y => keepResource y.2 (next y.1)

/-- The condition of a step from the response of a call, from a condition `Q` of the response
that no stop of the call has: the condition of the step with no use of the resource, at each
value of the call with `Q`. -/
def afterCallOk {B β E' : Type} {stop : E' → E₀} {next : β → E₀ ⊕ (H ⊕ (B × X))}
    {Q : E' ⊕ (β × R) → Type} {M : (E₀ ⊕ (H × R)) ⊕ (B × (X × R)) → Type}
    (noStop : (e : E') → Q (.inl e) → Empty)
    (cont : (y : β × R) → Q (.inr y) → M (keepResource y.2 (next y.1))) :
    (out : E' ⊕ (β × R)) → Q out → M (afterCall stop next out)
  | .inl e, q => (noStop e q).elim
  | .inr y, q => cont y q

variable [PRSA R] {Bad : E₀ → Type} {s₂ : R}

/-- A step with no use of the resource is local. -/
def keepResourceLocal {B : Type} {r₁ r : R} (σ : PRSA.Sep r₁ s₂ r) :
    (y : E₀ ⊕ (H ⊕ (B × X))) →
      LocalAt Bad s₂ (splitResource (keepResource r₁ y)) (splitResource (keepResource r y))
  | .inl _ => .inr .refl
  | .inr (.inl _) => ⟨r, σ, .refl⟩
  | .inr (.inr _) => ⟨r, σ, .refl⟩

/-- A step from the response of a local call is local, when each stop of the call on a part
with no condition on the whole is a stop of `Bad`. -/
def afterCallLocal {B β E' : Type} {Bad' : E' → Type} {stop : E' → E₀}
    (bad : (e : E') → Bad' e → Bad (stop e)) (next : β → E₀ ⊕ (H ⊕ (B × X))) :
    (small big : E' ⊕ (β × R)) → LocalAt Bad' s₂ small big →
      LocalAt Bad s₂ (splitResource (afterCall stop next small))
        (splitResource (afterCall stop next big))
  | .inl _, _, .inl b => .inl (bad _ b)
  | .inl _, _, .inr same =>
    .inr (Identity.cong (fun o => splitResource (afterCall stop next o)) same)
  | .inr y, _, ⟨_, σ', same⟩ =>
    Identity.transport
      (fun o => LocalAt Bad s₂ (splitResource (keepResource y.2 (next y.1)))
        (splitResource (afterCall stop next o)))
      same.symm (keepResourceLocal σ' (next y.1))

end Split

/-! ### The conditions with a frame -/

section Frame

variable {L X R E₀ H A : Type} [PRSA R] {Bad : E₀ → Type} {s₂ : R}
variable (holds : A → X × R → Type) (specOf : L → A) (Stop : E₀ ⊕ (H × R) → Type)

/-- The condition of a state with the frame `s₂`: the condition at a part of the resource that
composes with `s₂`. -/
def framedHolds (s₂ : R) (P : A) : X × R → Type :=
  fun s => (r₁ : R) × PRSA.Sep r₁ s₂ s.2 × holds P (s.1, r₁)

/-- The condition of a stop with the frame `s₂`: a stop with a resource has the condition at a
part of the resource that composes with `s₂`. -/
def framedStop (s₂ : R) : E₀ ⊕ (H × R) → Type
  | .inl e => Stop (.inl e)
  | .inr z => (r₁ : R) × PRSA.Sep r₁ s₂ z.2 × Stop (.inr (z.1, r₁))

/-- The condition of a response, at its form of the frame rule. -/
def SplitPost (Q : A) {K : Intf L} (y : E₀ ⊕ ((H ⊕ (K.Exit × X)) × R)) : Type :=
  Fragment.Post holds specOf Stop Q (joinResource y)

/-- A response function is local at the frame `s₂`: at each composition of a part and the
frame, the response on the part gives the response on the whole. -/
abbrev ResponseLocal (Bad : E₀ → Type) (s₂ : R) {K : Intf L}
    (res : K.Entry × (X × R) → Response (X × R) (E₀ ⊕ (H × R)) K) : Type :=
  {r₁ r : R} → PRSA.Sep r₁ s₂ r → (e : K.Entry) → (x : X) →
    LocalAt Bad s₂ (splitResource (res (e, (x, r₁)))) (splitResource (res (e, (x, r))))

variable {holds specOf Stop}

/-- The condition with the frame at a response, from the framed condition of its form. -/
def postOfFramed {Q : A} {K : Intf L} : (big : Response (X × R) (E₀ ⊕ (H × R)) K) →
    Framed (SplitPost holds specOf Stop Q) s₂ (splitResource big) →
      Fragment.Post (framedHolds holds s₂) specOf (framedStop Stop s₂) Q big
  | .inl (.inl _), h => h
  | .inl (.inr _), h => h
  | .inr (none, _), h => h
  | .inr (some ⟨_, _⟩, _), h => h

/-- The condition at an entry on a part of the resource, from the condition with the frame. -/
def preOfFramed {P : A} {K : Intf L} : (e : K.Entry) → (x : X) → (r : R) →
    Fragment.Pre (framedHolds holds s₂) specOf P (e, (x, r)) →
      (r₁ : R) × PRSA.Sep r₁ s₂ r × Fragment.Pre holds specOf P (e, (x, r₁))
  | none, _, _, pre => pre
  | some ⟨_, _⟩, _, _, pre => pre

/-- The frame rule of a response function: the condition of a local response with the frame,
when no stop of `Bad` has the condition of a stop. -/
def frameOk (safe : (e : E₀) → Stop (.inl e) → Bad e → Empty) {K : Intf L}
    {res : K.Entry × (X × R) → Response (X × R) (E₀ ⊕ (H × R)) K}
    (loc : ResponseLocal Bad s₂ res) {P Q : A}
    (v : (a : K.Entry × (X × R)) → Fragment.Pre holds specOf P a →
      Fragment.Post holds specOf Stop Q (res a))
    (a : K.Entry × (X × R)) (pre : Fragment.Pre (framedHolds holds s₂) specOf P a) :
    Fragment.Post (framedHolds holds s₂) specOf (framedStop Stop s₂) Q (res a) :=
  let part := preOfFramed a.1 a.2.1 a.2.2 pre
  postOfFramed (res a)
    (Framed.ofLocal (Q := SplitPost holds specOf Stop Q) safe
      (splitResource (res (a.1, (a.2.1, part.1)))) (splitResource (res a))
      (Identity.transport (Fragment.Post holds specOf Stop Q) (joinSplit _).symm
        (v (a.1, (a.2.1, part.1)) part.2.2))
      (loc part.2.1 a.1 a.2.1))

variable (holds Stop) in
/-- The condition of a state with a frame of the predicate `F`: the separating conjunction of
the condition and `F`, at the resource. -/
def starHolds (F : R → Type) (P : A) : X × R → Type :=
  fun s => PRSA.Star (fun r₁ => holds P (s.1, r₁)) F s.2

variable (Stop) in
/-- The condition of a stop with a frame of the predicate `F`. -/
def starStop (F : R → Type) : E₀ ⊕ (H × R) → Type
  | .inl e => Stop (.inl e)
  | .inr z => PRSA.Star (fun r₁ => Stop (.inr (z.1, r₁))) F z.2

variable {F : R → Type}

/-- The frame of a condition with the predicate `F` at an entry, with `F` at the frame and the
condition with this frame. -/
def starPre {P : A} {K : Intf L} : (a : K.Entry × (X × R)) →
    Fragment.Pre (starHolds holds F) specOf P a →
      (s₂ : R) × F s₂ × Fragment.Pre (framedHolds holds s₂) specOf P a
  | (none, _), pre => ⟨pre.right, pre.qx, pre.left, pre.sep, pre.px⟩
  | (some ⟨_, _⟩, _), pre => ⟨pre.right, pre.qx, pre.left, pre.sep, pre.px⟩

/-- The condition with the predicate `F` at a response, from the condition with a frame that
has `F`. -/
def starPost {Q : A} {K : Intf L} (fq : F s₂) :
    (r : Response (X × R) (E₀ ⊕ (H × R)) K) →
      Fragment.Post (framedHolds holds s₂) specOf (framedStop Stop s₂) Q r →
        Fragment.Post (starHolds holds F) specOf (starStop Stop F) Q r
  | .inl (.inl _), h => h
  | .inl (.inr _), h => { px := h.2.2, sep := h.2.1, qx := fq }
  | .inr (none, _), h => { px := h.2.2, sep := h.2.1, qx := fq }
  | .inr (some ⟨_, _⟩, _), h => { px := h.2.2, sep := h.2.1, qx := fq }

end Frame

/-! ### Local steps give local code points -/

section Points

variable {L X R E₀ H A : Type} [PRSA R] {T : Target} {stackOf : L → List T.Entry}
variable (addr : L → Nat) (sem : T.Semantics (X × R) (E₀ ⊕ (H × R)))

/-- The steps of the instructions are local at the frame `s₂`, and a state with no step is a
stop with no resource. -/
structure Target.Semantics.Local (Bad : E₀ → Type) (s₂ : R) : Type where
  /-- The step of an instruction with no label is local. -/
  plain : {r₁ r : R} → PRSA.Sep r₁ s₂ r → (p : T.Plain) → (x : X) →
    LocalAt Bad s₂ (splitResource (sem.plain p (x, r₁))) (splitResource (sem.plain p (x, r)))
  /-- The step of an instruction with a reference is local. -/
  jump : {r₁ r : R} → PRSA.Sep r₁ s₂ r → (j : T.Jump) → (a : Nat) → (x : X) →
    LocalAt Bad s₂ (splitResource (sem.jump j a (x, r₁))) (splitResource (sem.jump j a (x, r)))
  /-- The stop of a state with no step has no resource. -/
  stuck : (e : E₀) × (sem.stuck ≡ .inl e)

variable {addr sem} {Bad : E₀ → Type} {s₂ : R}

/-- The response of a step to an address is local. -/
def leaveToLocal (stuck : (e : E₀) × (sem.stuck ≡ .inl e)) {K : Intf L} (ℓs : List L)
    (own : K.imp ≡ ℓs) (x : X) {r₁ r : R} (σ : PRSA.Sep r₁ s₂ r) :
    (o : Option (LabelIn ℓs)) →
      LocalAt Bad s₂ (splitResource (leaveTo sem ℓs own (x, r₁) o))
        (splitResource (leaveTo sem ℓs own (x, r) o))
  | none =>
    Identity.transport
      (fun e => LocalAt Bad s₂
        (splitResource (Sum.inl e : Response (X × R) (E₀ ⊕ (H × R)) K))
        (splitResource (Sum.inl e : Response (X × R) (E₀ ⊕ (H × R)) K)))
      stuck.2.symm (.inr .refl)
  | some _ => ⟨r, σ, .refl⟩

/-- The response of an instruction with no label in its machine code is local, from its
step. -/
def plainResponseLocal (stuck : (e : E₀) × (sem.stuck ≡ .inl e)) {K : Intf L} (ℓs : List L)
    (own : K.imp ≡ ℓs) :
    (small big : (E₀ ⊕ (H × R)) ⊕ (Option Nat × (X × R))) →
      LocalAt Bad s₂ (splitResource small) (splitResource big) →
        LocalAt Bad s₂ (splitResource (plainResponse addr sem ℓs own small))
          (splitResource (plainResponse addr sem ℓs own big))
  | .inl (.inl _), _, .inl bad => .inl bad
  | .inl (.inl _), _, .inr same =>
    .inr (Identity.cong (fun o => splitResource (plainResponse addr sem ℓs own o))
      (ofSplit same))
  | .inl (.inr _), _, ⟨r', σ', same⟩ =>
    ⟨r', σ', Identity.cong (fun o => splitResource (plainResponse addr sem ℓs own o))
      (ofSplit same)⟩
  | .inr (none, _), _, ⟨r', σ', same⟩ =>
    ⟨r', σ', Identity.cong (fun o => splitResource (plainResponse addr sem ℓs own o))
      (ofSplit same)⟩
  | .inr (some a, s), _, ⟨_, σ', same⟩ =>
    Identity.transport
      (fun o => LocalAt Bad s₂
        (splitResource (plainResponse addr sem ℓs own (.inr (some a, s))))
        (splitResource (plainResponse addr sem ℓs own o)))
      (ofSplit same).symm (leaveToLocal stuck ℓs own s.1 σ' (firstAt addr a ℓs))

/-- The response of an instruction with a reference is local, from its step. -/
def jumpResponseLocal {K : Intf L} {ℓ : L} (p : Elem ℓ K.imp) :
    (small big : (E₀ ⊕ (H × R)) ⊕ (Bool × (X × R))) →
      LocalAt Bad s₂ (splitResource small) (splitResource big) →
        LocalAt Bad s₂ (splitResource (jumpResponse p small))
          (splitResource (jumpResponse p big))
  | .inl (.inl _), _, .inl bad => .inl bad
  | .inl (.inl _), _, .inr same =>
    .inr (Identity.cong (fun o => splitResource (jumpResponse p o)) (ofSplit same))
  | .inl (.inr _), _, ⟨r', σ', same⟩ =>
    ⟨r', σ', Identity.cong (fun o => splitResource (jumpResponse p o)) (ofSplit same)⟩
  | .inr (true, _), _, ⟨r', σ', same⟩ =>
    ⟨r', σ', Identity.cong (fun o => splitResource (jumpResponse p o)) (ofSplit same)⟩
  | .inr (false, _), _, ⟨r', σ', same⟩ =>
    ⟨r', σ', Identity.cong (fun o => splitResource (jumpResponse p o)) (ofSplit same)⟩

/-- The response of an instruction of local steps is local. -/
def Instr.responseLocal (loc : sem.Local Bad s₂) {ψ₁ ψ₂ : List T.Entry} {K : Intf L}
    {r₁ r : R} (σ : PRSA.Sep r₁ s₂ r) (x : X) : (i : Instr T stackOf ψ₁ ψ₂ K.imp) →
    LocalAt Bad s₂ (splitResource (i.response (K := K) addr sem (x, r₁)))
      (splitResource (i.response (K := K) addr sem (x, r)))
  | .plain p _ own => plainResponseLocal loc.stuck [] own _ _ (loc.plain σ p x)
  | .jump j ℓ _ _ => jumpResponseLocal _ _ _ (loc.jump σ j (addr ℓ) x)
  | .ret p ℓs _ own => plainResponseLocal loc.stuck ℓs own _ _ (loc.plain σ p x)

/-- The response of each code point of local steps is local. -/
def Code.responseLocal (loc : sem.Local Bad s₂) {ψ₁ ψ₂ : List T.Entry} {K : Intf L} :
    (c : Code T stackOf ψ₁ ψ₂ K) → ResponseLocal Bad s₂ (c.response addr sem)
  | .instr i => fun σ _ x => Instr.responseLocal loc σ x i.px
  | .label _ _ _ _ => fun σ _ _ => ⟨_, σ, .refl⟩

/-! ### The frame rule of verified bytecode -/

variable {holds : A → X × R → Type} {specOf : L → A} {Stop : E₀ ⊕ (H × R) → Type}

/-- The frame rule of a verified code point: the same code point, with the frame `s₂` at each
condition. -/
def VerifiedPoint.frame (loc : sem.Local Bad s₂)
    (safe : (e : E₀) → Stop (.inl e) → Bad e → Empty) {i j : List T.Entry × A} {K : Intf L}
    (x : VerifiedPoint stackOf addr sem holds specOf Stop i j K) :
    VerifiedPoint stackOf addr sem (framedHolds holds s₂) specOf (framedStop Stop s₂) i j K where
  code := x.code
  ok := frameOk safe (Code.responseLocal loc x.code) x.ok

/-- The frame rule of verified bytecode: the frame rule of each code point. -/
def VerifiedBytecode.frame (loc : sem.Local Bad s₂)
    (safe : (e : E₀) → Stop (.inl e) → Bad e → Empty) {i k : List T.Entry × A} {K : Intf L}
    (b : VerifiedBytecode stackOf addr sem holds specOf Stop i k K) :
    VerifiedBytecode stackOf addr sem (framedHolds holds s₂) specOf (framedStop Stop s₂) i k K :=
  IStar.map (S := VerifiedPoint stackOf addr sem (framedHolds holds s₂) specOf
    (framedStop Stop s₂)) id (fun x => x.frame loc safe) b

/-- The frame rule of a verified code point with a predicate: the same code point, with the
separating conjunction of each condition and `F`. The steps are local at each frame. -/
def VerifiedPoint.star (F : R → Type) (loc : (s₂ : R) → sem.Local Bad s₂)
    (safe : (e : E₀) → Stop (.inl e) → Bad e → Empty) {i j : List T.Entry × A} {K : Intf L}
    (x : VerifiedPoint stackOf addr sem holds specOf Stop i j K) :
    VerifiedPoint stackOf addr sem (starHolds holds F) specOf (starStop Stop F) i j K where
  code := x.code
  ok a pre :=
    let part := starPre a pre
    starPost part.2.1 _ ((x.frame (loc part.1) safe).ok a part.2.2)

/-- The frame rule of verified bytecode with a predicate: the rule of each code point. -/
def VerifiedBytecode.star (F : R → Type) (loc : (s₂ : R) → sem.Local Bad s₂)
    (safe : (e : E₀) → Stop (.inl e) → Bad e → Empty) {i k : List T.Entry × A} {K : Intf L}
    (b : VerifiedBytecode stackOf addr sem holds specOf Stop i k K) :
    VerifiedBytecode stackOf addr sem (starHolds holds F) specOf (starStop Stop F) i k K :=
  IStar.map (S := VerifiedPoint stackOf addr sem (starHolds holds F) specOf (starStop Stop F))
    id (fun x => x.star F loc safe) b

/-- The frame rule keeps the listing of verified bytecode. -/
theorem VerifiedBytecode.listing_star (F : R → Type) (loc : (s₂ : R) → sem.Local Bad s₂)
    (safe : (e : E₀) → Stop (.inl e) → Bad e → Empty) :
    ∀ {i k : List T.Entry × A} {K : Intf L}
      (v : VerifiedBytecode stackOf addr sem holds specOf Stop i k K),
      Bytecode.listing (VerifiedBytecode.plain (VerifiedBytecode.star F loc safe v)) =
        Bytecode.listing (VerifiedBytecode.plain v)
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons x _ v =>
    congrArg (x.code.point :: ·) (VerifiedBytecode.listing_star F loc safe v)

end Points

end Sonatina
