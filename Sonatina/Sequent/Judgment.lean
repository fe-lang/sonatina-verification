import Sonatina.Sequent.Interface

/-!
# Specifications and admission of typed sequent transfers

Public and ordinary inputs can impose different behavioral obligations.
Each exit carries the evidence owed to the particular admission.
-/

set_option autoImplicit false
set_option genInjectivity false

universe t v r p q o s d a b x y z u u' w

namespace Sonatina.Sequent

open Prelude Prelude.Container Sonatina.Binding
open scoped Prelude

/-- A call with input X and response Y. Its positions are possible responses,
distinct from the argument slots of a wiring polynomial. -/
abbrev Call (X : Type x) (Y : Type y) : Container where
  Shape := X
  Pos _ := Y

abbrev Contract (X : Type x) (Y : Type y) := DepPoly.{x,y,p,q} (Call X Y)

variable {X : Type x} {Y : Type y} {Z : Type z}

/-- Specialize the entry of a contract, retaining the admission witness. -/
def restrict (S : Contract.{p,q,y,z} Y Z) (f : X → Y) : Contract X Z where
  Pre x := S.Pre (f x)
  Post x := S.Post (f x)

/-- The result must hold for each response allowed by the producer and consumer.
The consumer receives the message alone. Its proof can depend on the producer's
postcondition at that message. -/
structure Fits {U : Type o} (send : Y → U) (A : Contract X Y)
    (B : Contract U Z) (S : Contract X Z) where
  start : (x : X) → S.Pre x → A.Pre x
  resume : (x : X) → (h : S.Pre x) → (m : Y) → A.Post x (start x h) m →
    (k : B.Pre (send m)) × ((z : Z) → B.Post (send m) k z → S.Post x h z)

variable {Ty : Type t} {R : Type r} {V : Ty → Type v}

/-- A language supplies operation codes and verified implementations in a common
interface of external requests. No provider is chosen by the term constructors. -/
structure Language (R : Type r) (V : Ty → Type v) where
  Requests : Container.{s,d}
  assumes : DepPoly.{s,d,a,b} Requests
  Op : R → List Ty → Ports Ty → Type o
  spec : {i : R} → {Γ : List Ty} → {P : Ports Ty} →
    Op i Γ P → Contract.{p,q,v,max t v} (All V Γ) (Message V P)
  perform : {i : R} → {Γ : List Ty} → {P : Ports Ty} →
    Op i Γ P → All V Γ → Free Requests (Message V P)
  correct : {i : R} → {Γ : List Ty} → {P : Ports Ty} →
    (op : Op i Γ P) → ImplDep (spec op) assumes (perform op)

variable {Γ Δ : List Ty} {P I Q Zs E J : Ports Ty} {K : Labels Ty}

/-- Ordinary input and independent entry through any exposed label. -/
abbrev Input (V : Ty → Type v) (Γ : List Ty) (E : Ports Ty) := All V Γ ⊕ Message V E

def Input.select (args : Sub Γ Δ) : Input V Γ E → Input V Δ E :=
  Sum.map (fun xs => xs.select args) id

def Input.only : Input V Γ [] → All V Γ := Sum.elim id (fun m => m.1.2.ofNil)

abbrev Spec (V : Ty → Type v) (Γ : List Ty) (Z : Ports Ty) (K : Labels Ty) :=
  Contract.{p,q,max t v,max t v} (Input V Γ K.exports) (Output V Z K.imports)

def closedSpec (S : Contract (All V Γ) (Message V Zs)) : Spec V Γ Zs closed :=
  restrict S Input.only

/-- A consumer either runs at the selected entry or passes the escaping
jump to its environment. No external provider is chosen by this rule. -/
def Output.continueWith {C : Container} (f : Message V Q → Free C (Message V Zs)) :
    (J : Ports Ty) → Output V Q J → Free C (Output V Zs J)
  | [] => f
  | _ :: _ => Sum.elim (fun m => Free.map Sum.inl (f m)) (fun j => .pure (.inr j))

/-- Evidence at a bound transfer includes admission and a dependent return
map. An escape establishes the outer postcondition immediately. -/
def Output.Owes (B : Contract.{p,q} (Message V Q) (Message V Zs)) :
    (J : Ports Ty) → (Output V Zs J → Type q) → Output V Q J → Type (max t v p q)
  | [], post, m => (k : B.Pre m) × ((z : Message V Zs) → B.Post m k z → post z)
  | _ :: _, post, .inl m =>
    (k : B.Pre m) × ((z : Message V Zs) → B.Post m k z → post (.inl z))
  | _ :: _, post, .inr m => ULift.{max t v p} (post (.inr m))

def Output.justify {C : Container} {D : DepPoly C}
    {B : Contract (Message V Q) (Message V Zs)} {f : Message V Q → Free C (Message V Zs)}
    (ok : ImplDep B D f) :
    (J : Ports Ty) → (post : Output V Zs J → Type q) → (m : Output V Q J) →
    Owes B J post m → FreeDep D post (continueWith f J m)
  | [], _, m, h => FreeDep.mapQ h.2 _ (ok m h.1)
  | _ :: _, _, .inl m, h => (ok m h.1).bind fun z p => .pure (h.2 z p)
  | _ :: _, _, .inr _, h => .pure h.down

/-- The cut's two entry rules share the same split and the same consumer.
An exposed entry jumps directly to the consumer. -/
structure Link (prep : Wire P I) (w : Comp (need I) (offer Q) K)
    (A : Contract (All V Γ) (Message V P)) (B : Contract (Message V Q) (Message V Zs))
    (S : Spec V Γ Zs K) where
  start : (x : All V Γ) → S.Pre (.inl x) → A.Pre x
  resume : (x : All V Γ) → (h : S.Pre (.inl x)) → (m : Message V P) →
    A.Post x (start x h) m →
    Output.Owes B K.imports (S.Post (.inl x) h) (Transfer.route prep w m)
  enter : (m : Message V K.exports) → (h : S.Pre (.inr m)) →
    Output.Owes B K.imports (S.Post (.inr m) h)
      (Output.done (Transfer.enter w m) K.imports)

section
variable {A : Contract (All V Γ) (Message V P)} {B : Contract (Message V Q) (Message V Zs)}
  {S : Contract (All V Γ) (Message V Zs)} {prep : Wire P I}
  {w : Comp (need I) (offer Q) closed}

def Fits.link (h : Fits (Transfer.deliver prep w) A B S) : Link prep w A B (closedSpec S) :=
  ⟨h.start, h.resume, fun m => m.1.2.ofNil⟩
end

end Sonatina.Sequent

/-!
## Forward composition of open sequents

Ordinary exits supply the next environment. The co-contextual split
independently binds or passes on jumps. Acyclic execution requires all
imports of the right operand to survive this join.
-/

namespace Sonatina.Sequent

open Prelude Prelude.Container Sonatina.Binding
open scoped Prelude

variable {Ty : Type t} {V : Ty → Type v} {Γ Δ : List Ty} {P Z I : Ports Ty}
  {L R K : Labels Ty}

/-- The same split that determines the binding projection. A forward
join has no bound import from the right into the left. -/
structure Forward (L R K : Labels Ty) where
  binding : Comp L R K
  noBack : {x : List Ty} → Elem x binding.bindLeft.bound → Empty

def Output.fold {Y : Type w} (f : Message V Z → Y) :
    (I : Ports Ty) → (Message V I → Y) → Output V Z I → Y
  | [], _ => f
  | _ :: _, g => Sum.elim f g

/-- Select the fields for the next ordinary entry for each return tag. -/
abbrev Args (P : Ports Ty) (Δ : List Ty) := All (fun row => Sub row Δ) P

namespace Forward

variable (w : Forward L R K)

def enter : Input V Γ K.exports → Input V Γ L.exports ⊕ Input V Δ R.exports
  | .inl xs => .inl (.inl xs)
  | .inr m =>
    Sum.elim (fun i => .inl (.inr ⟨⟨_, i⟩, m.2⟩))
      (fun j => .inr (.inr ⟨⟨_, j⟩, m.2⟩)) (w.binding.expose m.1.2)

def handoff (args : Args P Δ) :
    Output V P L.imports → Input V Δ R.exports ⊕ Message V K.imports :=
  Output.fold (fun m => .inl (.inl (m.2.select (args.lookup m.1.2)))) L.imports fun m =>
    Sum.elim (fun i => .inl (.inr ⟨⟨_, i⟩, m.2⟩))
      (fun j => .inr ⟨⟨_, j⟩, m.2⟩) (w.binding.left m.1.2)

def residual {x : List Ty} (i : Elem x R.imports) : Elem x K.imports :=
  Sum.elim w.binding.imports.fromRight (fun j => (w.noBack j).elim)
    (w.binding.bindLeft.imports.classify i)

def right {x : List Ty} (i : Elem x R.imports) : w.binding.right i ≡ .inr (w.residual i) :=
  let h : (a : Elem x w.binding.ir ⊕ Elem x w.binding.bindLeft.bound) →
      Sum.map id w.binding.imports.fromRight
        (Sum.elim Sum.inr (fun j => Sum.inl (w.binding.bindLeft.exports.fromRight j)) a) ≡
      Sum.inr (Sum.elim w.binding.imports.fromRight (fun j => (w.noBack j).elim) a) :=
    fun a => match a with
      | .inl _ => .refl
      | .inr j => (w.noBack j).elim
  h (w.binding.bindLeft.imports.classify i)

def leave : Output V Z R.imports → Output V Z K.imports :=
  Output.fold (fun z => Output.done z K.imports) R.imports fun m =>
    Output.escape ⟨⟨_, w.residual m.1.2⟩, m.2⟩

variable {C : Container.{s,d}} {D : DepPoly C}
  {A : Spec.{t,v,p,q} V Γ P L} {B : Spec.{t,v,p,q} V Δ Z R}
  {S : Spec.{t,v,p,q} V Γ Z K}
  {a : Input V Γ L.exports → Free C (Output V P L.imports)}
  {b : Input V Δ R.exports → Free C (Output V Z R.imports)}

def finish (b : Input V Δ R.exports → Free C (Output V Z R.imports)) :
    Input V Δ R.exports ⊕ Message V K.imports → Free C (Output V Z K.imports)
  | .inl y => Free.map w.leave (b y)
  | .inr m => .pure (Output.escape m)

def run (args : Args P Δ) (a : Input V Γ L.exports → Free C (Output V P L.imports))
    (b : Input V Δ R.exports → Free C (Output V Z R.imports)) (x : Input V Γ K.exports) :=
  Sum.elim (fun l => (a l).bind fun m => w.finish b (w.handoff args m))
    (fun r => w.finish b (.inl r)) (w.enter x)

def Requires {X : Type u} {Y : Type u'} (T : Contract.{p,q} X Y) (post : Y → Type w)
    (x : X) := (h : T.Pre x) × ((y : Y) → T.Post x h y → post y)

def Due (B : Spec.{t,v,p,q} V Δ Z R) (post : Output V Z K.imports → Type q) :
    Input V Δ R.exports ⊕ Message V K.imports → Type (max t v p q)
  | .inl y => Requires B (fun z => post (w.leave z)) y
  | .inr m => ULift.{max t v p} (post (Output.escape m))

/-- The outer admission determines which subderivation must start.
Every result of the left derivation must justify a handoff or an escape. -/
def Fits (args : Args P Δ) (A : Spec.{t,v,p,q} V Γ P L) (B : Spec.{t,v,p,q} V Δ Z R)
    (S : Spec.{t,v,p,q} V Γ Z K) :=
  (x : Input V Γ K.exports) → (h : S.Pre x) →
  let due := w.Due B (S.Post x h)
  Sum.elim (Requires A (fun m => due (w.handoff args m))) (fun r => due (.inl r)) (w.enter x)

def justify (ok : ImplDep B D b) (post : Output V Z K.imports → Type q) :
    (z : Input V Δ R.exports ⊕ Message V K.imports) → w.Due B post z →
      FreeDep D post (w.finish b z)
  | .inl y, h => (ok y h.1).bind fun z p => .pure (h.2 z p)
  | .inr _, h => .pure h.down

def sound {args : Args P Δ} (link : w.Fits args A B S)
    (l : ImplDep A D a) (r : ImplDep B D b) : ImplDep S D (w.run args a b) :=
  fun x h =>
    let post := S.Post x h
    let due := w.Due B post
    let lift : (i : Input V Γ L.exports ⊕ Input V Δ R.exports) →
        Sum.elim (Requires A (fun m => due (w.handoff args m))) (fun y => due (.inl y)) i →
        FreeDep D post (Sum.elim (fun y => (a y).bind fun m => w.finish b (w.handoff args m))
          (fun y => w.finish b (.inl y)) i) :=
      fun i => match i with
        | .inl y => fun e => (l y e.1).bind
            (f := fun m => w.finish b (w.handoff args m))
            fun m p => w.justify r post _ (e.2 m p)
        | .inr y => fun e => w.justify r post (.inl y) e
    lift (w.enter x) (link x h)

end Forward
end Sonatina.Sequent
