import Prelude

/-!
# Transporting runs along a change of routing

A finite path of deterministic transfers ends at one implementation. The
caller supplies the two paths and their agreement on destinations and data.
The execution law is independent of how the compiler constructs the bindings.
-/

set_option autoImplicit false
set_option genInjectivity false

universe d s y w

namespace Sonatina

open Prelude
open scoped Prelude

/-- A destination includes the payload delivered to the body. A case split
follows the active tag. Source and intermediate types share the index universe
of the recursive family. The destination, output and body evidence vary independently. -/
inductive Route (D : Type d) : Type s → Type (max d (s + 1)) where
  | enter {S : Type s} (dest : S → D) : Route D S
  | via {S M : Type s} (step : S → M) (rest : Route D M) : Route D S
  | casesOf {L R : Type s} (left : Route D L) (right : Route D R) : Route D (L ⊕ R)

namespace Route

variable {S : Type s} {D : Type d} {Y : Type y}

def resolve : {X : Type s} → Route D X → X → D
  | _, .enter f => f
  | _, .via f path => resolve path ∘ f
  | _, .casesOf l r => Sum.elim (resolve l) (resolve r)

/-- A run retains the intermediate value, evidence of the step and the tail run. -/
def run (body : Rel.{d, y, w} D Y) : {X : Type s} → Route D X → Rel.{s, y, max s d w} X Y
  | _, .enter f => Rel.seq (Rel.lift.{_, _, _, s} (Rel.graph f)) body
  | _, .via f path => Rel.seq (Rel.lift.{_, _, _, s} (Rel.graph f)) (run body path)
  | _, .casesOf l r => Sum.elim (run body l) (run body r)

variable (body : Rel.{d, y, w} D Y)

/-- Compress the routing evidence or rebuild it around the same body run. -/
def normal : {X : Type s} → (p : Route D X) → (x : X) → (y : Y) →
    Iso (run body p x y) (body (resolve p x) y)
  | _, .enter f, x, y => Rel.graphSeq.{_, _, _, _, s} f body x y
  | _, .via f p, x, y => (Rel.graphSeq.{_, _, _, _, s} f (run body p) x y).trans (normal p (f x) y)
  | _, .casesOf l _, .inl x, y => normal l x y
  | _, .casesOf _ r, .inr x, y => normal r x y

variable {p q r : Route D S}

def move {a b : D} (h : a ≡ b) (y : Y) : Iso (body a y) (body b y) :=
  ⟨Identity.transport (fun d => body d y) h, Identity.transport (fun d => body d y) h.symm,
   Identity.transportSymm (fun d => body d y) h, Identity.symmTransport (fun d => body d y) h⟩

/-- Lift agreement at each source occurrence to an isomorphism of run families. -/
def lift (h : (x : S) → p.resolve x ≡ q.resolve x) :
    Rel.Agreement (run body p) (run body q) :=
  fun x y => ((normal body p x y).trans (move body (h x) y)).trans (normal body q x y).symm

/-- The lift preserves the particular body run, up to transport at its entry. -/
def preserves (h : (x : S) → p.resolve x ≡ q.resolve x) (x : S) (y : Y)
    (w : run body p x y) :
    (normal body q x y).to ((lift body h x y).to w) ≡
      (move body (h x) y).to ((normal body p x y).to w) :=
  (normal body q x y).toInv _

def self (p : Route D S) (x : S) (y : Y) (w : run body p x y) :
    (lift body (p := p) (q := p) (fun _ => .refl) x y).to w ≡ w :=
  (normal body p x y).invTo w

/-- Applying two lifts agrees pointwise with lifting the composite agreement. -/
def compose (h : (x : S) → p.resolve x ≡ q.resolve x)
    (k : (x : S) → q.resolve x ≡ r.resolve x) (x : S) (y : Y) (w : run body p x y) :
    (lift body (p := p) (q := r) (fun s => (h s).trans (k s)) x y).to w ≡
      (lift body k x y).to ((lift body h x y).to w) :=
  Identity.cong (normal body r x y).inv
    ((Identity.transportTrans (fun d => body d y) (h x) (k x) ((normal body p x y).to w)).trans
      (Identity.cong (move body (k x) y).to (preserves body h x y w).symm))

/-- A body returning its entire entry detects any change to the route's result. -/
def recover (h : Rel.Agreement (run Rel.id p) (run Rel.id q)) (x : S) :
    p.resolve x ≡ q.resolve x :=
  let w := (normal Rel.id p x (p.resolve x)).inv .refl
  let v := (h x (p.resolve x)).to w
  ((normal Rel.id q x (p.resolve x)).to v).symm

end Route

end Sonatina
