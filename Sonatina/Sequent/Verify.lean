import Sonatina.Sequent.Rel

/-!
# Dependent verification of open sequents

A derivation chooses the admission at each request before seeing the response.
A join binds evidence at its head exit. Both verification modes support a
strictly decreasing natural measure on back edges. Only a partial derivation
may use an invariant without a measure. The same derivation yields a receipt
along a given path, or computes that path itself when total.
-/

set_option autoImplicit false
set_option genInjectivity false

universe s p e v rr err w z q w' z' u

namespace Sonatina.Sequent
open Prelude Prelude.Container Sonatina.Binding Relational

variable {L : Sig.{s,p,e}} {V : L.Base → Type v} {R : Type rr} {E : Type err}
  {A B : Ty L.Base} {Γ Δ Θ D : Ctx L.Base}

/-- Only a transfer to the head exit requires the intermediate contract. -/
def StepPost {X Y : Type v} (Mid : X → R → Type q) (Q : Out R E Y → Type q) :
    Out R E (X ⊕ Y) → Type q
  | .inl e => Q (.inl e)
  | .inr (.inl x, t) => Mid x t
  | .inr (.inr y, t) => Q (.inr (y, t))

/-- On a back edge the body supplies a strictly smaller index and the
invariant at that index. Early exits and stops need no decrease. -/
abbrev Prev {X : Type v} (Inv : Nat → X → R → Type q) (n : Nat) (a : X) (s : R) :=
  (j : Nat) × PLift (j < n) × Inv j a s

mutual
  inductive Consumer.Verify (ops : PureOp L V)
      (r : DepPoly.{_,_,w,z} ((Eff L V).runtime R E)) :
      Bool → {A : Ty L.Base} → {D Γ : Ctx L.Base} → (Out R E (ExitVal V D) → Type q) →
      Consumer L A D Γ → Env V Γ → Val V A → R →
        Type (max s p e v rr err w z (q+1)) where
    | covar {tot A D Q x t} {i : Elem A D} :
        Q (.inr (ExitVal.inject i x, t)) →
        Consumer.Verify (@ops) r tot (D := D) Q (.covar i) ⟨⟩ x t
    | muTilde {tot A D Γ Q ρ x t} {d : Command L D (A :: Γ)} :
        Command.Verify (@ops) r tot Q d ⟨x, ρ⟩ t →
        Consumer.Verify (@ops) r tot Q (.muTilde d) ρ x t
    | drop {tot A D Γ Q ρ x t} {d : Command L D Γ} :
        Command.Verify (@ops) r tot Q d ρ t →
        Consumer.Verify (@ops) r tot Q (.drop (A := A) d) ρ x t
    | split {tot A B D Δ Γ Q ρ x t} {mask : Thin Δ [A, B]} {d : Command L D (Δ ++ Γ)} :
        Command.Verify (@ops) r tot Q d (All.append (mask.select (x.1, x.2, ⟨⟩)) ρ) t →
        Consumer.Verify (@ops) r tot Q (.split mask d) ρ x t
    | inl {tot A B D Γ Δ Θ Q ρ x t} {l : Consumer L A D Γ} {c : Cover Γ Δ Θ}
        {k : Consumer L B D Δ} :
        Consumer.Verify (@ops) r tot Q l (c.split ρ).1 x t →
        Consumer.Verify (@ops) r tot Q (.caseSum l c k) ρ (.inl x) t
    | inr {tot A B D Γ Δ Θ Q ρ y t} {l : Consumer L A D Γ} {c : Cover Γ Δ Θ}
        {k : Consumer L B D Δ} :
        Consumer.Verify (@ops) r tot Q k (c.split ρ).2 y t →
        Consumer.Verify (@ops) r tot Q (.caseSum l c k) ρ (.inr y) t

  inductive Command.Verify (ops : PureOp L V)
      (r : DepPoly.{_,_,w,z} ((Eff L V).runtime R E)) :
      Bool → {D Γ : Ctx L.Base} → (Out R E (ExitVal V D) → Type q) →
      Command L D Γ → Env V Γ → R → Type (max s p e v rr err w z (q+1)) where
    | cut {tot A D Γ Δ Θ Q ρ t} {p : Producer L A Γ} {c : Cover Γ Δ Θ} {k : Consumer L A D Δ} :
        Consumer.Verify (@ops) r tot Q k (c.split ρ).2 (p.evalVal V ops (c.split ρ).1) t →
        Command.Verify (@ops) r tot Q (.cut p c k) ρ t
    | perform {tot A B D Γ Δ Θ Q ρ t} {op : L.Eff A B} {p : Producer L A Γ}
        {c : Cover Γ Δ Θ} {k : Consumer L B D Δ}
        (pre : r.Pre (⟨op, p.evalVal V ops (c.split ρ).1⟩, t))
        (stop : ∀ err, r.Post _ pre (.inl err) → Q (.inl err))
        (next : ∀ b t', r.Post _ pre (.inr (b,t')) →
          Consumer.Verify (@ops) r tot Q k (c.split ρ).2 b t') :
        Command.Verify (@ops) r tot Q (.perform op p c k) ρ t
    | join {tot A D Γ Δ Θ Q ρ t} {d : Command L (A :: D) Γ} {c : Cover Γ Δ Θ}
        {k : Consumer L A D Δ} (Mid : Val V A → R → Type q)
        (first : Command.Verify (@ops) r tot (StepPost Mid Q) d (c.split ρ).1 t)
        (next : ∀ a t', Mid a t' → Consumer.Verify (@ops) r tot Q k (c.split ρ).2 a t') :
        Command.Verify (@ops) r tot Q (.join d c k) ρ t
    | loop {A D Γ Δ Θ Q ρ t} {p : Producer L A Γ} {c : Cover Γ Δ Θ} {k : Consumer L A (A :: D) Δ}
        (Inv : Val V A → R → Type q) (entry : Inv (p.evalVal V ops (c.split ρ).1) t)
        (step : ∀ a t', Inv a t' →
          Consumer.Verify (@ops) r false (StepPost Inv Q) k (c.split ρ).2 a t') :
        Command.Verify (@ops) r false Q (.loop p c k) ρ t
    | loopCount {tot A D Γ Δ Θ Q ρ t} {p : Producer L A Γ} {c : Cover Γ Δ Θ}
        {k : Consumer L A (A :: D) Δ} (Inv : Nat → Val V A → R → Type q)
        (n : Nat) (entry : Inv n (p.evalVal V ops (c.split ρ).1) t)
        (step : ∀ m a s, Inv m a s →
          Consumer.Verify (@ops) r tot (StepPost (Prev Inv m) Q) k (c.split ρ).2 a s) :
        Command.Verify (@ops) r tot Q (.loop p c k) ρ t
end

variable {tot : Bool} {ops : PureOp L V} {r : DepPoly.{_,_,w,z} ((Eff L V).runtime R E)}
  {Q : Out R E (ExitVal V D) → Type q} {ρ : Env V Γ} {t : R}

/-- A zero response has no value at which a continuation can be demanded. -/
def Consumer.Verify.absurd {x : Val V (.zero : Ty L.Base)} :
    Consumer.Verify ops r tot Q .absurd ⟨⟩ x t := PEmpty.elim x

/-- Both arms, each under the equation of the scrutinee. -/
def Consumer.Verify.caseSum {l : Consumer L A D Γ} {c : Cover Γ Δ Θ} {k : Consumer L B D Δ}
    {ρ : Env V Θ} {t : R} :
    (x : Val V (.sum A B)) →
    (∀ a, x = .inl a → Consumer.Verify ops r tot Q l (c.split ρ).1 a t) →
    (∀ b, x = .inr b → Consumer.Verify ops r tot Q k (c.split ρ).2 b t) →
    Consumer.Verify ops r tot Q (.caseSum l c k) ρ x t
  | .inl a, left, _ => .inl (left a rfl)
  | .inr b, _, right => .inr (right b rfl)

section Trivial

private def StepPost.any {X Y : Type v} {Q : Out R E Y → Type q} (give : ∀ o, Q o) :
    ∀ o, StepPost (fun _ : X => fun _ => PUnit) Q o
  | .inl e => give (.inl e)
  | .inr (.inl _, _) => ⟨⟩
  | .inr (.inr y, t) => give (.inr (y, t))

mutual
  private def Consumer.Verify.any (ops : PureOp L V) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → {Q : Out R E (ExitVal V D) → Type q} →
      (∀ o, Q o) → (k : Consumer L A D Γ) → (ρ : Env V Γ) → (x : Val V A) → (t : R) →
      Consumer.Verify ops (DepPoly.trivial.{_,_,w,z} _) false Q k ρ x t
    | _, _, _, _, _, .absurd, _, x, _ => PEmpty.elim x
    | _, _, _, _, give, .covar _, ⟨⟩, _, _ => .covar (give _)
    | _, _, _, _, give, .muTilde d, ρ, x, t => .muTilde (Command.Verify.any ops give d ⟨x,ρ⟩ t)
    | _, _, _, _, give, .drop d, ρ, _, t => .drop (Command.Verify.any ops give d ρ t)
    | _, _, _, _, give, .split mask d, ρ, x, t =>
      .split (Command.Verify.any ops give d (All.append (mask.select (x.1, x.2, ⟨⟩)) ρ) t)
    | _, _, _, _, give, .caseSum l c k, ρ, x, t => by
      cases x with
      | inl a => exact .inl (Consumer.Verify.any ops give l (c.split ρ).1 a t)
      | inr b => exact .inr (Consumer.Verify.any ops give k (c.split ρ).2 b t)

  private def Command.Verify.any (ops : PureOp L V) :
      {D Γ : Ctx L.Base} → {Q : Out R E (ExitVal V D) → Type q} → (∀ o, Q o) →
      (d : Command L D Γ) → (ρ : Env V Γ) → (t : R) →
      Command.Verify ops (DepPoly.trivial.{_,_,w,z} _) false Q d ρ t
    | _, _, _, give, .cut p c k, ρ, t =>
      .cut (Consumer.Verify.any ops give k (c.split ρ).2 (p.evalVal V ops (c.split ρ).1) t)
    | _, _, _, give, .perform _ _ c k, ρ, _ =>
      .perform ⟨⟩ (fun _ _ => give _)
        (fun b t _ => Consumer.Verify.any ops give k (c.split ρ).2 b t)
    | D, _, _, give, .join d c k, ρ, t =>
      .join (fun _ _ => PUnit)
        (Command.Verify.any ops (D := _ :: D) (StepPost.any give) d (c.split ρ).1 t)
        (fun b s _ => Consumer.Verify.any ops give k (c.split ρ).2 b s)
    | D, _, _, give, .loop _ c k, ρ, _ =>
      .loop (fun _ _ => PUnit) ⟨⟩
        (fun b s _ => Consumer.Verify.any ops (D := _ :: D) (StepPost.any give) k (c.split ρ).2 b s)
end

/-- Admit all requests and require no information about any outcome.
This supplies neither a finite run nor a permission to frame an unsafe stop. -/
def Command.Verify.trivial (ops : PureOp L V) (d : Command L D Γ) (ρ : Env V Γ) (t : R) :
    Command.Verify ops (DepPoly.trivial.{_,_,w,z} ((Eff L V).runtime R E)) false
      (fun _ => PUnit.{q+1}) d ρ t :=
  Command.Verify.any ops (fun _ => ⟨⟩) d ρ t

end Trivial

variable {k : Consumer L A D Γ} {d : Command L D Γ} {x : Val V A}
  {r' : DepPoly.{_,_,w',z'} ((Eff L V).runtime R E)}
  {Q' : Out R E (ExitVal V D) → Type q}

private def StepPost.bimap {X Y : Type v} {Q : Out R E Y → Type q}
    {T : Out R E Y → Type u} {I : X → R → Type q} {J : X → R → Type u}
    (g : ∀ a t, I a t → J a t) (f : ∀ o, Q o → T o) :
    ∀ o, StepPost I Q o → StepPost J T o
  | .inl e, h => f (.inl e) h
  | .inr (.inl a, t), h => g a t h
  | .inr (.inr y, t), h => f (.inr (y,t)) h

private def StepPost.mapHead {X Y : Type v} {Q : Out R E Y → Type q}
    {I J : X → R → Type q} (f : ∀ a t, I a t → J a t) :
    ∀ o, StepPost I Q o → StepPost J Q o :=
  StepPost.bimap f (fun _ => id)

/-! A map chooses a new admission and decodes the provider's postcondition.
Only final outcomes use the result map. Intermediate contracts remain in
scope, lifted into the postcondition universe only when raising it. The index map preserves
partiality so it can forget a termination guarantee but cannot add one. -/

section Transport

variable (mode : Bool → Bool) (partialOK : mode false = false)
         (lift : Type q → Type u) (up : ∀ {X}, X → lift X) (down : ∀ {X}, lift X → X)

include partialOK up down in
mutual
  private def Consumer.Verify.transport {tot : Bool} {A D Γ} {k : Consumer L A D Γ}
      {ρ : Env V Γ} {x : Val V A} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      {T : Out R E (ExitVal V D) → Type u} (h : Consumer.Verify ops r tot Q k ρ x t)
      (m : r.Map r') (f : ∀ o, Q o → T o) : Consumer.Verify ops r' (mode tot) T k ρ x t :=
    match h with
    | .covar receipt => .covar (f _ receipt)
    | .muTilde g => .muTilde (g.transport m f)
    | .drop g => .drop (g.transport m f)
    | .split g => .split (g.transport m f)
    | .inl g => .inl (g.transport m f)
    | .inr g => .inr (g.transport m f)
  termination_by structural h

  private def Command.Verify.transport {tot : Bool} {D Γ} {d : Command L D Γ}
      {ρ : Env V Γ} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      {T : Out R E (ExitVal V D) → Type u} (h : Command.Verify ops r tot Q d ρ t)
      (m : r.Map r') (f : ∀ o, Q o → T o) : Command.Verify ops r' (mode tot) T d ρ t :=
    match h with
    | .cut g => .cut (g.transport m f)
    | .perform pre stop next =>
      let a := m _ pre
      .perform a.1 (fun e post => f _ (stop e (a.2 _ post)))
        (fun b t post => (next b t (a.2 _ post)).transport m f)
    | .join Mid first next =>
      .join (fun a t => lift (Mid a t))
        (first.transport m (StepPost.bimap (fun _ _ => up) f))
        (fun a t z => (next a t (down z)).transport m f)
    | .loop Inv entry step => by
      rw [partialOK]
      refine .loop (fun a t => lift (Inv a t)) (up entry) ?_
      intro a t z
      exact partialOK ▸ (step a t (down z)).transport m
        (StepPost.bimap (J := fun a s => lift (Inv a s)) (fun _ _ => up) f)
    | .loopCount Inv n entry step =>
      .loopCount (fun i a t => lift (Inv i a t)) n (up entry) fun i a t z =>
        (step i a t (down z)).transport m
          (StepPost.bimap (I := Prev Inv i) (fun _ _ y => ⟨y.1, y.2.1, up y.2.2⟩) f)
  termination_by structural h
end

end Transport

def Command.Verify.mapSpec (h : Command.Verify ops r tot Q d ρ t) (m : r.Map r') :
    Command.Verify ops r' tot Q d ρ t :=
  h.transport id rfl id id id m (fun _ => id)

def Command.Verify.mapQ (h : Command.Verify ops r tot Q d ρ t) (f : ∀ o, Q o → Q' o) :
    Command.Verify ops r tot Q' d ρ t :=
  h.transport id rfl id id id (DepPoly.Map.id r) f

def Command.Verify.weaken (h : Command.Verify ops r true Q d ρ t) :
    Command.Verify ops r false Q d ρ t :=
  h.transport (fun _ => false) rfl id id id (DepPoly.Map.id r) (fun _ => id)

/-- Raise the universe of the receipt and of every stored contract. -/
def Command.Verify.raise {T : Out R E (ExitVal V D) → Type (max q u)}
    (h : Command.Verify ops r tot Q d ρ t) (f : ∀ o, Q o → T o) :
    Command.Verify ops r tot T d ρ t :=
  h.transport id rfl ULift.{u} ULift.up ULift.down (DepPoly.Map.id r) f

def Consumer.Verify.mapSpec (h : Consumer.Verify ops r tot Q k ρ x t) (m : r.Map r') :
    Consumer.Verify ops r' tot Q k ρ x t :=
  h.transport id rfl id id id m (fun _ => id)

def Consumer.Verify.mapQ (h : Consumer.Verify ops r tot Q k ρ x t) (f : ∀ o, Q o → Q' o) :
    Consumer.Verify ops r tot Q' k ρ x t :=
  h.transport id rfl id id id (DepPoly.Map.id r) f

def Consumer.Verify.weaken (h : Consumer.Verify ops r true Q k ρ x t) :
    Consumer.Verify ops r false Q k ρ x t :=
  h.transport (fun _ => false) rfl id id id (DepPoly.Map.id r) (fun _ => id)

/-- Raise the universe of the receipt and of every stored contract. -/
def Consumer.Verify.raise {T : Out R E (ExitVal V D) → Type (max q u)}
    (h : Consumer.Verify ops r tot Q k ρ x t) (f : ∀ o, Q o → T o) :
    Consumer.Verify ops r tot T k ρ x t :=
  h.transport id rfl ULift.{u} ULift.up ULift.down (DepPoly.Map.id r) f

section Unroll

variable {D' : Ctx L.Base}

/-- A handler may move to a new exit with an adapted payload. An unhandled
stop must still establish the new postcondition without calling the adapter. -/
private structure Routed (ops : PureOp L V) (f : Route L D D')
    (Q : Out R E (ExitVal V D) → Type q) (T : Out R E (ExitVal V D') → Type q) where
  stop : ∀ e, Q (.inl e) → T (.inl e)
  send : ∀ {B} (i : Elem B D) (b : Val V B) s, Q (.inr (ExitVal.inject i b,s)) →
    T (.inr (ExitVal.inject (f B i).2.2 ((f B i).2.1.evalVal V ops ⟨b,⟨⟩⟩),s))

private def Routed.lift {f : Route L D D'} {T : Out R E (ExitVal V D') → Type q}
    (g : Routed ops f Q T) (Mid : Val V A → R → Type q) :
    Routed ops (f.lift A) (StepPost Mid Q) (StepPost Mid T) where
  stop := g.stop
  send := by
    intro B i
    cases i with
    | here => exact fun _ _ => id
    | there i => exact g.send i

mutual
  private def Consumer.Verify.route {tot : Bool} {A D Γ} {k : Consumer L A D Γ} {ρ : Env V Γ}
      {x : Val V A} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      (h : Consumer.Verify ops r tot Q k ρ x t) {D'} {f : Route L D D'}
      {T : Out R E (ExitVal V D') → Type q} (g : Routed ops f Q T) :
      Consumer.Verify ops r tot T (k.route f) ρ x t :=
    match h with
    | .covar (i := i) receipt => .muTilde (.cut (.covar (g.send i _ _ receipt)))
    | .muTilde b => .muTilde (b.route g)
    | .drop b => .drop (b.route g)
    | .split b => .split (b.route g)
    | .inl b => .inl (b.route g)
    | .inr b => .inr (b.route g)
  termination_by structural h

  private def Command.Verify.route {tot : Bool} {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r tot Q d ρ t)
      {D'} {f : Route L D D'} {T : Out R E (ExitVal V D') → Type q} (g : Routed ops f Q T) :
      Command.Verify ops r tot T (d.route f) ρ t :=
    match h with
    | .cut b => .cut (b.route g)
    | .perform pre stop next =>
      .perform pre (fun e post => g.stop e (stop e post)) (fun b s z => (next b s z).route g)
    | .join Mid first next =>
      .join Mid (first.route (g.lift Mid)) (fun a s z => (next a s z).route g)
    | .loop Inv entry step =>
      .loop Inv entry (fun a s z => (step a s z).route (g.lift Inv))
    | .loopCount Inv n entry step =>
      .loopCount Inv n entry fun i a t z => (step i a t z).route (g.lift (Prev Inv i))
  termination_by structural h
end

/-- Reuse the step invariant for two rounds. A stop or outer exit from
the first copy bypasses the second with its original receipt. -/
def Consumer.Verify.twice {body : Consumer L A (A :: D) Γ}
    {Inv : Val V A → R → Type q}
    (step : ∀ a t, Inv a t → Consumer.Verify ops r tot (D := A :: D) (StepPost Inv Q) body ρ a t) :
    ∀ a t, Inv a t → Consumer.Verify ops r tot (D := A :: D) (StepPost Inv Q) body.twice ρ a t :=
  let g : Routed ops (Route.weaken A D) Q (StepPost Inv Q) :=
    ⟨fun _ => id, fun _ _ _ => id⟩
  fun a s h => by
    refine .muTilde (.join Inv (.cut ?_) ?_)
    · dsimp only [Sep.split]
      rw [Cover.splitDiag, Cover.splitAllRight]
      exact (step a s h).route (g.lift Inv)
    · dsimp only [Sep.split]
      rw [Cover.splitDiag]
      exact step

/-- Fuse two rounds while preserving strict descent on every back edge. -/
def Consumer.Verify.twiceCount {body : Consumer L A (A :: D) Γ}
    {Inv : Nat → Val V A → R → Type q}
    (step : ∀ n a t, Inv n a t →
      Consumer.Verify ops r tot (D := A :: D) (StepPost (Prev Inv n) Q) body ρ a t) :
    ∀ n a t, Inv n a t →
      Consumer.Verify ops r tot (D := A :: D) (StepPost (Prev Inv n) Q) body.twice ρ a t :=
  fun n a s h => by
    let g : Routed ops (Route.weaken A D) Q (StepPost (Prev Inv n) Q) :=
      ⟨fun _ => id, fun _ _ _ => id⟩
    refine .muTilde (.join (Prev Inv n) (.cut ?_) ?_)
    · dsimp only [Sep.split]
      rw [Cover.splitDiag, Cover.splitAllRight]
      exact (step n a s h).route (g.lift (Prev Inv n))
    · dsimp only [Sep.split]
      rw [Cover.splitDiag]
      rintro b t ⟨i, ⟨lt⟩, inv⟩
      exact (step i b t inv).mapQ (StepPost.mapHead fun _ _ z =>
        ⟨z.1, ⟨Nat.lt_trans z.2.1.down lt⟩, z.2.2⟩)

end Unroll

section Run

variable {X Y : Type v} {m : Machine (Eff L V) R E}

/-- A stop skips the rest of a computation. The proof follows the actual reply. -/
private def runRequest {Q : Out R E Y → Type q} {k : X → Comp R E Y}
    {P : Out R E X → Type z} (stop : ∀ e, P (.inl e) → Q (.inl e))
    (next : ∀ x s, P (.inr (x,s)) → ∀ out, k x s out → Q out)
    (o : Out R E X) (post : P o) (out : Out R E Y) (path : Relational.resume k o out) : Q out :=
  match o with
  | .inl e => path.down.down ▸ stop e post
  | .inr (x,s) => next x s post out path

private def runJoin {Q : Out R E Y → Type q} {k : X → Comp R E Y}
    {Mid : X → R → Type q}
    (next : ∀ x s, Mid x s → ∀ out, k x s out → Q out)
    (o : Out R E (X ⊕ Y)) (post : StepPost Mid Q o) (out : Out R E Y)
    (path : Relational.resume (Sum.elim k Relational.ret) o out) : Q out :=
  match o with
  | .inl _ => path.down.down ▸ post
  | .inr (.inl x,s) => next x s post out path
  | .inr (.inr _,_) => path.down.down ▸ post

private def runLoop {Q : Out R E Y → Type q} {k : X → Comp R E (X ⊕ Y)}
    {Inv : X → R → Type q}
    (step : ∀ x s, Inv x s → ∀ o, k x s o → StepPost Inv Q o)
    {x : X} {s : R} {out : Out R E Y} (path : Relational.iter k x s out) : Inv x s → Q out :=
  Loop.elim (F := Relational.body k) (R := fun a o => Inv a.1 a.2 → Q o)
    (fun a o run h => by
      cases o with
      | inl e => exact step _ _ h _ run
      | inr y => exact step _ _ h _ run)
    (fun a b _ run ih h => ih (step a.1 a.2 h (.inr (.inl b.1, b.2)) run)) path

mutual
  def Consumer.Verify.run {tot : Bool} {A D Γ} {k : Consumer L A D Γ} {ρ : Env V Γ} {x : Val V A} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Consumer.Verify ops r tot Q k ρ x t)
      (ev : Evidence r m) {out : Out R E (ExitVal V D)}
      (path : k.eval (ElgotModel.rel m ops) ρ x t out) : Q out :=
    match h with
    | .covar receipt => path.down.down ▸ receipt
    | .muTilde g => g.run ev path
    | .drop g => g.run ev path
    | .split g => g.run ev path
    | .inl g => g.run ev path
    | .inr g => g.run ev path
  termination_by structural h

  /-- Execute a derivation at a finite run of the given provider. -/
  def Command.Verify.run {tot : Bool} {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r tot Q d ρ t)
      (ev : Evidence r m) {out : Out R E (ExitVal V D)}
      (path : d.eval (ElgotModel.rel m ops) ρ t out) : Q out :=
    match h with
    | .cut g => g.run ev path
    | .perform (k := k) (c := c) pre stop next =>
      runRequest (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2)
        (P := r.Post _ pre) stop (fun b s z _ run => (next b s z).run ev run)
        _ (ev _ pre) _ path
    | .join (k := k) (c := c) Mid first next =>
      runJoin (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2)
        (Mid := Mid) (fun a s z _ run => (next a s z).run ev run)
        path.1 (first.run ev path.2.1) out path.2.2
    | .loop (k := k) (c := c) Inv entry step =>
      runLoop (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2) (Inv := Inv)
        (fun a s z _ run => (step a s z).run ev run) path entry
    | .loopCount (k := k) (c := c) Inv n entry step =>
      runLoop (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2) (Q := Q)
        (Inv := fun a s => (i : Nat) × Inv i a s)
        (fun a s z o run => StepPost.mapHead (I := Prev Inv z.1) (Q := Q)
          (fun _ _ v => ⟨v.1, v.2.2⟩) o ((step z.1 a s z.2).run ev run)) path ⟨n,entry⟩
  termination_by structural h
end

private def totalRequest {Q : Out R E Y → Type q} {k : X → Comp R E Y}
    {P : Out R E X → Type z} (stop : ∀ e, P (.inl e) → Q (.inl e))
    (next : ∀ x s, P (.inr (x,s)) → (out : Out R E Y) × k x s out × Q out) :
    (o : Out R E X) → P o → (out : Out R E Y) × Relational.resume k o out × Q out
  | .inl e, post => ⟨.inl e, ⟨⟨rfl⟩⟩, stop e post⟩
  | .inr (x,s), post => next x s post

private def totalJoin {Q : Out R E Y → Type q} {k : X → Comp R E Y}
    {Mid : X → R → Type q}
    (next : ∀ x s, Mid x s → (out : Out R E Y) × k x s out × Q out) :
    (o : Out R E (X ⊕ Y)) → StepPost Mid Q o →
      (out : Out R E Y) × Relational.resume (Sum.elim k Relational.ret) o out × Q out
  | .inl e, post => ⟨.inl e, ⟨⟨rfl⟩⟩, post⟩
  | .inr (.inl x, s), post => next x s post
  | .inr (.inr y, s), post => ⟨.inr (y,s), ⟨⟨rfl⟩⟩, post⟩

/-- One structural recursion on an upper bound suffices for arbitrary
strict decreases of the invariant's index. -/
private def totalLoop {Q : Out R E Y → Type q} {k : X → Comp R E (X ⊕ Y)}
    {Inv : Nat → X → R → Type q}
    (step : ∀ n x s, Inv n x s → (o : Out R E (X ⊕ Y)) × k x s o × StepPost (Prev Inv n) Q o) :
    (bound n : Nat) → n ≤ bound → (x : X) → (s : R) → Inv n x s →
      (out : Out R E Y) × Relational.iter k x s out × Q out
  | bound, n, le, x, s, h =>
    match step n x s h with
    | ⟨.inl e, run, post⟩ => ⟨.inl e, .exit run, post⟩
    | ⟨.inr (.inr y, t), run, post⟩ => ⟨.inr (y,t), .exit run, post⟩
    | ⟨.inr (.inl x', t), run, post⟩ =>
      match bound with
      | 0 => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le post.2.1.down le))
      | b + 1 =>
        let smaller := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le post.2.1.down le)
        let r := totalLoop step b post.1 smaller x' t post.2.2
        ⟨r.1, .next (a' := (x',t)) run r.2.1, r.2.2⟩

mutual
  private def Consumer.Verify.runTotal {tot : Bool} {A D Γ} {k : Consumer L A D Γ}
      {ρ : Env V Γ} {x : Val V A} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Consumer.Verify ops r tot Q k ρ x t)
      (yes : tot = true) (ev : Evidence r m) :
      (out : Out R E (ExitVal V D)) × k.eval (ElgotModel.rel m ops) ρ x t out × Q out :=
    match h with
    | .covar receipt => ⟨_, ⟨⟨rfl⟩⟩, receipt⟩
    | .muTilde g => g.runTotal yes ev
    | .drop g => g.runTotal yes ev
    | .split g => g.runTotal yes ev
    | .inl g => g.runTotal yes ev
    | .inr g => g.runTotal yes ev
  termination_by structural h

  private def Command.Verify.runTotal {tot : Bool} {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r tot Q d ρ t)
      (yes : tot = true) (ev : Evidence r m) :
      (out : Out R E (ExitVal V D)) × d.eval (ElgotModel.rel m ops) ρ t out × Q out :=
    match h with
    | .cut g => g.runTotal yes ev
    | .perform (k := k) (c := c) pre stop next =>
      totalRequest (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2)
        (P := r.Post _ pre) stop (fun b s z => (next b s z).runTotal yes ev) _ (ev _ pre)
    | .join (k := k) (c := c) Mid first next =>
      let a := first.runTotal yes ev
      let b := totalJoin (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2) (Mid := Mid)
        (fun a s z => (next a s z).runTotal yes ev) a.1 a.2.2
      ⟨b.1, ⟨a.1, a.2.1, b.2.1⟩, b.2.2⟩
    | .loop _ _ _ => nomatch yes
    | .loopCount (k := k) (c := c) Inv n entry step =>
      totalLoop (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2) (Inv := Inv)
        (fun n a s z => (step n a s z).runTotal yes ev) n n (Nat.le_refl n) _ _ entry
  termination_by structural h
end

def Consumer.Verify.total (h : Consumer.Verify ops r true Q k ρ x t) (ev : Evidence r m) :
    (out : Out R E (ExitVal V D)) × k.eval (ElgotModel.rel m ops) ρ x t out × Q out :=
  h.runTotal rfl ev

/-- Compute a finite run and its receipt from a total derivation. -/
def Command.Verify.total (h : Command.Verify ops r true Q d ρ t) (ev : Evidence r m) :
    (out : Out R E (ExitVal V D)) × d.eval (ElgotModel.rel m ops) ρ t out × Q out :=
  h.runTotal rfl ev

end Run

section Frame

variable [PRSA R] {F : R → Type u}

/-- Every re-entry must exhibit the very same retained frame. -/
private def held {X : Type v} (Mid : X → R → Type q) (frame : R) (x : X) (whole : R) :=
  (sent : R) × PRSA.Sep sent frame whole × Mid x sent

-- Carry the result map through the derivation. At a nested binder only
-- bypass and stop receipts pass outwards, avoiding a second traversal.
private def frameStep {X Y : Type v} {Q : Out R E Y → Type q}
    {T : Out R E Y → Type (max rr q)} (Mid : X → R → Type q)
    {frame : R} (give : ∀ o, Framed Q frame o → T o) :
    ∀ o, Framed (StepPost Mid Q) frame o → StepPost (held Mid frame) T o
  | .inl e, h => give (.inl e) h
  | .inr (.inl _, _), h => h
  | .inr (.inr y, t), h => give (.inr (y,t)) h

mutual
  private def Consumer.Verify.frameTo {tot : Bool} {A D Γ} {k : Consumer L A D Γ} {ρ : Env V Γ}
      {x : Val V A} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      (h : Consumer.Verify ops r tot Q k ρ x t)
      {frame whole : R} (σ : PRSA.Sep t frame whole) (f : F frame)
      {T : Out R E (ExitVal V D) → Type (max rr q)} (give : ∀ o, Framed Q frame o → T o) :
      Consumer.Verify ops (r.frame F) tot T k ρ x whole :=
    match h with
    | .covar receipt => .covar (give _ ⟨_, σ, receipt⟩)
    | .muTilde g => .muTilde (g.frameTo σ f give)
    | .drop g => .drop (g.frameTo σ f give)
    | .split g => .split (g.frameTo σ f give)
    | .inl g => .inl (g.frameTo σ f give)
    | .inr g => .inr (g.frameTo σ f give)
  termination_by structural h

  private def Command.Verify.frameTo {tot : Bool} {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r tot Q d ρ t)
      {frame whole : R} (σ : PRSA.Sep t frame whole) (f : F frame)
      {T : Out R E (ExitVal V D) → Type (max rr q)} (give : ∀ o, Framed Q frame o → T o) :
      Command.Verify ops (r.frame F) tot T d ρ whole :=
    match h with
    | .cut g => .cut (g.frameTo σ f give)
    | .perform pre stop next =>
      .perform {px := pre, sep := σ, qx := f}
        (fun e post => give (.inl e) ⟨stop e post.down⟩)
        (fun b _ post => (next b post.1 post.2.2).frameTo post.2.1 f give)
    | .join Mid first next =>
      .join (held Mid frame) (first.frameTo σ f (frameStep Mid give))
        (fun a _ z => (next a z.1 z.2.2).frameTo z.2.1 f give)
    | .loop Inv entry step =>
      .loop (held Inv frame) ⟨t, σ, entry⟩ fun a _ z =>
        (step a z.1 z.2.2).frameTo z.2.1 f (frameStep Inv give)
    | .loopCount Inv n entry step =>
      .loopCount (fun i => held (Inv i) frame) n ⟨t, σ, entry⟩ fun i a _ z =>
        (step i a z.1 z.2.2).frameTo z.2.1 f fun o receipt =>
          StepPost.mapHead (I := held (Prev Inv i) frame) (Q := T)
            (fun _ _ y => ⟨y.2.2.1, y.2.2.2.1, y.1, y.2.1, y.2.2.2.2⟩)
            o (frameStep (Prev Inv i) give o receipt)
  termination_by structural h
end

/-- Install the caller frame at each request, local exit and back edge. -/
def Command.Verify.frame (h : Command.Verify ops r tot Q d ρ t)
    {frame whole : R} (σ : PRSA.Sep t frame whole) (f : F frame) :
    Command.Verify ops (r.frame F) tot (Framed Q frame) d ρ whole :=
  h.frameTo σ f (fun _ => id)

/-- A saturated specification already admits arbitrary disjoint extensions.
Fuse the two frames at each request, retaining the exact caller frame in the receipt. -/
def Command.Verify.frameIn
    (h : Command.Verify ops (r.frame (fun _ => PUnit.{u+1})) tot Q d ρ t)
    {frame whole : R} (σ : PRSA.Sep t frame whole) :
    Command.Verify ops (r.frame (fun _ => PUnit.{u+1})) tot (Framed Q frame) d ρ whole :=
  let top := fun _ : R => PUnit.{u+1}
  (h.frame (F := top) σ ⟨⟩).mapSpec ((r.frameAssoc top top).trans
    (DepPoly.frameMap (DepPoly.Map.id r) (fun _ => ⟨⟩)))

end Frame

section Demand

variable {C : Container.{s,p}} {X Y : Type v}
  {r : DepPoly.{max s rr, max p rr err, w, z} (C.runtime R E)}
  {Q : Out R E Y → Type (max s p v rr err w z q)}

private abbrev tail (f : X → Free C Y) : (X ⊕ Y) → Free C Y := Sum.elim f .pure

/-- A transfer to the bound exit carries the remaining verification at that
exact payload and state. Its universe accounts for the full request evidence. -/
private abbrev need (r : DepPoly.{max s rr, max p rr err, w, z} (C.runtime R E))
    (Q : Out R E Y → Type q) (f : X → Free C Y) (x : X) (t : R) :=
  FreeDep r Q ((f x).thread t)

private def splitLeaf (f : X → Free C Y) (o : Out R E (X ⊕ Y)) :
    FreeDep r Q (Free.resume (tail f) o) → StepPost (need r Q f) Q o :=
  match o with
  | .inl _ => fun h => h.result
  | .inr (.inl _, _) => fun h => h
  | .inr (.inr _, _) => fun h => h.result

/-- Cut the threaded derivation at the first command's exits. Only the
head exit needs a continuation. Stops and bypasses already carry the receipt. -/
private def splitTree (f : X → Free C Y) (x : Free C (X ⊕ Y)) (t : R)
    (h : FreeDep r Q ((x.bind (tail f)).thread t)) :
    FreeDep r (StepPost (need r Q f) Q) (x.thread t) :=
  FreeDep.mapQ (splitLeaf.{s,p,v,rr,err,w,z,q} f) (x.thread t)
    (FreeDep.toDemand (Free.resume (tail f)) (x := x.thread t)
      (h.reindex (Free.threadBind (tail f) x t)))

private theorem mapResult {C : Container.{s,p}} {r : DepPoly.{s,p,w,z} C}
    {X : Type v} {Q : X → Type q} {T : X → Type u}
    {provider : Section C} (ev : Evidence r provider) (g : (x : X) → Q x → T x) :
    (x : Free C X) → (h : FreeDep r Q x) →
    (FreeDep.mapQ g x h).run ev = g (x.run provider) (h.run ev)
  | .pure _, _ => rfl
  | .request a k, h =>
    mapResult ev g (k (provider a)) (h.parts.2 (provider a) (ev a h.parts.1))

variable {m : Machine C R E}

private def finish (ev : Evidence r m) (f : X → Free C Y) :
    Sigma (StepPost (need r Q f) Q) → Sigma Q
  | ⟨.inl e, a⟩ => ⟨.inl e, a⟩
  | ⟨.inr (.inl _, _), h⟩ => ⟨_, h.run ev⟩
  | ⟨.inr (.inr y, t), a⟩ => ⟨.inr (y, t), a⟩

private theorem finishSplitLeaf (ev : Evidence r m) (f : X → Free C Y) (o : Out R E (X ⊕ Y))
    (h : FreeDep r Q (Free.resume (tail f) o)) :
    finish.{s,p,v,rr,err,w,z,q} (Q := Q) ev f ⟨o, splitLeaf.{s,p,v,rr,err,w,z,q} f o h⟩ =
      ⟨_, h.run ev⟩ := by
  match o with
  | .inl _ => rfl
  | .inr (.inl _, _) => rfl
  | .inr (.inr _, _) => rfl

private theorem recPair {α : Type v} (Q : α → Type q) {a b : α} (p : a = b)
    {x : Q a} {y : Q b} (sync : Eq.rec (motive := fun t _ => Q t) x p = y) :
    (⟨b, y⟩ : Sigma Q) = ⟨a, x⟩ := by
  cases p
  exact congrArg (Sigma.mk a) sync.symm

private theorem finishSplitTree (ev : Evidence r m) (f : X → Free C Y) (x : Free C (X ⊕ Y)) (t : R)
    (h : FreeDep r Q ((x.bind (tail f)).thread t)) :
    finish.{s,p,v,rr,err,w,z,q} (Q := Q) ev f
      ⟨m.run x t, (splitTree.{s,p,v,rr,err,w,z,q} f x t h).run ev⟩ = ⟨_, h.run ev⟩ := by
  unfold splitTree Machine.run
  rw [mapResult, finishSplitLeaf]
  have h₁ := FreeDep.runReindex ev (Free.threadBind (tail f) x t) h
  have h₂ := FreeDep.runToDemand ev (Free.resume (tail f)) (x := x.thread t)
    (h.reindex (Free.threadBind (tail f) x t))
  exact (recPair Q _ h₂).trans (recPair Q _ h₁)

end Demand

section Embed

mutual
  def Consumer.Verify.ofFreeDep (ops : PureOp L V) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      {Q : Out R E (ExitVal V D) → Type (max s e v rr err w z q)} →
      (k : Consumer L A D Γ) → (ha : k.isAcyclic) → (ρ : Env V Γ) → (x : Val V A) → (t : R) →
      FreeDep r Q ((k.evalFree V ops ha ρ x).thread t) → Consumer.Verify ops r true Q k ρ x t
    | _, _, _, _, .absurd, _, _, x, _, _ => PEmpty.elim x
    | _, _, _, _, .covar _, _, ⟨⟩, _, _, h => .covar h.result
    | _, _, _, _, .muTilde d, ha, ρ, x, t, h =>
      .muTilde (Command.Verify.ofFreeDep ops d ha ⟨x,ρ⟩ t h)
    | _, _, _, _, .drop d, ha, ρ, _, t, h =>
      .drop (Command.Verify.ofFreeDep ops d ha ρ t h)
    | _, _, _, _, .split mask d, ha, ρ, x, t, h =>
      .split (Command.Verify.ofFreeDep ops d ha (All.append (mask.select (x.1, x.2, ⟨⟩)) ρ) t h)
    | _, _, _, _, .caseSum l c r, ha, ρ, x, t, h => by
      cases x with
      | inl a => exact .inl (Consumer.Verify.ofFreeDep ops l ha.1 (c.split ρ).1 a t h)
      | inr b => exact .inr (Consumer.Verify.ofFreeDep ops r ha.2 (c.split ρ).2 b t h)

  /-- Embed an acyclic verification. A join contract may carry the entire
  verified continuation, so the result universe must accommodate that evidence. -/
  def Command.Verify.ofFreeDep (ops : PureOp L V) :
      {D Γ : Ctx L.Base} →
      {Q : Out R E (ExitVal V D) → Type (max s e v rr err w z q)} →
      (d : Command L D Γ) → (ha : d.isAcyclic) → (ρ : Env V Γ) → (t : R) →
      FreeDep r Q ((d.evalFree V ops ha ρ).thread t) → Command.Verify ops r true Q d ρ t
    | _, _, _, .cut p c k, ha, ρ, t, h =>
      .cut (Consumer.Verify.ofFreeDep ops k ha (c.split ρ).2 (p.evalVal V ops (c.split ρ).1) t h)
    | _, _, _, .perform _ _ c k, ha, ρ, _, h =>
      .perform h.parts.1 (fun e post => (h.parts.2 (.inl e) post).result)
        (fun b u post => Consumer.Verify.ofFreeDep ops k ha (c.split ρ).2 b u (h.parts.2 (.inr (b,u)) post))
    | _, _, Q, .join d c k, ha, ρ, t, h =>
      let f := k.evalFree V ops ha.2 (c.split ρ).2
      let x := d.evalFree V ops ha.1 (c.split ρ).1
      .join (need r Q f)
        (Command.Verify.ofFreeDep ops d ha.1 (c.split ρ).1 t
          (splitTree.{max s e v,v,v,rr,err,w,z,q} f x t h))
        (fun a u p => Consumer.Verify.ofFreeDep ops k ha.2 (c.split ρ).2 a u p)
    | _, _, _, .loop _ _ _, ha, _, _, _ => False.elim ha
end

section
variable {X Y : Type v} {m : Machine (Eff L V) R E}
  {Q : Out R E Y → Type (max s e v rr err w z q)}
  {k : X → Comp R E Y}

private theorem requestReceipt {Q : Out R E Y → Type q} (ev : Evidence r m) (f : X → Free (Eff L V) Y)
    {P : Out R E X → Type z} (g : ∀ o, P o → FreeDep r Q (Free.resume f o))
    (next : ∀ a t, P (.inr (a,t)) → ∀ out, k a t out → Q out)
    (ih : ∀ a t post out path,
      (⟨out, next a t post out path⟩ : Sigma Q) = ⟨_, (g (.inr (a,t)) post).run ev⟩)
    (o : Out R E X) (post : P o) (out : Out R E Y) (path : Relational.resume k o out) :
    (⟨out, runRequest (P := P) (k := k) (Q := Q)
      (fun e z => (g (.inl e) z).result) next o post out path⟩ : Sigma Q) =
      ⟨_, (g o post).run ev⟩ := by
  cases o with
  | inl e => cases path.down.down; rfl
  | inr u => exact ih u.1 u.2 post out path

private theorem joinReceipt (ev : Evidence r m) (f : X → Free (Eff L V) Y)
    (next : ∀ a t, need r Q f a t → ∀ out, k a t out → Q out)
    (ih : ∀ a t post out path,
      (⟨out, next a t post out path⟩ : Sigma Q) = ⟨_, post.run ev⟩)
    (o : Out R E (X ⊕ Y)) (post : StepPost (need r Q f) Q o) (out : Out R E Y)
    (path : Relational.resume (Sum.elim k Relational.ret) o out) :
    (⟨out, runJoin (Mid := need r Q f) (k := k) (Q := Q) next o post out path⟩ : Sigma Q) =
      finish.{max s e v,v,v,rr,err,w,z,q} (Q := Q) ev f ⟨o, post⟩ := by
  match o with
  | .inl _ => cases path.down.down; rfl
  | .inr (.inl a, t) => exact ih a t post out path
  | .inr (.inr _, _) => cases path.down.down; rfl

end

variable {m : Machine (Eff L V) R E}

mutual
  private theorem Consumer.Verify.receipt (ops : PureOp L V) (ev : Evidence r m) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} →
      {Q : Out R E (ExitVal V D) → Type (max s e v rr err w z q)} →
      (k : Consumer L A D Γ) → (ha : k.isAcyclic) → (ρ : Env V Γ) → (x : Val V A) → (t : R) →
      (h : FreeDep r Q ((k.evalFree V ops ha ρ x).thread t)) →
      (out : Out R E (ExitVal V D)) → (path : k.eval (ElgotModel.rel m ops) ρ x t out) →
      (⟨out, (Consumer.Verify.ofFreeDep.{s,p,e,v,rr,err,w,z,q} ops k ha ρ x t h).run ev path⟩ :
        Sigma Q) = ⟨_, h.run ev⟩
    | _, _, _, _, .absurd, _, _, x, _, _, _, _ => PEmpty.elim x
    | _, _, _, _, .covar _, _, ⟨⟩, _, _, _, _, path => by cases path.down.down; rfl
    | _, _, _, _, .muTilde d, ha, ρ, x, t, h, out, path =>
      Command.Verify.receipt ops ev d ha ⟨x,ρ⟩ t h out path
    | _, _, _, _, .drop d, ha, ρ, _, t, h, out, path =>
      Command.Verify.receipt ops ev d ha ρ t h out path
    | _, _, _, _, .split mask d, ha, ρ, x, t, h, out, path =>
      Command.Verify.receipt ops ev d ha (All.append (mask.select (x.1, x.2, ⟨⟩)) ρ) t h out path
    | _, _, _, _, .caseSum l c r, ha, ρ, x, t, h, out, path => by
      cases x with
      | inl a => exact Consumer.Verify.receipt ops ev l ha.1 (c.split ρ).1 a t h out path
      | inr b => exact Consumer.Verify.receipt ops ev r ha.2 (c.split ρ).2 b t h out path

  private theorem Command.Verify.receipt (ops : PureOp L V) (ev : Evidence r m) :
      {D Γ : Ctx L.Base} →
      {Q : Out R E (ExitVal V D) → Type (max s e v rr err w z q)} →
      (d : Command L D Γ) → (ha : d.isAcyclic) → (ρ : Env V Γ) → (t : R) →
      (h : FreeDep r Q ((d.evalFree V ops ha ρ).thread t)) →
      (out : Out R E (ExitVal V D)) → (path : d.eval (ElgotModel.rel m ops) ρ t out) →
      (⟨out, (Command.Verify.ofFreeDep.{s,p,e,v,rr,err,w,z,q} ops d ha ρ t h).run ev path⟩ :
        Sigma Q) = ⟨_, h.run ev⟩
    | _, _, _, .cut p c k, ha, ρ, t, h, out, path =>
      Consumer.Verify.receipt ops ev k ha (c.split ρ).2 (p.evalVal V ops (c.split ρ).1) t h out path
    | _, _, Q, .perform _ _ c k, ha, ρ, _, h, out, path =>
      requestReceipt (Q := Q)
        (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2) ev
        (k.evalFree V ops ha (c.split ρ).2) h.parts.2
        (fun b u post _ run =>
          (Consumer.Verify.ofFreeDep.{s,p,e,v,rr,err,w,z,q} ops k ha (c.split ρ).2 b u
            (h.parts.2 (.inr (b,u)) post)).run ev run)
        (fun b u post => Consumer.Verify.receipt ops ev k ha (c.split ρ).2 b u (h.parts.2 (.inr (b,u)) post))
        _ (ev _ h.parts.1) out path
    | _, _, Q, .join d c k, ha, ρ, t, h, out, path => by
      let f := k.evalFree V ops ha.2 (c.split ρ).2
      let x := d.evalFree V ops ha.1 (c.split ρ).1
      have first := Command.Verify.receipt ops ev d ha.1 (c.split ρ).1 t
        (splitTree.{max s e v,v,v,rr,err,w,z,q} f x t h) path.1 path.2.1
      exact (joinReceipt.{s,p,e,v,rr,err,w,z,q} (Q := Q)
        (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2) ev f
        (fun a u z _ run =>
          (Consumer.Verify.ofFreeDep.{s,p,e,v,rr,err,w,z,q} ops k ha.2 (c.split ρ).2 a u z).run ev run)
        (fun a u z => Consumer.Verify.receipt ops ev k ha.2 (c.split ρ).2 a u z)
        path.1 _ out path.2.2).trans
        ((congrArg (finish.{max s e v,v,v,rr,err,w,z,q} (Q := Q) ev f) first).trans
          (finishSplitTree.{max s e v,v,v,rr,err,w,z,q} ev f x t h))
    | _, _, _, .loop _ _ _, ha, _, _, _, _, _ => False.elim ha
end

/-- Running the embedding recovers exactly the original dependent receipt. -/
theorem Command.Verify.run_ofFreeDep (ops : PureOp L V) {D Γ : Ctx L.Base}
    {Q : Out R E (ExitVal V D) → Type (max s e v rr err w z q)}
    (d : Command L D Γ) (ha : d.isAcyclic) (ρ : Env V Γ) (t : R)
    (h : FreeDep r Q ((d.evalFree V ops ha ρ).thread t)) (ev : Evidence r m)
    (path : d.eval (ElgotModel.rel m ops) ρ t (m.run (d.evalFree V ops ha ρ) t)) :
    (Command.Verify.ofFreeDep.{s,p,e,v,rr,err,w,z,q} ops d ha ρ t h).run ev path = h.run ev :=
  eq_of_heq (Sigma.mk.inj (Command.Verify.receipt.{s,p,e,v,rr,err,w,z,q} ops ev d ha ρ t h _ path)).2

/-- Embed a receipt of arbitrary size. Only the tree boundary needs a lift
when the receipt itself is too small to store a verified join continuation. -/
def Command.Verify.ofFreeDepLift (ops : PureOp L V) {D Γ : Ctx L.Base}
    {Q : Out R E (ExitVal V D) → Type q}
    (d : Command L D Γ) (ha : d.isAcyclic) (ρ : Env V Γ) (t : R)
    (h : FreeDep r Q ((d.evalFree V ops ha ρ).thread t)) :
    Command.Verify ops r true (fun o => ULift.{max s e v rr err w z} (Q o)) d ρ t :=
  Command.Verify.ofFreeDep.{s,p,e,v,rr,err,w,z,q} ops d ha ρ t
    (FreeDep.mapQ (fun _ => ULift.up) _ h)

/-- Lowering the universe of the recovered receipt returns the original data. -/
theorem Command.Verify.run_ofFreeDepLift (ops : PureOp L V) {D Γ : Ctx L.Base}
    {Q : Out R E (ExitVal V D) → Type q}
    (d : Command L D Γ) (ha : d.isAcyclic) (ρ : Env V Γ) (t : R)
    (h : FreeDep r Q ((d.evalFree V ops ha ρ).thread t)) (ev : Evidence r m)
    (path : d.eval (ElgotModel.rel m ops) ρ t (m.run (d.evalFree V ops ha ρ) t)) :
    ((Command.Verify.ofFreeDepLift ops d ha ρ t h).run ev path).down = h.run ev := by
  let lift := fun o (a : Q o) => ULift.up.{max s e v rr err w z} a
  exact congrArg ULift.down
    ((Command.Verify.run_ofFreeDep.{s,p,e,v,rr,err,w,z,q} ops d ha ρ t
      (FreeDep.mapQ lift _ h) ev path).trans (mapResult ev lift _ h))

/-- Acyclic evaluation computes a finite relational path at the exact free
result. The provider's graph supplies both evidence and the result equation. -/
def Command.freePath (m : Machine (Eff L V) R E) (ops : PureOp L V)
    (d : Command L D Γ) (ha : d.isAcyclic) (ρ : Env V Γ) (t : R) :
    d.eval (ElgotModel.rel m ops) ρ t (m.run (d.evalFree V ops ha ρ) t) :=
  let h := Command.Verify.ofFreeDepLift ops d ha ρ t
    (FreeDep.graph m ((d.evalFree V ops ha ρ).thread t))
  let p := h.total (Section.graphEvidence m)
  Eq.rec (motive := fun out _ => d.eval (ElgotModel.rel m ops) ρ t out)
    p.2.1 p.2.2.down.down.symm

end Embed

section Project

variable {m : Machine (Eff L V) R E} {X Y : Type v}

/-- At the head exit, splice the handler's derivation into the threaded
tree. At all other leaves the postcondition is already available. -/
private def joinLeaf {Q : Out R E Y → Type q} {Mid : X → R → Type q}
    (f : X → Free (Eff L V) Y)
    (next : ∀ a t, Mid a t → FreeDep r Q ((f a).thread t)) :
    (o : Out R E (X ⊕ Y)) → StepPost Mid Q o →
      FreeDep r Q (Free.resume (Sum.elim f Free.pure) o)
  | .inl _, h => .pure h
  | .inr (.inl a, t), h => next a t h
  | .inr (.inr _, _), h => .pure h

private def requestLeaf {Q : Out R E Y → Type q} {P : Out R E X → Type z}
    (f : X → Free (Eff L V) Y)
    (stop : ∀ e, P (.inl e) → Q (.inl e))
    (next : ∀ a t, P (.inr (a,t)) → FreeDep r Q ((f a).thread t)) :
    (o : Out R E X) → P o → FreeDep r Q (Free.resume f o)
  | .inl e, h => .pure (stop e h)
  | .inr (a,t), h => next a t h

mutual
  def Consumer.Verify.toFreeDep {tot : Bool} {A D Γ} {k : Consumer L A D Γ}
      {ρ : Env V Γ} {x : Val V A} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      (h : Consumer.Verify ops r tot Q k ρ x t) : (ha : k.isAcyclic) →
      FreeDep r Q ((k.evalFree V ops ha ρ x).thread t) :=
    match h with
    | .covar receipt => fun _ => .pure receipt
    | .muTilde g => fun ha => g.toFreeDep ha
    | .drop g => fun ha => g.toFreeDep ha
    | .split g => fun ha => g.toFreeDep ha
    | .inl g => fun ha => g.toFreeDep ha.1
    | .inr g => fun ha => g.toFreeDep ha.2
  termination_by structural h

  /-- Erase the intermediate contracts of an acyclic derivation, preserving
  the admission and the dependent evidence at each request. -/
  def Command.Verify.toFreeDep {tot : Bool} {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r tot Q d ρ t) :
      (ha : d.isAcyclic) → FreeDep r Q ((d.evalFree V ops ha ρ).thread t) :=
    match h with
    | .cut g => fun ha => g.toFreeDep ha
    | .perform (k := k) (c := c) pre stop next => fun ha =>
      .request pre (requestLeaf (k.evalFree V ops ha (c.split ρ).2)
        (P := r.Post _ pre) stop (fun a t z => (next a t z).toFreeDep ha))
    | .join (k := k) (c := c) Mid first next => fun ha =>
      FreeDep.threadBind (first.toFreeDep ha.1)
        (joinLeaf (k.evalFree V ops ha.2 (c.split ρ).2) (Mid := Mid)
          (fun a t z => (next a t z).toFreeDep ha.2))
    | .loop _ _ _ => fun ha => False.elim ha
    | .loopCount _ _ _ _ => fun ha => False.elim ha
  termination_by structural h
end

/-- Running a threaded bind returns the same dependent pair as running the
verified prefix followed by its continuation at that exact result. -/
private theorem runThreadBind {C : Container.{s,p}} {m : Machine C R E}
    {r : DepPoly.{_,_,w,z} (C.runtime R E)} {F : Out R E X → Type u}
    {Q : Out R E Y → Type q} {f : X → Free C Y}
    (ev : Evidence r m) (k : ∀ o, F o → FreeDep r Q (Free.resume f o)) :
    (x : Free C X) → (s : R) → (h : FreeDep r F (x.thread s)) →
    (⟨_, (h.threadBind k).run ev⟩ : Sigma Q) = ⟨_, (k (m.run x s) (h.run ev)).run ev⟩
  | .pure _, _, _ => rfl
  | .request a next, s, h => by
    unfold Machine.run
    change FreeDep r F (.request (a,s) (Free.resume next)) at h
    cases h with
    | request pre branches =>
      rw [FreeDep.threadBind]
      dsimp only [Free.bind, Free.thread, FreeDep.threadBind, FreeDep.parts, FreeDep.run, Free.run]
      generalize ev (a, s) pre = post
      generalize m (a, s) = reply at post ⊢
      cases reply with
      | inl e => rfl
      | inr v =>
        exact runThreadBind ev k (next v.1) v.2
          (branches (.inr v) post)

private theorem runJoinLeaf {Q : Out R E Y → Type q}
    {Mid : X → R → Type q} {k : X → Comp R E Y}
    (ev : Evidence r m) (f : X → Free (Eff L V) Y)
    (leaf : ∀ a t, Mid a t → FreeDep r Q ((f a).thread t))
    (next : ∀ a t, Mid a t → ∀ out, k a t out → Q out)
    (ih : ∀ a t z out path, (⟨out, next a t z out path⟩ : Sigma Q) = ⟨_, (leaf a t z).run ev⟩)
    (o : Out R E (X ⊕ Y)) (post : StepPost Mid Q o) (out : Out R E Y)
    (path : Relational.resume (Sum.elim k Relational.ret) o out) :
    (⟨out, runJoin (Mid := Mid) (k := k) (Q := Q) next o post out path⟩ : Sigma Q) =
      ⟨_, (joinLeaf (Mid := Mid) f leaf o post).run ev⟩ := by
  match o with
  | .inl _ => cases path.down.down; rfl
  | .inr (.inl a, t) => exact ih a t post out path
  | .inr (.inr _, _) => cases path.down.down; rfl

mutual
  private theorem Consumer.Verify.project {tot : Bool} {A D Γ} {k : Consumer L A D Γ}
      {ρ : Env V Γ} {x : Val V A} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      (h : Consumer.Verify ops r tot Q k ρ x t) :
      (ha : k.isAcyclic) → (ev : Evidence r m) →
      (out : Out R E (ExitVal V D)) → (path : k.eval (ElgotModel.rel m ops) ρ x t out) →
      (⟨out, h.run ev path⟩ : Sigma Q) = ⟨_, (h.toFreeDep ha).run ev⟩ :=
    match h with
    | .covar _ => fun ha ev out path => by cases path.down.down; rfl
    | .muTilde g => fun ha ev out path => g.project ha ev out path
    | .drop g => fun ha ev out path => g.project ha ev out path
    | .split g => fun ha ev out path => g.project ha ev out path
    | .inl g => fun ha ev out path => g.project ha.1 ev out path
    | .inr g => fun ha ev out path => g.project ha.2 ev out path
  termination_by structural h

  private theorem Command.Verify.project {tot : Bool} {D Γ} {d : Command L D Γ}
      {ρ : Env V Γ} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      (h : Command.Verify ops r tot Q d ρ t) :
      (ha : d.isAcyclic) → (ev : Evidence r m) →
      (out : Out R E (ExitVal V D)) → (path : d.eval (ElgotModel.rel m ops) ρ t out) →
      (⟨out, h.run ev path⟩ : Sigma Q) = ⟨_, (h.toFreeDep ha).run ev⟩ :=
    match h with
    | .cut g => fun ha ev out path => g.project ha ev out path
    | .perform (k := k) (c := c) pre stop next => fun ha ev out path =>
      requestReceipt (Q := Q) (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2) ev
        (k.evalFree V ops ha (c.split ρ).2)
        (requestLeaf (P := r.Post _ pre) (k.evalFree V ops ha (c.split ρ).2) stop
          (fun b u post => (next b u post).toFreeDep ha))
        (fun b u post _ run => (next b u post).run ev run)
        (fun b u post => (next b u post).project ha ev)
        _ (ev _ pre) out path
    | .join (k := k) (c := c) (d := d) Mid first next => fun ha ev out path => by
      let f := k.evalFree V ops ha.2 (c.split ρ).2
      let x := d.evalFree V ops ha.1 (c.split ρ).1
      let leaf := fun a u z => (next a u z).toFreeDep ha.2
      let finish := fun o : Sigma (StepPost Mid Q) =>
        (⟨_, (joinLeaf (Mid := Mid) f leaf o.1 o.2).run ev⟩ : Sigma Q)
      exact (runJoinLeaf (Q := Q) (Mid := Mid)
        (k := k.eval (ElgotModel.rel m ops) (c.split ρ).2) ev f leaf
        (fun a u z _ run => (next a u z).run ev run)
        (fun a u z => (next a u z).project ha.2 ev)
        path.1 _ out path.2.2).trans
        ((congrArg finish (first.project ha.1 ev path.1 path.2.1)).trans
          (runThreadBind ev (joinLeaf (Mid := Mid) f leaf) x t (first.toFreeDep ha.1)).symm)
    | .loop _ _ _ => fun ha _ _ _ => False.elim ha
    | .loopCount _ _ _ _ => fun ha _ _ _ => False.elim ha
  termination_by structural h
end

theorem Consumer.Verify.run_toFreeDep {k : Consumer L A D Γ} {x : Val V A}
    (h : Consumer.Verify ops r tot Q k ρ x t) (ha : k.isAcyclic) (ev : Evidence r m)
    (path : k.eval (ElgotModel.rel m ops) ρ x t (m.run (k.evalFree V ops ha ρ x) t)) :
    (h.toFreeDep ha).run ev = h.run ev path :=
  (eq_of_heq (Sigma.mk.inj (h.project ha ev _ path)).2).symm

/-- The projected proof computes the same dependent receipt on every
path to the free interpreter's outcome, even for a partial derivation. -/
theorem Command.Verify.run_toFreeDep {d : Command L D Γ}
    (h : Command.Verify ops r tot Q d ρ t) (ha : d.isAcyclic) (ev : Evidence r m)
    (path : d.eval (ElgotModel.rel m ops) ρ t (m.run (d.evalFree V ops ha ρ) t)) :
    (h.toFreeDep ha).run ev = h.run ev path :=
  (eq_of_heq (Sigma.mk.inj (h.project ha ev _ path)).2).symm

end Project
end Sonatina.Sequent
