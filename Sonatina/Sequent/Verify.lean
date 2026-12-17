import Sonatina.Sequent.Rel

/-!
# Dependent verification of open sequents

A derivation chooses the admission at each request before seeing the response.
A join binds evidence at its head exit. A loop uses the same rule for each
back edge, carrying its invariant through the runtime.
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

mutual
  inductive Consumer.Verify (ops : PureOp L V)
      (r : DepPoly.{_,_,w,z} ((Eff L V).runtime R E)) :
      {A : Ty L.Base} → {D Γ : Ctx L.Base} → (Out R E (ExitVal V D) → Type q) →
      Consumer L A D Γ → Env V Γ → Val V A → R →
        Type (max s p e v rr err w z (q+1)) where
    | covar {A D Q x t} {i : Elem A D} :
        Q (.inr (ExitVal.inject i x, t)) →
        Consumer.Verify (@ops) r (D := D) Q (.covar i) ⟨⟩ x t
    | muTilde {A D Γ Q ρ x t} {d : Command L D (A :: Γ)} :
        Command.Verify (@ops) r Q d ⟨x, ρ⟩ t →
        Consumer.Verify (@ops) r Q (.muTilde d) ρ x t
    | drop {A D Γ Q ρ x t} {d : Command L D Γ} :
        Command.Verify (@ops) r Q d ρ t →
        Consumer.Verify (@ops) r Q (.drop (A := A) d) ρ x t
    | split {A B D Δ Γ Q ρ x t} {mask : Thin Δ [A, B]} {d : Command L D (Δ ++ Γ)} :
        Command.Verify (@ops) r Q d (All.append (mask.select (x.1, x.2, ⟨⟩)) ρ) t →
        Consumer.Verify (@ops) r Q (.split mask d) ρ x t
    | inl {A B D Γ Δ Θ Q ρ x t} {l : Consumer L A D Γ} {c : Cover Γ Δ Θ}
        {k : Consumer L B D Δ} :
        Consumer.Verify (@ops) r Q l (c.split ρ).1 x t →
        Consumer.Verify (@ops) r Q (.caseSum l c k) ρ (.inl x) t
    | inr {A B D Γ Δ Θ Q ρ y t} {l : Consumer L A D Γ} {c : Cover Γ Δ Θ}
        {k : Consumer L B D Δ} :
        Consumer.Verify (@ops) r Q k (c.split ρ).2 y t →
        Consumer.Verify (@ops) r Q (.caseSum l c k) ρ (.inr y) t

  inductive Command.Verify (ops : PureOp L V)
      (r : DepPoly.{_,_,w,z} ((Eff L V).runtime R E)) :
      {D Γ : Ctx L.Base} → (Out R E (ExitVal V D) → Type q) →
      Command L D Γ → Env V Γ → R → Type (max s p e v rr err w z (q+1)) where
    | cut {A D Γ Δ Θ Q ρ t} {p : Producer L A Γ} {c : Cover Γ Δ Θ} {k : Consumer L A D Δ} :
        Consumer.Verify (@ops) r Q k (c.split ρ).2 (p.evalVal V ops (c.split ρ).1) t →
        Command.Verify (@ops) r Q (.cut p c k) ρ t
    | perform {A B D Γ Δ Θ Q ρ t} {op : L.Eff A B} {p : Producer L A Γ}
        {c : Cover Γ Δ Θ} {k : Consumer L B D Δ}
        (pre : r.Pre (⟨op, p.evalVal V ops (c.split ρ).1⟩, t))
        (stop : ∀ err, r.Post _ pre (.inl err) → Q (.inl err))
        (next : ∀ b t', r.Post _ pre (.inr (b,t')) →
          Consumer.Verify (@ops) r Q k (c.split ρ).2 b t') :
        Command.Verify (@ops) r Q (.perform op p c k) ρ t
    | join {A D Γ Δ Θ Q ρ t} {d : Command L (A :: D) Γ} {c : Cover Γ Δ Θ}
        {k : Consumer L A D Δ} (Mid : Val V A → R → Type q)
        (first : Command.Verify (@ops) r (StepPost Mid Q) d (c.split ρ).1 t)
        (next : ∀ a t', Mid a t' → Consumer.Verify (@ops) r Q k (c.split ρ).2 a t') :
        Command.Verify (@ops) r Q (.join d c k) ρ t
    | loop {A D Γ Δ Θ Q ρ t} {p : Producer L A Γ} {c : Cover Γ Δ Θ} {k : Consumer L A (A :: D) Δ}
        (Inv : Val V A → R → Type q) (entry : Inv (p.evalVal V ops (c.split ρ).1) t)
        (step : ∀ a t', Inv a t' →
          Consumer.Verify (@ops) r (StepPost Inv Q) k (c.split ρ).2 a t') :
        Command.Verify (@ops) r Q (.loop p c k) ρ t
end

variable {ops : PureOp L V} {r : DepPoly.{_,_,w,z} ((Eff L V).runtime R E)}
  {Q : Out R E (ExitVal V D) → Type q} {ρ : Env V Γ} {t : R}

/-- A zero response has no value at which a continuation can be demanded. -/
def Consumer.Verify.absurd {x : Val V (.zero : Ty L.Base)} :
    Consumer.Verify ops r Q .absurd ⟨⟩ x t := PEmpty.elim x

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
      Consumer.Verify ops (DepPoly.trivial.{_,_,w,z} _) Q k ρ x t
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
      Command.Verify ops (DepPoly.trivial.{_,_,w,z} _) Q d ρ t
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
    Command.Verify ops (DepPoly.trivial.{_,_,w,z} ((Eff L V).runtime R E))
      (fun _ => PUnit.{q+1}) d ρ t :=
  Command.Verify.any ops (fun _ => ⟨⟩) d ρ t

end Trivial

variable {k : Consumer L A D Γ} {d : Command L D Γ} {x : Val V A}
  {r' : DepPoly.{_,_,w',z'} ((Eff L V).runtime R E)}
  {Q' : Out R E (ExitVal V D) → Type q}

private def StepPost.map {X Y : Type v} {Q Q' : Out R E Y → Type q}
    (Mid : X → R → Type q) (f : ∀ o, Q o → Q' o) :
    ∀ o, StepPost Mid Q o → StepPost Mid Q' o
  | .inl e, h => f (.inl e) h
  | .inr (.inl _, _), h => h
  | .inr (.inr y, t), h => f (.inr (y,t)) h

/-! A map chooses a new admission and decodes the provider's postcondition.
Only final outcomes use the result map. The local contracts remain in scope. -/

mutual
  private def Consumer.Verify.transport {A D Γ} {k : Consumer L A D Γ} {ρ : Env V Γ} {x : Val V A} {t : R}
      {Q Q' : Out R E (ExitVal V D) → Type q} (h : Consumer.Verify ops r Q k ρ x t)
      (m : r.Map r') (f : ∀ o, Q o → Q' o) : Consumer.Verify ops r' Q' k ρ x t :=
    match h with
    | .covar receipt => .covar (f _ receipt)
    | .muTilde g => .muTilde (g.transport m f)
    | .drop g => .drop (g.transport m f)
    | .split g => .split (g.transport m f)
    | .inl g => .inl (g.transport m f)
    | .inr g => .inr (g.transport m f)
  termination_by structural h

  private def Command.Verify.transport {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q Q' : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r Q d ρ t)
      (m : r.Map r') (f : ∀ o, Q o → Q' o) : Command.Verify ops r' Q' d ρ t :=
    match h with
    | .cut g => .cut (g.transport m f)
    | .perform pre stop next =>
      let a := m _ pre
      .perform a.1 (fun e post => f _ (stop e (a.2 _ post)))
        (fun b t post => (next b t (a.2 _ post)).transport m f)
    | .join Mid first next =>
      .join Mid (first.transport m (StepPost.map Mid f))
        (fun a t z => (next a t z).transport m f)
    | .loop Inv entry step =>
      .loop Inv entry (fun a t z => (step a t z).transport m (StepPost.map Inv f))
  termination_by structural h
end

def Command.Verify.mapSpec (h : Command.Verify ops r Q d ρ t) (m : r.Map r') :
    Command.Verify ops r' Q d ρ t := h.transport m (fun _ => id)

def Command.Verify.mapQ (h : Command.Verify ops r Q d ρ t) (f : ∀ o, Q o → Q' o) :
    Command.Verify ops r Q' d ρ t := h.transport (DepPoly.Map.id r) f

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
  private def Consumer.Verify.route {A D Γ} {k : Consumer L A D Γ} {ρ : Env V Γ}
      {x : Val V A} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      (h : Consumer.Verify ops r Q k ρ x t) {D'} {f : Route L D D'}
      {T : Out R E (ExitVal V D') → Type q} (g : Routed ops f Q T) :
      Consumer.Verify ops r T (k.route f) ρ x t :=
    match h with
    | .covar (i := i) receipt => .muTilde (.cut (.covar (g.send i _ _ receipt)))
    | .muTilde b => .muTilde (b.route g)
    | .drop b => .drop (b.route g)
    | .split b => .split (b.route g)
    | .inl b => .inl (b.route g)
    | .inr b => .inr (b.route g)
  termination_by structural h

  private def Command.Verify.route {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r Q d ρ t)
      {D'} {f : Route L D D'} {T : Out R E (ExitVal V D') → Type q} (g : Routed ops f Q T) :
      Command.Verify ops r T (d.route f) ρ t :=
    match h with
    | .cut b => .cut (b.route g)
    | .perform pre stop next =>
      .perform pre (fun e post => g.stop e (stop e post)) (fun b s z => (next b s z).route g)
    | .join Mid first next =>
      .join Mid (first.route (g.lift Mid)) (fun a s z => (next a s z).route g)
    | .loop Inv entry step =>
      .loop Inv entry (fun a s z => (step a s z).route (g.lift Inv))
  termination_by structural h
end

/-- Reuse the step invariant for two rounds. A stop or outer exit from
the first copy bypasses the second with its original receipt. -/
def Consumer.Verify.twice {body : Consumer L A (A :: D) Γ}
    {Inv : Val V A → R → Type q}
    (step : ∀ a t, Inv a t → Consumer.Verify ops r (D := A :: D) (StepPost Inv Q) body ρ a t) :
    ∀ a t, Inv a t → Consumer.Verify ops r (D := A :: D) (StepPost Inv Q) body.twice ρ a t :=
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
  def Consumer.Verify.run {A D Γ} {k : Consumer L A D Γ} {ρ : Env V Γ} {x : Val V A} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Consumer.Verify ops r Q k ρ x t)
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
  def Command.Verify.run {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r Q d ρ t)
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
  termination_by structural h
end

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
  private def Consumer.Verify.frameTo {A D Γ} {k : Consumer L A D Γ} {ρ : Env V Γ}
      {x : Val V A} {t : R} {Q : Out R E (ExitVal V D) → Type q}
      (h : Consumer.Verify ops r Q k ρ x t)
      {frame whole : R} (σ : PRSA.Sep t frame whole) (f : F frame)
      {T : Out R E (ExitVal V D) → Type (max rr q)} (give : ∀ o, Framed Q frame o → T o) :
      Consumer.Verify ops (r.frame F) T k ρ x whole :=
    match h with
    | .covar receipt => .covar (give _ ⟨_, σ, receipt⟩)
    | .muTilde g => .muTilde (g.frameTo σ f give)
    | .drop g => .drop (g.frameTo σ f give)
    | .split g => .split (g.frameTo σ f give)
    | .inl g => .inl (g.frameTo σ f give)
    | .inr g => .inr (g.frameTo σ f give)
  termination_by structural h

  private def Command.Verify.frameTo {D Γ} {d : Command L D Γ} {ρ : Env V Γ} {t : R}
      {Q : Out R E (ExitVal V D) → Type q} (h : Command.Verify ops r Q d ρ t)
      {frame whole : R} (σ : PRSA.Sep t frame whole) (f : F frame)
      {T : Out R E (ExitVal V D) → Type (max rr q)} (give : ∀ o, Framed Q frame o → T o) :
      Command.Verify ops (r.frame F) T d ρ whole :=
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
  termination_by structural h
end

/-- Install the caller frame at each request, local exit and back edge. -/
def Command.Verify.frame (h : Command.Verify ops r Q d ρ t)
    {frame whole : R} (σ : PRSA.Sep t frame whole) (f : F frame) :
    Command.Verify ops (r.frame F) (Framed Q frame) d ρ whole :=
  h.frameTo σ f (fun _ => id)

/-- A saturated specification already admits arbitrary disjoint extensions.
Fuse the two frames at each request, retaining the exact caller frame in the receipt. -/
def Command.Verify.frameIn
    (h : Command.Verify ops (r.frame (fun _ => PUnit.{u+1})) Q d ρ t)
    {frame whole : R} (σ : PRSA.Sep t frame whole) :
    Command.Verify ops (r.frame (fun _ => PUnit.{u+1})) (Framed Q frame) d ρ whole :=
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
      FreeDep r Q ((k.evalFree V ops ha ρ x).thread t) → Consumer.Verify ops r Q k ρ x t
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
      FreeDep r Q ((d.evalFree V ops ha ρ).thread t) → Command.Verify ops r Q d ρ t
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

private theorem requestReceipt (ev : Evidence r m) (f : X → Free (Eff L V) Y)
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
      requestReceipt.{s,p,e,v,rr,err,w,z,q} (Q := Q)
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
    Command.Verify ops r (fun o => ULift.{max s e v rr err w z} (Q o)) d ρ t :=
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

end Embed
end Sonatina.Sequent
